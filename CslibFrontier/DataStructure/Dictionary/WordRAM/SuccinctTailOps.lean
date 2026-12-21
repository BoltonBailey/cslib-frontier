/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctProg
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Tail Pool Allocation and Compaction Operations

This module defines the pure `GlobalMeta` updates (`gmAppendTail`, `gmRemoveTail`) and the
corresponding branch-free `Memory.Prog` operations (`appendTailItemProg`, `removeLastTailItemProg`,
realized to Word-RAM code via `realize`) that allocate and compact tail items while preserving
`TailBijection` and `SlabBijection`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmAppendTail`: pure `GlobalMeta` update
  appending one tail item to bucket `b`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmRemoveTail`: pure `GlobalMeta` update
  removing the last tail item of bucket `b` and compacting the tail pool.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.appendTailItemProg`: `Memory.Prog` subroutine
  realizing `gmAppendTail`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.GmTailRemoveInfo`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmRemoveTailReadProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmRemoveTailWriteProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmRemoveTailOnlyProg`: slice-polymorphic
  `GlobalMeta`-only tail-removal read, write, and combined subroutines over `GmParams`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.removeLastTailItemProg`: `Memory.Prog`
  subroutine realizing `gmRemoveTail` and relocating the compacted payload.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.tailBijection_gmAppendTail`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.slabBijection_gmAppendTail`: `gmAppendTail`
  preserves `TailBijection` and `SlabBijection`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.tailBijection_gmRemoveTail`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.slabBijection_gmRemoveTail`: `gmRemoveTail`
  preserves `TailBijection` and `SlabBijection`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.appendTailItemProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_appendTailItemGen`: effect and
  `Realizes` certificate for `appendTailItemProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmRemoveTailOnlyProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizesBounded_gmRemoveTailOnly`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_gmRemoveTailOnly`: effect,
  `RealizesBounded`, and `ValidProg` certificates for metadata-only tail removal.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.removeLastTailItemProg_effect`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.realizes_removeLastTailItemGen`: effect and
  `Realizes` certificate for `removeLastTailItemProg`.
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
open Finset
open Function (update_self update_of_ne update_apply)
open Cslib.DataStructure.StateTransitionSpec
  (clientState_bind clientState_pure clientResult_bind clientResult_pure)

/-! ## Section 1: Pure `gmAppendTail` and `gmRemoveTail` updates -/

/-- Pure `GlobalMeta` update appending one tail item to bucket `b`: assigns physical tail offset
`t_new = gm 1` to descriptor `d_new = b * tailCapPerBucket n_max + gm (gmRIdx b)` and increments
`gm (gmRIdx b)` and `gm 1`. -/
@[expose]
def gmAppendTail (n_max : ℕ) (gm : ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  let r_b := gm (gmRIdx b)
  let t_new := gm 1
  let d_new := b * tailCapPerBucket n_max + r_b
  Function.update
    (Function.update
      (Function.update
        (Function.update gm (gmTailPtrFlatIdx n_max d_new) t_new)
        (gmTailOwnerIdx n_max t_new) d_new)
      (gmRIdx b) (r_b + 1))
    1 (t_new + 1)

/-- Pure `GlobalMeta` update removing the last tail item `r_del = gm (gmRIdx b) - 1` of bucket `b`
by relocating the last physical tail `t_last = gm 1 - 1` into
`t_del = gm (gmTailPtrIdx n_max b r_del)` and decrementing `gm (gmRIdx b)` and `gm 1`. When
`t_del = t_last`, the pointer updates are idempotent. -/
@[expose]
def gmRemoveTail (n_max : ℕ) (gm : ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  let r_del := gm (gmRIdx b) - 1
  let t_del := gm (gmTailPtrIdx n_max b r_del)
  let t_last := gm 1 - 1
  let d_last := gm (gmTailOwnerIdx n_max t_last)
  Function.update
    (Function.update
      (Function.update
        (Function.update gm (gmTailPtrFlatIdx n_max d_last) t_del)
        (gmTailOwnerIdx n_max t_del) d_last)
      (gmRIdx b) r_del)
    1 t_last

/-- Quotient and remainder of a flat two-dimensional index `b * c + r` when `r < c`. -/
theorem mul_add_div_mod_of_lt {b c r : ℕ} (hr : r < c) :
    (b * c + r) / c = b ∧ (b * c + r) % c = r :=
  ⟨by stride_omega, by stride_omega⟩

theorem flat_descriptor_inj {n_max b₁ r₁ b₂ r₂ : ℕ}
    (hr₁ : r₁ < tailCapPerBucket n_max) (hr₂ : r₂ < tailCapPerBucket n_max)
    (heq : b₁ * tailCapPerBucket n_max + r₁ = b₂ * tailCapPerBucket n_max + r₂) :
    b₁ = b₂ ∧ r₁ = r₂ :=
  ⟨by stride_omega, by stride_omega⟩

/-- The four-cell `GlobalMeta` write shared by `gmAppendTail` and `gmRemoveTail`: point descriptor
`d` at physical tail `t`, record `d` as the owner of `t`, set bucket `b`'s tail count to `r` and the
total tail count to `nt`. -/
private def gmTailWrite (n_max : ℕ) (gm : ℕ → ℕ) (b d t r nt : ℕ) : ℕ → ℕ :=
  Function.update
    (Function.update
      (Function.update
        (Function.update gm (gmTailPtrFlatIdx n_max d) t)
        (gmTailOwnerIdx n_max t) d)
      (gmRIdx b) r)
    1 nt

/-- `gmTailWrite` changes no cell outside the tail-pointer and tail-owner arrays other than the
total and bucket-`b` tail counts. -/
private theorem gmTailWrite_preserves_nonTail {n_max : ℕ} (gm : ℕ → ℕ) {b d t : ℕ} (r nt : ℕ)
    (hb : b < numBuckets n_max) (hd : d < maxTailItems n_max) (ht : t < maxTailItems n_max) :
    gmTailWrite n_max gm b d t r nt 0 = gm 0 ∧
    gmTailWrite n_max gm b d t r nt 1 = nt ∧
    gmTailWrite n_max gm b d t r nt (gmRIdx b) = r ∧
    (∀ b' < numBuckets n_max, b' ≠ b →
      gmTailWrite n_max gm b d t r nt (gmRIdx b') = gm (gmRIdx b')) ∧
    (∀ b' < numBuckets n_max, gmTailWrite n_max gm b d t r nt (gmQIdx b') = gm (gmQIdx b')) ∧
    (∀ b' < numBuckets n_max,
      gmTailWrite n_max gm b d t r nt (gmSlabTopIdx b') = gm (gmSlabTopIdx b')) ∧
    (∀ b' < numBuckets n_max, ∀ s < dirSlabsPerBucket n_max,
      gmTailWrite n_max gm b d t r nt (gmSlabDirIdx n_max b' s) = gm (gmSlabDirIdx n_max b' s)) ∧
    (∀ idx, gmSlabMetaBase n_max ≤ idx → gmTailWrite n_max gm b d t r nt idx = gm idx) := by
  unfold gmTailWrite gmQIdx gmRIdx gmSlabTopIdx gmSlabDirIdx gmTailPtrFlatIdx gmTailOwnerIdx
    gmSlabMetaBase gmTailOwnerBase gmTailPtrBase gmSlabDirBase
  exact ⟨by update_simp, by update_simp, by update_simp, fun _ _ _ => by update_simp,
    fun _ _ => by update_simp, fun _ _ => by update_simp, fun _ _ _ _ => by update_simp,
    fun _ _ => by update_simp⟩

/-- `gmTailWrite` points descriptor `d` at `t` and makes `d` the owner of `t`, leaving the other
tail pointers and owners unchanged. -/
private theorem gmTailWrite_tail {n_max : ℕ} (gm : ℕ → ℕ) {b d : ℕ} (t r nt : ℕ)
    (hb : b < numBuckets n_max) (hd : d < maxTailItems n_max) :
    (∀ d' < maxTailItems n_max,
      gmTailWrite n_max gm b d t r nt (gmTailPtrFlatIdx n_max d') =
        if d' = d then t else gm (gmTailPtrFlatIdx n_max d')) ∧
    (∀ t' < maxTailItems n_max,
      gmTailWrite n_max gm b d t r nt (gmTailOwnerIdx n_max t') =
        if t' = t then d else gm (gmTailOwnerIdx n_max t')) := by
  unfold gmTailWrite gmRIdx gmTailPtrFlatIdx gmTailOwnerIdx gmTailOwnerBase gmTailPtrBase
    gmSlabDirBase
  exact ⟨fun d' hd' => by split_ifs <;> update_simp, fun t' ht' => by split_ifs <;> update_simp⟩

theorem gmAppendTail_preserves_nonTail {n_max : ℕ} (gm : ℕ → ℕ) {b : ℕ}
    (hb : b < numBuckets n_max) (hr : gm (gmRIdx b) < tailCapPerBucket n_max)
    (ht : gm 1 < maxTailItems n_max) :
    gmAppendTail n_max gm b 0 = gm 0 ∧
    gmAppendTail n_max gm b 1 = gm 1 + 1 ∧
    gmAppendTail n_max gm b (gmRIdx b) = gm (gmRIdx b) + 1 ∧
    (∀ b' < numBuckets n_max, b' ≠ b → gmAppendTail n_max gm b (gmRIdx b') = gm (gmRIdx b')) ∧
    (∀ b' < numBuckets n_max, gmAppendTail n_max gm b (gmQIdx b') = gm (gmQIdx b')) ∧
    (∀ b' < numBuckets n_max, gmAppendTail n_max gm b (gmSlabTopIdx b') = gm (gmSlabTopIdx b')) ∧
    (∀ b' < numBuckets n_max, ∀ s < dirSlabsPerBucket n_max,
      gmAppendTail n_max gm b (gmSlabDirIdx n_max b' s) = gm (gmSlabDirIdx n_max b' s)) ∧
    (∀ idx, gmSlabMetaBase n_max ≤ idx → gmAppendTail n_max gm b idx = gm idx) :=
  gmTailWrite_preserves_nonTail gm (gm (gmRIdx b) + 1) (gm 1 + 1) hb
    (mul_tailCapPerBucket_add_lt_maxTailItems hb hr) ht

theorem gmAppendTail_tail {n_max : ℕ} (gm : ℕ → ℕ) {b : ℕ}
    (hb : b < numBuckets n_max) (hr : gm (gmRIdx b) < tailCapPerBucket n_max)
    (_ht : gm 1 < maxTailItems n_max) :
    (∀ d < maxTailItems n_max,
      gmAppendTail n_max gm b (gmTailPtrFlatIdx n_max d) =
        if d = b * tailCapPerBucket n_max + gm (gmRIdx b) then gm 1
        else gm (gmTailPtrFlatIdx n_max d)) ∧
    (∀ t < maxTailItems n_max,
      gmAppendTail n_max gm b (gmTailOwnerIdx n_max t) =
        if t = gm 1 then b * tailCapPerBucket n_max + gm (gmRIdx b)
        else gm (gmTailOwnerIdx n_max t)) :=
  gmTailWrite_tail gm (gm 1) (gm (gmRIdx b) + 1) (gm 1 + 1) hb
    (mul_tailCapPerBucket_add_lt_maxTailItems hb hr)

/-- General `TailBijection` preservation under `gmTailWrite`: writes `tailPtr[d] := t`,
`tailOwner[t] := d`, bucket `b`'s tail count `r`, and total tail count `nt`. -/
private theorem tailBijection_gmTailWrite {n_max b d t r nt : ℕ} {gm : ℕ → ℕ}
    (hb : b < numBuckets n_max) (hd : d < maxTailItems n_max) (ht : t < maxTailItems n_max)
    (hr : r ≤ tailCapPerBucket n_max) (hnt : nt ≤ maxTailItems n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1))
    (ht_lt : ∀ b' < numBuckets n_max, ∀ r' < (if b' = b then r else gm (gmRIdx b')),
      b' * tailCapPerBucket n_max + r' = d → t < nt)
    (hold : ∀ b' < numBuckets n_max, ∀ r' < (if b' = b then r else gm (gmRIdx b')),
      b' * tailCapPerBucket n_max + r' ≠ d →
      r' < gm (gmRIdx b') ∧ gm (gmTailPtrIdx n_max b' r') < nt ∧
        gm (gmTailPtrIdx n_max b' r') ≠ t)
    (hd_valid : t < nt →
      d / tailCapPerBucket n_max < numBuckets n_max ∧
      d % tailCapPerBucket n_max <
        (if d / tailCapPerBucket n_max = b then r
         else gm (gmRIdx (d / tailCapPerBucket n_max))))
    (hown_old : ∀ t' < nt, t' ≠ t →
      t' < gm 1 ∧ gm (gmTailOwnerIdx n_max t') ≠ d ∧
      gm (gmTailOwnerIdx n_max t') % tailCapPerBucket n_max <
        (if gm (gmTailOwnerIdx n_max t') / tailCapPerBucket n_max = b then r
         else gm (gmRIdx (gm (gmTailOwnerIdx n_max t') / tailCapPerBucket n_max)))) :
    TailBijection n_max (gmTailWrite n_max gm b d t r nt)
      (fun b' => gmTailWrite n_max gm b d t r nt (gmRIdx b'))
      (gmTailWrite n_max gm b d t r nt 1) := by
  obtain ⟨-, h1, hrb, hr_oth, -⟩ := gmTailWrite_preserves_nonTail gm r nt hb hd ht
  obtain ⟨hptr, hown⟩ := gmTailWrite_tail gm t r nt hb hd
  set gm' := gmTailWrite n_max gm b d t r nt
  have hr_eq {b'} (hb' : b' < numBuckets n_max) :
      gm' (gmRIdx b') = if b' = b then r else gm (gmRIdx b') := by grind
  have hr_le (b') (hb' : b' < numBuckets n_max) :
      gm' (gmRIdx b') ≤ tailCapPerBucket n_max := by grind [htail.r_le b' hb']
  have hptr' {b' r'} (hb' : b' < numBuckets n_max) (hr' : r' < gm' (gmRIdx b')) :=
    hptr _ (mul_tailCapPerBucket_add_lt_maxTailItems hb' (hr'.trans_le (hr_le b' hb')))
  refine ⟨rfl, h1.symm ▸ hnt, hr_le, fun b' hb' r' hr' => ?_, fun b' hb' r' hr' => ?_, ?_⟩
  · have hr'' := hr_eq hb' ▸ hr'
    rw [gmTailPtrIdx, hptr' hb' hr']
    split_ifs with hdeq
    · exact h1.symm ▸ ht_lt b' hb' r' hr'' hdeq
    · exact h1.symm ▸ (hold b' hb' r' hr'' hdeq).2.1
  · have hr'' := hr_eq hb' ▸ hr'
    by_cases hdeq : b' * tailCapPerBucket n_max + r' = d
    · grind [gmTailPtrIdx, hptr' hb' hr', hown t ht]
    · obtain ⟨ho, -, hne⟩ := hold b' hb' r' hr'' hdeq
      grind [gmTailPtrIdx, hptr' hb' hr', htail.owner_ptr b' hb' r' ho,
        hown _ ((htail.ptr_lt b' hb' r' ho).trans_le htail.ntails_le)]
  · intro t' ht'
    by_cases hteq : t' = t
    · obtain ⟨hdb, hdr⟩ := hd_valid (hteq ▸ h1 ▸ ht')
      grind [hown t ht, hptr d hd, hr_eq hdb]
    · obtain ⟨ho, -, -⟩ := hown_old t' (h1 ▸ ht') hteq
      obtain ⟨hb_t, -, -⟩ := htail.owner_valid t' ho
      grind [hown t' ((h1 ▸ ht').trans_le hnt), hptr _ (htail.owner_lt_maxTailItems ho),
        htail.owner_valid t' ho, hown_old t' (h1 ▸ ht') hteq, hr_eq hb_t]

theorem tailBijection_gmAppendTail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (hr : gm (gmRIdx b) < tailCapPerBucket n_max)
    (ht : gm 1 < maxTailItems n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    TailBijection n_max (gmAppendTail n_max gm b)
      (fun b' => gmAppendTail n_max gm b (gmRIdx b')) (gmAppendTail n_max gm b 1) :=
  tailBijection_gmTailWrite hb (mul_tailCapPerBucket_add_lt_maxTailItems hb hr) ht
    (by omega) (by omega) htail (fun _ _ _ _ _ => by omega)
    (fun b' hb' r' hr' hne => by
      have hr'_old : r' < gm (gmRIdx b') := by grind
      grind [htail.ptr_lt b' hb' r' hr'_old])
    (fun _ => by grind [mul_add_div_mod_of_lt (b := b) hr])
    (fun t' ht' _ => by grind [htail.owner_valid t' (by omega), mul_add_div_mod_of_lt (b := b) hr])

theorem slabBijection_gmAppendTail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (hr : gm (gmRIdx b) < tailCapPerBucket n_max)
    (ht : gm 1 < maxTailItems n_max)
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0)) :
    (∀ b' s, slabPtrOf n_max (gmAppendTail n_max gm b) b' s = slabPtrOf n_max gm b' s) ∧
    SlabBijection n_max (gmAppendTail n_max gm b)
      (fun b' => gmAppendTail n_max gm b (gmQIdx b')) (gmAppendTail n_max gm b 0) := by
  obtain ⟨h0, -, -, -, hq, htop, hdir, hmeta⟩ := gmAppendTail_preserves_nonTail gm hb hr ht
  exact ⟨slabPtrOf_congr_of_slabMeta h0 hmeta, hslab.congr h0 hq htop hdir hmeta⟩

theorem slotOf_gmAppendTail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb_pos : 0 < bucketBits n_max)
    (hb : b < numBuckets n_max)
    (hr : gm (gmRIdx b) < tailCapPerBucket n_max)
    (ht : gm 1 < maxTailItems n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1))
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0)) :
    slotOf n_max (gmAppendTail n_max gm b) b (gm (gmQIdx b) * slabSize n_max + gm (gmRIdx b)) =
      n_max - 1 - gm 1 ∧
    (∀ b' < numBuckets n_max, ∀ j < bCount n_max gm b',
      slotOf n_max (gmAppendTail n_max gm b) b' j = slotOf n_max gm b' j) := by
  have hb0 : bucketBits n_max ≠ 0 := by omega
  have hpres := gmAppendTail_preserves_nonTail gm hb hr ht
  have hptr_val := (gmAppendTail_tail gm hb hr ht).1
  refine ⟨by
    simp only [slotOf, gmTailPtrIdx]
    grind [hpres.2.2.2.2.1 b hb, hptr_val _ (mul_tailCapPerBucket_add_lt_maxTailItems hb hr)],
    fun b' hb' j hj => ?_⟩
  simp only [bCount, slotOf, hb0, hb', ↓reduceIte, hpres.2.2.2.2.1 b' hb'] at hj ⊢
  split_ifs with hj_slab
  · rw [(slabBijection_gmAppendTail hb hr ht hslab).1]
  · have hr'_lt : j - gm (gmQIdx b') * slabSize n_max < gm (gmRIdx b') := by omega
    have hr'_cap := hr'_lt.trans_le (htail.r_le b' hb')
    grind [gmTailPtrIdx, hptr_val _ (mul_tailCapPerBucket_add_lt_maxTailItems hb' hr'_cap),
      flat_descriptor_inj (b₁ := b') (b₂ := b) hr'_cap hr]

/-- The relocated tail `t_del` and the relinked descriptor `d_last` of `gmRemoveTail` are in
range. -/
private theorem gmRemoveTail_indices_lt {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max) (hr_pos : 1 ≤ gm (gmRIdx b))
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)) < maxTailItems n_max ∧
    gm (gmTailOwnerIdx n_max (gm 1 - 1)) < maxTailItems n_max := by
  have ht_del_lt := htail.ptr_lt b hb _ (by omega : gm (gmRIdx b) - 1 < gm (gmRIdx b))
  exact ⟨ht_del_lt.trans_le htail.ntails_le, htail.owner_lt_maxTailItems (by omega)⟩

theorem gmRemoveTail_preserves_nonTail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max) (hr_pos : 1 ≤ gm (gmRIdx b))
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    gmRemoveTail n_max gm b 0 = gm 0 ∧
    gmRemoveTail n_max gm b 1 = gm 1 - 1 ∧
    gmRemoveTail n_max gm b (gmRIdx b) = gm (gmRIdx b) - 1 ∧
    (∀ b' < numBuckets n_max, b' ≠ b → gmRemoveTail n_max gm b (gmRIdx b') = gm (gmRIdx b')) ∧
    (∀ b' < numBuckets n_max, gmRemoveTail n_max gm b (gmQIdx b') = gm (gmQIdx b')) ∧
    (∀ b' < numBuckets n_max, gmRemoveTail n_max gm b (gmSlabTopIdx b') = gm (gmSlabTopIdx b')) ∧
    (∀ b' < numBuckets n_max, ∀ s < dirSlabsPerBucket n_max,
      gmRemoveTail n_max gm b (gmSlabDirIdx n_max b' s) = gm (gmSlabDirIdx n_max b' s)) ∧
    (∀ idx, gmSlabMetaBase n_max ≤ idx → gmRemoveTail n_max gm b idx = gm idx) := by
  obtain ⟨ht_del_max, hd_last_max⟩ := gmRemoveTail_indices_lt hb hr_pos htail
  exact gmTailWrite_preserves_nonTail gm (gm (gmRIdx b) - 1) (gm 1 - 1) hb hd_last_max ht_del_max

theorem gmRemoveTail_tail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max) (hr_pos : 1 ≤ gm (gmRIdx b))
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    (∀ d < maxTailItems n_max,
      gmRemoveTail n_max gm b (gmTailPtrFlatIdx n_max d) =
        if d = gm (gmTailOwnerIdx n_max (gm 1 - 1)) then
          gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1))
        else gm (gmTailPtrFlatIdx n_max d)) ∧
    (∀ t < maxTailItems n_max,
      gmRemoveTail n_max gm b (gmTailOwnerIdx n_max t) =
        if t = gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)) then
          gm (gmTailOwnerIdx n_max (gm 1 - 1))
        else gm (gmTailOwnerIdx n_max t)) :=
  gmTailWrite_tail gm (gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1))) (gm (gmRIdx b) - 1)
    (gm 1 - 1) hb (gmRemoveTail_indices_lt hb hr_pos htail).2

theorem tailBijection_gmRemoveTail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max) (hr_pos : 1 ≤ gm (gmRIdx b))
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    TailBijection n_max (gmRemoveTail n_max gm b)
      (fun b' => gmRemoveTail n_max gm b (gmRIdx b')) (gmRemoveTail n_max gm b 1) := by
  let C := tailCapPerBucket n_max
  let r_del := gm (gmRIdx b) - 1
  have ht_del_lt := htail.ptr_lt b hb r_del (by omega)
  have hown_del := htail.owner_ptr b hb r_del (by omega)
  obtain ⟨hb_last, hr_last, hptr_last⟩ := htail.owner_valid (gm 1 - 1) (by omega)
  have hactive {b' r'} (hb' : b' < numBuckets n_max)
      (hr' : r' < if b' = b then r_del else gm (gmRIdx b')) :
      r' < gm (gmRIdx b') ∧ b' * C + r' ≠ b * C + r_del := by
    grind [htail.r_le b' hb', htail.r_le b hb,
      flat_descriptor_inj (n_max := n_max) (b₁ := b') (r₁ := r') (b₂ := b) (r₂ := r_del)]
  have howner_r {d} (hrd : d % C < gm (gmRIdx (d / C))) (hne : d ≠ b * C + r_del) :
      d % C < if d / C = b then r_del else gm (gmRIdx (d / C)) := by grind [Nat.div_add_mod' d C]
  exact tailBijection_gmTailWrite hb (htail.owner_lt_maxTailItems (by omega))
    (ht_del_lt.trans_le htail.ntails_le) ((Nat.sub_le _ _).trans (htail.r_le b hb))
    ((Nat.sub_le _ _).trans htail.ntails_le) htail
    (fun b' hb' r' hr' _ => by grind [hactive hb' hr'])
    (fun b' hb' r' hr' _ => by
      have ha := hactive hb' hr'
      grind [htail.ptr_lt b' hb' r' ha.1, htail.owner_ptr b' hb' r' ha.1])
    (fun _ => ⟨hb_last, howner_r hr_last (by grind [gmTailPtrIdx])⟩)
    (fun t' ht' hne_del => by
      obtain ⟨-, hr_t, hptr_t⟩ := htail.owner_valid t' (by omega)
      exact ⟨by omega, by grind, howner_r hr_t (by grind [gmTailPtrIdx])⟩)

theorem slabBijection_gmRemoveTail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max) (hr_pos : 1 ≤ gm (gmRIdx b))
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1))
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0)) :
    (∀ b' s, slabPtrOf n_max (gmRemoveTail n_max gm b) b' s = slabPtrOf n_max gm b' s) ∧
    SlabBijection n_max (gmRemoveTail n_max gm b)
      (fun b' => gmRemoveTail n_max gm b (gmQIdx b')) (gmRemoveTail n_max gm b 0) := by
  obtain ⟨h0, -, -, -, hq, htop, hdir, hmeta⟩ := gmRemoveTail_preserves_nonTail hb hr_pos htail
  exact ⟨slabPtrOf_congr_of_slabMeta h0 hmeta, hslab.congr h0 hq htop hdir hmeta⟩

theorem update_slotOf_gmRemoveTail {α : Type*} (arr : ℕ → α) {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb_pos : 0 < bucketBits n_max)
    (hb : b < numBuckets n_max) (hr_pos : 1 ≤ gm (gmRIdx b))
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1))
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0))
    (htot : gm 0 * slabSize n_max + gm 1 ≤ n_max) :
    (∀ b' < numBuckets n_max, ∀ j < bCount n_max (gmRemoveTail n_max gm b) b',
      Function.update arr (n_max - 1 - gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)))
        (arr (n_max - 1 - (gm 1 - 1)))
        (slotOf n_max (gmRemoveTail n_max gm b) b' j) = arr (slotOf n_max gm b' j)) ∧
    (∀ g < n_max - gm 1,
      Function.update arr (n_max - 1 - gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)))
        (arr (n_max - 1 - (gm 1 - 1))) g = arr g) := by
  have hb0 : bucketBits n_max ≠ 0 := by omega
  have hpres := gmRemoveTail_preserves_nonTail hb hr_pos htail
  have hptr_val := (gmRemoveTail_tail hb hr_pos htail).1
  have ht_del_lt := htail.ptr_lt b hb (gm (gmRIdx b) - 1) (by omega)
  have hown_del := htail.owner_ptr b hb (gm (gmRIdx b) - 1) (by omega)
  have hptr_last := (htail.owner_valid (gm 1 - 1) (by omega)).2.2
  refine ⟨fun b' hb' j hj => ?_, fun g hg => update_of_ne (by omega) ..⟩
  simp only [bCount, slotOf, hb0, ↓reduceIte, hb', hpres.2.2.2.2.1 b' hb'] at hj ⊢
  split_ifs with hj_slab
  · have hp_lt := hslab.ptr_lt b' hb' (j / slabSize n_max) (by stride_omega [slabSize_pos n_max])
    rw [(slabBijection_gmRemoveTail hb hr_pos htail hslab).1]
    exact update_of_ne (by stride_omega [slabSize_pos n_max]) ..
  · set r' := j - gm (gmQIdx b') * slabSize n_max
    have hr'_old : r' < gm (gmRIdx b') := by grind [hpres.2.2.1, hpres.2.2.2.1 b' hb']
    have hr'_cap := hr'_old.trans_le (htail.r_le b' hb')
    have hr_del_cap := (Nat.sub_lt (by omega) Nat.one_pos).trans_le (htail.r_le b hb)
    simp only [update_apply]
    grind [gmTailPtrIdx, hptr_val _ (mul_tailCapPerBucket_add_lt_maxTailItems hb' hr'_cap),
      htail.ptr_lt b' hb' r' hr'_old, htail.owner_ptr b' hb' r' hr'_old,
      flat_descriptor_inj (b₁ := b') (b₂ := b) hr'_cap hr_del_cap]

/-! ## Section 2: `Memory.Prog` tail allocation and compaction operations (`realize`) -/

theorem lt_two_pow_globalPtrBits_of_le_n_max {n_max x : ℕ} (hx : x ≤ n_max) :
    x < 2 ^ globalPtrBits n_max :=
  hx.trans_lt (lt_two_pow_globalPtrBits n_max)

theorem lt_two_pow_globalPtrBits_of_le_globalMetaLen {n_max x : ℕ}
    (hb_pos : 0 < bucketBits n_max) (hx : x ≤ globalMetaLen n_max) :
    x < 2 ^ globalPtrBits n_max :=
  lt_two_pow_globalPtrBits_of_le_n_max (hx.trans (globalMetaLen_le_of_bucketBits_pos hb_pos))

theorem ntails_lt_maxTailItems_of_r_lt {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (hr_lt : gm (gmRIdx b) < tailCapPerBucket n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    gm 1 < maxTailItems n_max := by
  classical
  let own t := gm (gmTailOwnerIdx n_max t)
  have hinj : Set.InjOn own (range (gm 1)) := fun t₁ ht₁ t₂ ht₂ heq => by
    grind [(htail.owner_valid t₁ (mem_range.mp ht₁)).2.2,
      (htail.owner_valid t₂ (mem_range.mp ht₂)).2.2]
  have hsub : (range (gm 1)).image own ⊆
      (range (maxTailItems n_max)).erase (b * tailCapPerBucket n_max + gm (gmRIdx b)) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    grind [(htail.owner_valid t (mem_range.mp ht)).2.1,
      htail.owner_lt_maxTailItems (mem_range.mp ht), mul_add_div_mod_of_lt (b := b) hr_lt]
  finset_card [card_image_of_injOn hinj, card_range (gm 1), card_range (maxTailItems n_max),
    mem_range.mpr (mul_tailCapPerBucket_add_lt_maxTailItems hb hr_lt)]

/-- Parameter-free `Memory.Prog` operation appending one tail item to bucket `b = dictReadIdx d`
at `base = dictReadBase d`. -/
@[expose]
def appendTailItemGenProg (d : DictParams × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let r_b ← readGMGenProg (d.1, (dictReadBase d, 4 + 3 * dictReadIdx d + 1))
  let t_new ← readGMGenProg (d.1, (dictReadBase d, 1))
  let d_new := dictReadIdx d * dpTailCap d.1 + r_b
  writeGMGenProg (d.1, ((dictReadBase d, dpGmTailPtrBase d.1 + d_new), t_new))
  writeGMGenProg (d.1, ((dictReadBase d, dpGmTailOwnerBase d.1 + t_new), d_new))
  writeGMGenProg (d.1, ((dictReadBase d, 4 + 3 * dictReadIdx d + 1), r_b + 1))
  let _ ← writeGMGenProg (d.1, ((dictReadBase d, 1), t_new + 1))
  pure t_new

/-- `Memory.Prog` operation appending one tail item to bucket `b = d.2` at `base = d.1`
(`0 < bucketBits n_max`) and returning the newly allocated physical tail offset `t_new = gm 1`. -/
@[expose]
def appendTailItemProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog ℕ :=
  appendTailItemGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem appendTailItemGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    appendTailItemGenProg (mkDictParams U V w n_max h_space, d) =
      appendTailItemProg U V w n_max h_space d := by   rfl

@[simp]
theorem memoryCost_appendTailItemProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (appendTailItemProg U V w n_max h_space d) s = 20 := by
  simp [appendTailItemProg, -bind_pure_comp, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind,
    appendTailItemGenProg]

/-- Effect of the four consecutive `writeGMProg` writes corresponding to `gmTailWrite`. -/
private theorem writeGM_tailWrite_effect {U V w n_max h_space base b d t r nt : ℕ}
    (hw : 0 < w) (s : Memory.State)
    (hptr : gmTailPtrBase n_max + d < globalMetaLen n_max) (ht : t < 2 ^ globalPtrBits n_max)
    (hown : gmTailOwnerBase n_max + t < globalMetaLen n_max) (hd : d < 2 ^ globalPtrBits n_max)
    (hri : 4 + 3 * b + 1 < globalMetaLen n_max) (hr : r < 2 ^ globalPtrBits n_max)
    (h1 : 1 < globalMetaLen n_max) (hnt : nt < 2 ^ globalPtrBits n_max) :
    let s₁ := (Memory.spec 0).clientState s
      (writeGMProg U V w n_max h_space ((base, gmTailPtrBase n_max + d), t))
    let s₂ := (Memory.spec 0).clientState s₁
      (writeGMProg U V w n_max h_space ((base, gmTailOwnerBase n_max + t), d))
    let s₃ := (Memory.spec 0).clientState s₂
      (writeGMProg U V w n_max h_space ((base, 4 + 3 * b + 1), r))
    let s₄ := (Memory.spec 0).clientState s₃
      (writeGMProg U V w n_max h_space ((base, 1), nt))
    s₄.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s₄.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s₄.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s₄.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s₄.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s₄.mem =
      gmTailWrite n_max (gmAt base U V w n_max h_space s.mem) b d t r nt := by
  intro s₁ s₂ s₃ s₄
  refine ((gmFrame_writeGMProg hw hptr s).trans ((gmFrame_writeGMProg hw hown s₁).trans
    ((gmFrame_writeGMProg hw hri s₂).trans (gmFrame_writeGMProg hw h1 s₃)))).effect hw ?_
  rw [gmAt_writeGMProg hw h1 hnt s₃, gmAt_writeGMProg hw hri hr s₂,
    gmAt_writeGMProg hw hown hd s₁, gmAt_writeGMProg hw hptr ht s]
  rfl

/-- Pure state effect and return value of `appendTailItemProg`. -/
theorem appendTailItemProg_effect {U V w n_max h_space base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (s : Memory.State)
    (htail : TailBijection n_max (gmAt base U V w n_max h_space s.mem)
      (fun b => gmAt base U V w n_max h_space s.mem (gmRIdx b))
      (gmAt base U V w n_max h_space s.mem 1))
    (hr_lt : gmAt base U V w n_max h_space s.mem (gmRIdx b) < tailCapPerBucket n_max) :
    let s' := (Memory.spec 0).clientState s (appendTailItemProg U V w n_max h_space (base, b))
    (Memory.spec 0).clientResult s (appendTailItemProg U V w n_max h_space (base, b)) =
      gmAt base U V w n_max h_space s.mem 1 ∧
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offGM U V w n_max h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem = quotAt base U w n_max h_space s.mem ∧
    valAt base U V w n_max h_space s'.mem = valAt base U V w n_max h_space s.mem ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem =
      gmAppendTail n_max (gmAt base U V w n_max h_space s.mem) b := by
  intro s'
  have hr_idx : 4 + 3 * b + 1 < globalMetaLen n_max := gmRIdx_lt hb_pos hb
  have h1_lt : 1 < globalMetaLen n_max := by wram_omega
  have hptr_lt := gmTailPtrIdx_lt hb_pos hb hr_lt
  have ht_cap := ntails_lt_maxTailItems_of_r_lt hb hr_lt htail
  have hmax_le := maxTailItems_le n_max
  simp only [s', appendTailItemProg, appendTailItemGenProg, readGMGenProg_mk, writeGMGenProg_mk,
    succinct_param_simps]
  rw [clientResult_bind, clientState_bind, clientState_readGMProg,
    clientResult_readGMProg s hr_idx, clientResult_bind, clientState_bind,
    clientState_readGMProg, clientResult_readGMProg s h1_lt]
  simp only [clientResult_bind, clientResult_pure]
  have hfit {x} (h : x ≤ globalMetaLen n_max) :=
    lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos h
  exact ⟨trivial, writeGM_tailWrite_effect hw s hptr_lt
    (lt_two_pow_globalPtrBits_of_le_n_max (by omega)) (gmTailOwnerIdx_lt hb_pos ht_cap)
    (hfit (by wram_omega [hptr_lt])) hr_idx (hfit (by wram_omega [hptr_lt]))
    h1_lt (lt_two_pow_globalPtrBits_of_le_n_max (by omega))⟩

/-- Precondition for `appendTailItemProg`. -/
@[expose]
def AppendTailItemPre (U V w₀ n_max h_space w base b : ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  TailBijection n_max (gmAt base U V w₀ n_max h_space s.mem)
    (fun b' => gmAt base U V w₀ n_max h_space s.mem (gmRIdx b'))
    (gmAt base U V w₀ n_max h_space s.mem 1) ∧
  b < numBuckets n_max ∧
  gmAt base U V w₀ n_max h_space s.mem (gmRIdx b) < tailCapPerBucket n_max ∧
  0 < bucketBits n_max

/-- Parameter-free precondition for `appendTailItemGenProg`. -/
@[expose]
def AppendTailItemGenPre (w : ℕ) (d : DictParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 (dictReadBase d) ∧
  AppendTailItemPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1)
    w (dictReadBase d) (dictReadIdx d) s

@[simp] theorem appendTailItemGenPre_mk (U V w₀ n_max h_space w : ℕ) (d : ℕ × ℕ)
    (s : Memory.State) :
    AppendTailItemGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      AppendTailItemPre U V w₀ n_max h_space w d.1 d.2 s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Bounds for the reads and writes of `appendTailItemProg`, stated on the results of its reads;
shared by `realizes_appendTailItemGen` and `validProg_appendTailItem`. -/
theorem appendTailItem_bounds {U V w₀ n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (h : TailBijection n_max (gmAt d.1 U V w₀ n_max h_space s.mem)
        (fun b' => gmAt d.1 U V w₀ n_max h_space s.mem (gmRIdx b'))
        (gmAt d.1 U V w₀ n_max h_space s.mem 1) ∧
      d.2 < numBuckets n_max ∧
      gmAt d.1 U V w₀ n_max h_space s.mem (gmRIdx d.2) < tailCapPerBucket n_max ∧
      0 < bucketBits n_max) :
    let r_b := (Memory.spec 0).clientResult s
      (readGMProg U V w₀ n_max h_space (d.1, 4 + 3 * d.2 + 1))
    let t_new := (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState s (readGMProg U V w₀ n_max h_space (d.1, 4 + 3 * d.2 + 1)))
      (readGMProg U V w₀ n_max h_space (d.1, 1))
    4 + 3 * d.2 + 1 < globalMetaLen n_max ∧
    1 < globalMetaLen n_max ∧
    gmTailPtrBase n_max + (d.2 * tailCapPerBucket n_max + r_b) < globalMetaLen n_max ∧
    gmTailOwnerBase n_max + t_new < globalMetaLen n_max ∧
    r_b + 1 ≤ globalMetaLen n_max ∧
    t_new + 1 ≤ max n_max 1 := by
  rcases h with ⟨htail, hb, hr_lt, hb_pos⟩
  have hr_idx : 4 + 3 * d.2 + 1 < globalMetaLen n_max := gmRIdx_lt hb_pos hb
  have h1_idx : 1 < globalMetaLen n_max := by wram_omega
  have ht_cap := ntails_lt_maxTailItems_of_r_lt hb hr_lt htail
  have := maxTailItems_le n_max
  have := tailCapPerBucket_le_globalMetaLen hb_pos
  simp only [clientState_readGMProg, clientResult_readGMProg s hr_idx,
    clientResult_readGMProg s h1_idx]
  exact ⟨hr_idx, h1_idx, gmTailPtrIdx_lt hb_pos hb hr_lt, gmTailOwnerIdx_lt hb_pos ht_cap,
    by wram_omega, by omega⟩

theorem realizes_appendTailItemGen :
    Realizes .exact appendTailItemGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      AppendTailItemGenPre
      (fun _ _ => 0) := by
  realizeDictWith [appendTailItemGenPre_mk] using [realizes_readGMGen, realizes_writeGMGen]
  all_goals
    obtain ⟨hdict, h2⟩ := h
    rcases appendTailItem_bounds h2 with ⟨hr_i, h1_i, hptr_i, hown_i, hr1_le, ht1_le⟩
    first | dictSide | exact fits_of_le_globalMetaLen hdict h2.2.2.2 (by omega)

/-! ## Section 4: Slice-polymorphic `GlobalMeta` tail removal (`GmParams`) -/

attribute [local valid_prog] validProg_pure validProg_bind validProg_readGmSlice
  validProg_writeGmSlice clientState_readGmSliceProg

/-- Descriptor quadruple read from `GlobalMeta` before tail removal and compaction. -/
structure GmTailRemoveInfo where
  /-- Decremented bucket tail count `gm (gmRIdx b) - 1`. -/
  rDel : ℕ
  /-- Tail slot index being removed `gm (gmTailPtrIdx N b rDel)`. -/
  tDel : ℕ
  /-- Decremented global tail count `gm 1 - 1` (slot index of the compacted last tail item). -/
  tLast : ℕ
  /-- Flattened owner address `gm (gmTailOwnerIdx N tLast)` of the compacted last tail item. -/
  dLast : ℕ

/-- Faithful 4-word register encoding of `GmTailRemoveInfo` in field declaration order. -/
private word_enc_structure encGmTailRemoveInfo : GmTailRemoveInfo where
  rDel : wordWords, tDel : wordWords, tLast : wordWords, dLast : wordWords

private instance : WordEncoding GmTailRemoveInfo := ⟨4, encGmTailRemoveInfo⟩

/-- Shared index-range facts for `gmRemoveTail`. -/
theorem gmRemoveTail_idxBounds {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max) (hr_pos : 1 ≤ gm (gmRIdx b))
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    let r_del := gm (gmRIdx b) - 1
    let t_del := gm (gmTailPtrIdx n_max b r_del)
    let t_last := gm 1 - 1
    let d_last := gm (gmTailOwnerIdx n_max t_last)
    4 + 3 * b + 1 < globalMetaLen n_max ∧
    gmTailPtrBase n_max + (b * tailCapPerBucket n_max + r_del) < globalMetaLen n_max ∧
    1 < globalMetaLen n_max ∧
    1 ≤ gm 1 ∧ gm 1 ≤ n_max ∧ t_del < gm 1 ∧
    gmTailOwnerBase n_max + t_last < globalMetaLen n_max ∧
    gmTailPtrBase n_max + d_last < globalMetaLen n_max ∧
    gmTailOwnerBase n_max + t_del < globalMetaLen n_max := by
  have ht_del_lt := htail.ptr_lt b hb (gm (gmRIdx b) - 1) (by omega)
  exact ⟨gmRIdx_lt hb_pos hb,
    gmTailPtrIdx_lt hb_pos hb (lt_of_lt_of_le (by omega) (htail.r_le b hb)),
    by wram_omega, by omega, htail.ntails_le.trans (maxTailItems_le n_max), ht_del_lt,
    gmTailOwnerIdx_lt hb_pos (lt_of_lt_of_le (by omega) htail.ntails_le),
    gmTailPtrFlatIdx_lt hb_pos (htail.owner_lt_maxTailItems (by omega)),
    gmTailOwnerIdx_lt hb_pos (ht_del_lt.trans_le htail.ntails_le)⟩

/-- Read phase of tail removal on a `GlobalMeta` slice `(gp, base)`: reads `(r_del, t_del, t_last,
d_last)` without modifying memory. -/
@[expose] def gmRemoveTailReadProg : (GmParams × ℕ) × ℕ → Memory.Prog GmTailRemoveInfo
  | ((gp, base), b) => do
    let r_b ← readGmSliceProg ((gp, base), 4 + 3 * b + 1)
    let r_del := r_b - 1
    let t_del ← readGmSliceProg ((gp, base), gp.gmTailPtrBase + (b * gp.tailCap + r_del))
    let n_tails ← readGmSliceProg ((gp, base), 1)
    let t_last := n_tails - 1
    let d_last ← readGmSliceProg ((gp, base), gp.gmTailOwnerBase + t_last)
    pure ⟨r_del, t_del, t_last, d_last⟩

theorem clientState_gmRemoveTailReadProg (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (gmRemoveTailReadProg d) = s := by
  rcases d with ⟨⟨gp, base⟩, b⟩; rfl

@[simp] theorem memoryCost_gmRemoveTailReadProg (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (gmRemoveTailReadProg d) s = 8 := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  simp [gmRemoveTailReadProg, -bind_pure_comp, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]

theorem clientResult_gmRemoveTailReadProg {w N off base b : ℕ} (s : Memory.State)
    (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (htail : TailBijection N (gmSliceAt (base + off) N w s.mem)
      (fun b' => gmSliceAt (base + off) N w s.mem (gmRIdx b'))
      (gmSliceAt (base + off) N w s.mem 1))
    (hr_pos : 1 ≤ gmSliceAt (base + off) N w s.mem (gmRIdx b)) :
    let gm := gmSliceAt (base + off) N w s.mem
    (Memory.spec 0).clientResult s (gmRemoveTailReadProg ((mkGmParams w N off, base), b)) =
      ⟨gm (gmRIdx b) - 1, gm (gmTailPtrIdx N b (gm (gmRIdx b) - 1)),
        gm 1 - 1, gm (gmTailOwnerIdx N (gm 1 - 1))⟩ := by
  have ⟨hr_idx, hptr_del, h1_lt, _, _, _, hown_last, _, _⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  dsimp only [gmRIdx] at hptr_del
  simp only [gmRemoveTailReadProg, succinct_param_simps, clientResult_bind,
    clientState_readGmSliceProg, clientResult_readGmSliceProg s hr_idx,
    clientResult_readGmSliceProg s hptr_del, clientResult_readGmSliceProg s h1_lt,
    clientResult_readGmSliceProg s hown_last, clientResult_pure]
  rfl

/-- Precondition for slice-level tail removal (`gmRemoveTailReadProg` / `gmRemoveTailOnlyProg`). -/
@[expose] def GmRemoveTailPre (w : ℕ) : (GmParams × ℕ) × ℕ → Memory.State → Prop
  | ((gp, base), b), s =>
    let gm := gmSliceAt (base + gp.offGM) gp.nMax gp.w s.mem
    GmEnv w gp base ∧
    TailBijection gp.nMax gm (fun b' => gm (gmRIdx b')) (gm 1) ∧
    b < numBuckets gp.nMax ∧
    1 ≤ gm (gmRIdx b) ∧
    0 < bucketBits gp.nMax

private theorem realizesBounded_gmRemoveTailRead :
    RealizesBounded .exact gmRemoveTailReadProg
      (WordEncoding.encode (α := (GmParams × ℕ) × ℕ))
      (WordEncoding.encode (α := GmTailRemoveInfo))
      GmRemoveTailPre (fun _ _ => 0) := by
  have hrgm := realizesBounded_readGmSlice
  unfold gmRemoveTailReadProg
  realize
  all_goals
    rcases d with ⟨⟨gp, base⟩, b⟩
    obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, htail, hb, hr_pos, hb_pos⟩ := h
    have henv' : GmEnv w (mkGmParams w N off) base := ⟨N, off, hw, hN, rfl, hfit⟩
    have ⟨hr_idx, hptr_del, h1_lt, hgm1_pos, _, _, hown_last, _, _⟩ :=
      gmRemoveTail_idxBounds hb_pos hb hr_pos htail
    dsimp only [gmRIdx] at hr_pos hptr_del
    simp only [succinct_param_simps, clientState_readGmSliceProg] at *
    try simp only [clientResult_readGmSliceProg s hr_idx,
      clientResult_readGmSliceProg s h1_lt] at *
    gmSide hw hN

theorem validProg_gmRemoveTailRead {w N off base b : ℕ} {s : Memory.State}
    (hw : 0 < w) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (htail : TailBijection N (gmSliceAt (base + off) N w s.mem)
      (fun b' => gmSliceAt (base + off) N w s.mem (gmRIdx b'))
      (gmSliceAt (base + off) N w s.mem 1))
    (hr_pos : 1 ≤ gmSliceAt (base + off) N w s.mem (gmRIdx b)) :
    ValidProg w (gmFrontier base off N w) s
      (gmRemoveTailReadProg ((mkGmParams w N off, base), b)) := by
  have ⟨hr_idx, hptr_del, h1_lt, _, _, _, hown_last, _, _⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  dsimp only [gmRIdx] at hptr_del
  dsimp only [gmRemoveTailReadProg, succinct_param_simps]
  valid_prog with [clientState_readGmSliceProg, clientResult_readGmSliceProg]

/-- Write phase of tail removal on a `GlobalMeta` slice `(gp, base)`: applies the four descriptor
updates of `gmTailWrite` from `info`. -/
@[expose] def gmRemoveTailWriteProg :
    ((GmParams × ℕ) × ℕ) × GmTailRemoveInfo → Memory.Prog Unit
  | (((gp, base), b), info) => do
    writeGmSliceProg (((gp, base), gp.gmTailPtrBase + info.dLast), info.tDel)
    writeGmSliceProg (((gp, base), gp.gmTailOwnerBase + info.tDel), info.dLast)
    writeGmSliceProg (((gp, base), 4 + 3 * b + 1), info.rDel)
    writeGmSliceProg (((gp, base), 1), info.tLast)

@[simp] theorem memoryCost_gmRemoveTailWriteProg
    (d : ((GmParams × ℕ) × ℕ) × GmTailRemoveInfo) (s : Memory.State) :
    memoryCost (gmRemoveTailWriteProg d) s = 16 := by
  rcases d with ⟨⟨⟨gp, base⟩, b⟩, info⟩
  simp [gmRemoveTailWriteProg, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]

/-- Pure `GmSliceFrame` and `gmRemoveTail` effect of `gmRemoveTailWriteProg` applied to the
descriptor quadruple read from a `TailBijection` state. -/
private theorem gmRemoveTailWriteProg_effect {w N off base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N) (s : Memory.State)
    (htail : TailBijection N (gmSliceAt (base + off) N w s.mem)
      (fun b' => gmSliceAt (base + off) N w s.mem (gmRIdx b'))
      (gmSliceAt (base + off) N w s.mem 1))
    (hr_pos : 1 ≤ gmSliceAt (base + off) N w s.mem (gmRIdx b)) :
    let gm := gmSliceAt (base + off) N w s.mem
    let info : GmTailRemoveInfo :=
      ⟨gm (gmRIdx b) - 1, gm (gmTailPtrIdx N b (gm (gmRIdx b) - 1)),
        gm 1 - 1, gm (gmTailOwnerIdx N (gm 1 - 1))⟩
    let s' := (Memory.spec 0).clientState s
      (gmRemoveTailWriteProg (((mkGmParams w N off, base), b), info))
    GmSliceFrame (base + off) N w s s' ∧
    gmSliceAt (base + off) N w s'.mem = gmRemoveTail N gm b := by
  have ⟨hr_idx, hptr_del, h1_lt, _, hnt_le, ht_del_lt, _, hptr_last, hown_del⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  have hfit {x} (h : x ≤ globalMetaLen N) := lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos h
  simp only [gmRemoveTailWriteProg, succinct_param_simps, clientState_bind]
  refine ⟨(gmSliceFrame_writeGmSliceProg hw hptr_last s).trans
    ((gmSliceFrame_writeGmSliceProg hw hown_del _).trans
      ((gmSliceFrame_writeGmSliceProg hw hr_idx _).trans
        (gmSliceFrame_writeGmSliceProg hw h1_lt _))), ?_⟩
  rw [gmSliceAt_writeGmSliceProg hw h1_lt (lt_two_pow_globalPtrBits_of_le_n_max (by omega)),
    gmSliceAt_writeGmSliceProg hw hr_idx (hfit (by wram_omega [hptr_del])),
    gmSliceAt_writeGmSliceProg hw hown_del (hfit (by wram_omega [hptr_last])),
    gmSliceAt_writeGmSliceProg hw hptr_last (lt_two_pow_globalPtrBits_of_le_n_max (by omega))]
  rfl

/-- Precondition for `gmRemoveTailWriteProg`. -/
private def GmRemoveTailWritePre (w : ℕ) :
    ((GmParams × ℕ) × ℕ) × GmTailRemoveInfo → Memory.State → Prop
  | (((gp, base), b), info), _ =>
    GmEnv w gp base ∧
    0 < bucketBits gp.nMax ∧
    b < numBuckets gp.nMax ∧
    gmTailPtrBase gp.nMax + info.dLast < globalMetaLen gp.nMax ∧
    gmTailOwnerBase gp.nMax + info.tDel < globalMetaLen gp.nMax

private theorem realizesBounded_gmRemoveTailWrite :
    RealizesBounded .exact gmRemoveTailWriteProg
      (WordEncoding.encode (α := ((GmParams × ℕ) × ℕ) × GmTailRemoveInfo))
      (WordEncoding.encode (α := Unit))
      GmRemoveTailWritePre (fun _ _ => 0) := by
  have hwgm := realizesBounded_writeGmSlice
  unfold gmRemoveTailWriteProg
  realize
  all_goals
    rcases d with ⟨⟨⟨gp, base⟩, b⟩, info⟩
    obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, hb_pos, hb, hptr_last, hown_del⟩ := h
    have henv' : GmEnv w (mkGmParams w N off) base := ⟨N, off, hw, hN, rfl, hfit⟩
    have hr_idx : 4 + 3 * b + 1 < globalMetaLen N := gmRIdx_lt hb_pos hb
    have h1_lt : 1 < globalMetaLen N := by wram_omega
    simp only [succinct_param_simps] at *
    gmSide hw hN

theorem validProg_gmRemoveTailWrite {w N off base b : ℕ} {info : GmTailRemoveInfo}
    {s : Memory.State} (hw : 0 < w) (hN : N < 2 ^ w) (hb_pos : 0 < bucketBits N)
    (hb : b < numBuckets N)
    (hptr : gmTailPtrBase N + info.dLast < globalMetaLen N)
    (hown : gmTailOwnerBase N + info.tDel < globalMetaLen N) :
    ValidProg w (gmFrontier base off N w) s
      (gmRemoveTailWriteProg (((mkGmParams w N off, base), b), info)) := by
  have hr_idx : 4 + 3 * b + 1 < globalMetaLen N := gmRIdx_lt hb_pos hb
  have h1_lt : 1 < globalMetaLen N := by wram_omega
  dsimp only [gmRemoveTailWriteProg, succinct_param_simps]
  valid_prog

/-- Metadata-only tail removal on a `GlobalMeta` slice `(gp, base)` (`gmRemoveTail` without
touching item arrays). -/
@[expose] def gmRemoveTailOnlyProg : (GmParams × ℕ) × ℕ → Memory.Prog Unit
  | ((gp, base), b) => do
    let info ← gmRemoveTailReadProg ((gp, base), b)
    gmRemoveTailWriteProg (((gp, base), b), info)

@[simp] theorem memoryCost_gmRemoveTailOnlyProg (d : (GmParams × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (gmRemoveTailOnlyProg d) s = 24 := by
  rcases d with ⟨⟨gp, base⟩, b⟩
  simp [gmRemoveTailOnlyProg, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind]

/-- Pure `GmSliceFrame` and `gmRemoveTail` effect of `gmRemoveTailOnlyProg`. -/
theorem gmRemoveTailOnlyProg_effect {w N off base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N) (s : Memory.State)
    (htail : TailBijection N (gmSliceAt (base + off) N w s.mem)
      (fun b' => gmSliceAt (base + off) N w s.mem (gmRIdx b'))
      (gmSliceAt (base + off) N w s.mem 1))
    (hr_pos : 1 ≤ gmSliceAt (base + off) N w s.mem (gmRIdx b)) :
    let s' := (Memory.spec 0).clientState s (gmRemoveTailOnlyProg ((mkGmParams w N off, base), b))
    GmSliceFrame (base + off) N w s s' ∧
    gmSliceAt (base + off) N w s'.mem =
      gmRemoveTail N (gmSliceAt (base + off) N w s.mem) b := by
  dsimp only [gmRemoveTailOnlyProg]
  rw [StateTransitionSpec.clientState_bind, clientState_gmRemoveTailReadProg,
    clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos]
  exact gmRemoveTailWriteProg_effect hw hb_pos hb s htail hr_pos

theorem realizesBounded_gmRemoveTailOnly :
    RealizesBounded .exact gmRemoveTailOnlyProg
      (WordEncoding.encode (α := (GmParams × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
      GmRemoveTailPre (fun _ _ => 0) := by
  have hrd := realizesBounded_gmRemoveTailRead
  have hwr := realizesBounded_gmRemoveTailWrite
  unfold gmRemoveTailOnlyProg
  realize
  · exact h
  · rcases d with ⟨⟨gp, base⟩, b⟩
    obtain ⟨⟨N, off, hw, hN, rfl, hfit⟩, htail, hb, hr_pos, hb_pos⟩ := h
    have ⟨_, _, _, _, _, _, _, hptr_last, hown_del⟩ := gmRemoveTail_idxBounds hb_pos hb hr_pos htail
    simp only [succinct_param_simps] at *
    rw [clientState_gmRemoveTailReadProg,
      clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos]
    exact ⟨⟨N, off, hw, hN, rfl, hfit⟩, hb_pos, hb, hptr_last, hown_del⟩

theorem validProg_gmRemoveTailOnly {w N off base b : ℕ} {s : Memory.State}
    (hw : 0 < w) (hN : N < 2 ^ w) (hb_pos : 0 < bucketBits N) (hb : b < numBuckets N)
    (htail : TailBijection N (gmSliceAt (base + off) N w s.mem)
      (fun b' => gmSliceAt (base + off) N w s.mem (gmRIdx b'))
      (gmSliceAt (base + off) N w s.mem 1))
    (hr_pos : 1 ≤ gmSliceAt (base + off) N w s.mem (gmRIdx b)) :
    ValidProg w (gmFrontier base off N w) s
      (gmRemoveTailOnlyProg ((mkGmParams w N off, base), b)) := by
  have ⟨_, _, _, _, _, _, _, hptr_last, hown_del⟩ := gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  refine validProg_bind (validProg_gmRemoveTailRead hw hb_pos hb htail hr_pos) ?_
  rw [clientState_gmRemoveTailReadProg, clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos]
  exact validProg_gmRemoveTailWrite hw hN hb_pos hb hptr_last hown_del

/-! ## Section 5: Fixed-dictionary `removeLastTailItemProg` -/

/-- Parameter-free `Memory.Prog` operation removing the last tail item of bucket
`b = dictReadIdx d` at `base = dictReadBase d`. -/
@[expose]
def removeLastTailItemGenProg (d : DictParams × (ℕ × ℕ)) : Memory.Prog Unit := do
  let info ← gmRemoveTailReadProg ((dpToGmParams d.1, dictReadBase d), dictReadIdx d)
  let g_last := dpNMaxSubOne d.1 - info.tLast
  let g_del := dpNMaxSubOne d.1 - info.tDel
  let q_move ← readQuotGenProg (d.1, (dictReadBase d, g_last))
  writeQuotGenProg (d.1, ((dictReadBase d, g_del), q_move))
  let v_move ← readValGenProg (d.1, (dictReadBase d, g_last))
  writeValGenProg (d.1, ((dictReadBase d, g_del), v_move))
  gmRemoveTailWriteProg (((dpToGmParams d.1, dictReadBase d), dictReadIdx d), info)

/-- `Memory.Prog` operation removing the last tail item of bucket `b = d.2` at `base = d.1`
(`0 < bucketBits n_max`, `1 ≤ gm (gmRIdx b)`), compacting the tail pool by moving the payload at
physical slot `(n_max - 1) - (gm 1 - 1)` into `(n_max - 1) - t_del` and updating `GlobalMeta` via
`gmRemoveTail`. -/
@[expose]
def removeLastTailItemProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ) : Memory.Prog Unit :=
  removeLastTailItemGenProg (mkDictParams U V w n_max h_space, d)

@[simp] theorem removeLastTailItemGenProg_mk (U V w n_max h_space : ℕ) (d : ℕ × ℕ) :
    removeLastTailItemGenProg (mkDictParams U V w n_max h_space, d) =
      removeLastTailItemProg U V w n_max h_space d := rfl

@[simp]
theorem memoryCost_removeLastTailItemProg (U V w n_max h_space : ℕ) (d : ℕ × ℕ)
    (s : Memory.State) :
    memoryCost (removeLastTailItemProg U V w n_max h_space d) s = 36 := by
  simp [removeLastTailItemProg, ← PFunctor.FreeM.bind_eq_bind, memoryCost_bind,
    removeLastTailItemGenProg]

/-- Pure state effect of `removeLastTailItemProg`. -/
theorem removeLastTailItemProg_effect {U V w n_max h_space base b : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max) (hb : b < numBuckets n_max)
    (s : Memory.State)
    (htail : TailBijection n_max (gmAt base U V w n_max h_space s.mem)
      (fun b => gmAt base U V w n_max h_space s.mem (gmRIdx b))
      (gmAt base U V w n_max h_space s.mem 1))
    (hr_pos : 1 ≤ gmAt base U V w n_max h_space s.mem (gmRIdx b)) :
    let gm := gmAt base U V w n_max h_space s.mem
    let s' := (Memory.spec 0).clientState s (removeLastTailItemProg U V w n_max h_space (base, b))
    s'.frontier = s.frontier ∧
    (∀ a, ¬(base + offQuot h_space ≤ a ∧
        a < base + totalSpace U V w n_max h_space) → s'.mem a = s.mem a) ∧
    quotAt base U w n_max h_space s'.mem =
      Function.update (quotAt base U w n_max h_space s.mem)
        (n_max - 1 - gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)))
        (quotAt base U w n_max h_space s.mem (n_max - 1 - (gm 1 - 1))) ∧
    valAt base U V w n_max h_space s'.mem =
      Function.update (valAt base U V w n_max h_space s.mem)
        (n_max - 1 - gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)))
        (valAt base U V w n_max h_space s.mem (n_max - 1 - (gm 1 - 1))) ∧
    lmAt base U V w n_max h_space s'.mem = lmAt base U V w n_max h_space s.mem ∧
    gmAt base U V w n_max h_space s'.mem = gmRemoveTail n_max gm b := by
  intro gm s'
  obtain ⟨-, -, -, hgm1_pos, hnt_le, ht_del_lt, -, -, -⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  let g_last := n_max - 1 - (gm 1 - 1)
  let g_del := n_max - 1 - gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1))
  have hg_last : g_last < n_max := by omega
  have hg_del : g_del < n_max := by omega
  set s₁ := (Memory.spec 0).clientState s
    (writeQuotProg U w n_max h_space ((base, g_del), quotAt base U w n_max h_space s.mem g_last))
  have he1 := @writeQuotProg_effect U V _ _ h_space base g_del
    (quotAt base U w n_max h_space s.mem g_last) hw hg_del (quotAt_lt ..) s
  set s₂ := (Memory.spec 0).clientState s₁
    (writeValProg U V w n_max h_space
      ((base, g_del), valAt base U V w n_max h_space s₁.mem g_last))
  have he2 := @writeValProg_effect U V _ _ h_space base g_del
    (valAt base U V w n_max h_space s₁.mem g_last) hw hg_del (valAt_lt ..) s₁
  have hgm2 : gmSliceAt (base + offGM U V w n_max h_space) n_max w s₂.mem = gm :=
    he2.2.2.2.2.2.trans he1.2.2.2.2.2
  obtain ⟨hfr3, hgm3⟩ := gmRemoveTailWriteProg_effect (off := offGM U V w n_max h_space)
    hw hb_pos hb s₂ (by rwa [hgm2]) (by rwa [hgm2])
  have he3 := hfr3.toGmFrame.effect hw hgm3
  rw [hgm2] at he3
  have hs' : s' = (Memory.spec 0).clientState s₂
      (gmRemoveTailWriteProg
        (((mkGmParams w n_max (offGM U V w n_max h_space), base), b),
          ⟨gm (gmRIdx b) - 1, gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)),
            gm 1 - 1, gm (gmTailOwnerIdx n_max (gm 1 - 1))⟩)) := by
    simp only [s', removeLastTailItemProg, removeLastTailItemGenProg, readQuotGenProg_mk,
      writeQuotGenProg_mk, readValGenProg_mk, writeValGenProg_mk, succinct_param_simps,
      StateTransitionSpec.clientState_bind, clientState_gmRemoveTailReadProg,
      clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos, gmSliceAt_dict_eq,
      clientState_readQuotProg, clientState_readValProg]
    rw [clientResult_readQuotProg s hg_last, clientResult_readValProg s₁ hg_last]
  rw [hs']
  exact ⟨by rw [he3.1, he2.1, he1.1],
    fun a ha => by rw [he3.2.1 a (by wram_omega [ha]), he2.2.1 a (by wram_omega [ha]),
      he1.2.1 a (by wram_omega [ha])],
    by rw [he3.2.2.1, he2.2.2.1, he1.2.2.1],
    by rw [he3.2.2.2.1, he2.2.2.2.1, he1.2.2.2.1],
    by rw [he3.2.2.2.2.1, he2.2.2.2.2.1, he1.2.2.2.2.1], he3.2.2.2.2.2⟩

/-- Precondition for `removeLastTailItemProg`. -/
@[expose]
def RemoveLastTailItemPre (U V w₀ n_max h_space w base b : ℕ) (s : Memory.State) : Prop :=
  DictEnvGen w (mkDictParams U V w₀ n_max h_space) base ∧
  TailBijection n_max (gmAt base U V w₀ n_max h_space s.mem)
    (fun b' => gmAt base U V w₀ n_max h_space s.mem (gmRIdx b'))
    (gmAt base U V w₀ n_max h_space s.mem 1) ∧
  b < numBuckets n_max ∧
  1 ≤ gmAt base U V w₀ n_max h_space s.mem (gmRIdx b) ∧
  0 < bucketBits n_max

/-- Parameter-free precondition for `removeLastTailItemGenProg`. -/
@[expose]
def RemoveLastTailItemGenPre (w : ℕ) (d : DictParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  DictEnvGen w d.1 (dictReadBase d) ∧
  RemoveLastTailItemPre (dpU d.1) (dpV d.1) (dpW d.1) (dpNMax d.1) (dpHSpace d.1)
    w (dictReadBase d) (dictReadIdx d) s

@[simp] theorem removeLastTailItemGenPre_mk (U V w₀ n_max h_space w : ℕ) (d : ℕ × ℕ)
    (s : Memory.State) :
    RemoveLastTailItemGenPre w (mkDictParams U V w₀ n_max h_space, d) s ↔
      RemoveLastTailItemPre U V w₀ n_max h_space w d.1 d.2 s :=
  ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem realizes_removeLastTailItemGen :
    Realizes .exact removeLastTailItemGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      RemoveLastTailItemGenPre
      (fun _ _ => 0) := by
  realizeDictWith [removeLastTailItemGenPre_mk] using
    [realizesBounded_gmRemoveTailRead.toRealizes, realizesBounded_gmRemoveTailWrite.toRealizes,
      realizes_readQuotGen, realizes_writeQuotGen, realizes_readValGen, realizes_writeValGen]
  all_goals
    obtain ⟨hdict, htail, hb, hr_pos, hb_pos⟩ := h
    have ⟨_, _, _, hgm1_pos, hnt_le, ht_del_lt, _, hptr_last, hown_del⟩ :=
      gmRemoveTail_idxBounds hb_pos hb hr_pos htail
    try simp only [clientState_gmRemoveTailReadProg,
      clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos, gmSliceAt_dict_eq] at *
    first | exact hdict | exact ⟨hdict.toGmEnv, htail, hb, hr_pos, hb_pos⟩
          | exact ⟨hdict.toGmEnv, hb_pos, hb, hptr_last, hown_del⟩ | omega

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
