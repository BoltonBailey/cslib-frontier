/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctProg
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.StrideOmega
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
  exact ⟨by update_simp, by update_simp, by update_simp,
    fun b' hb' hne => by update_simp, fun b' hb' => by update_simp,
    fun b' hb' => by update_simp, fun b' hb' s hs => by update_simp,
    fun idx hidx => by update_simp⟩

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

theorem tailBijection_gmAppendTail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (hr : gm (gmRIdx b) < tailCapPerBucket n_max)
    (ht : gm 1 < maxTailItems n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    TailBijection n_max (gmAppendTail n_max gm b)
      (fun b' => gmAppendTail n_max gm b (gmRIdx b')) (gmAppendTail n_max gm b 1) := by
  have hpres := gmAppendTail_preserves_nonTail gm hb hr ht
  obtain ⟨hptr_val, hown_val⟩ := gmAppendTail_tail gm hb hr ht
  set d_new := b * tailCapPerBucket n_max + gm (gmRIdx b)
  have hd_lt : d_new < maxTailItems n_max := mul_tailCapPerBucket_add_lt_maxTailItems hb hr
  have hr_fn (b' : ℕ) (hb' : b' < numBuckets n_max) :
      gmAppendTail n_max gm b (gmRIdx b') =
        if b' = b then gm (gmRIdx b) + 1 else gm (gmRIdx b') := by
    split_ifs with heq
    exacts [heq ▸ hpres.2.2.1, hpres.2.2.2.1 b' hb' heq]
  have hslot_info (b' : ℕ) (hb' : b' < numBuckets n_max) (r' : ℕ)
      (hr' : r' < gmAppendTail n_max gm b (gmRIdx b')) :
      b' * tailCapPerBucket n_max + r' < maxTailItems n_max ∧
      (b' * tailCapPerBucket n_max + r' ≠ d_new → r' < gm (gmRIdx b')) := by
    rw [hr_fn b' hb'] at hr'
    split_ifs at hr' with heq
    · subst heq
      refine ⟨mul_tailCapPerBucket_add_lt_maxTailItems hb' (by omega), fun hne => ?_⟩
      exact Nat.lt_of_le_of_ne (by omega) fun h => hne (by simp [d_new, h])
    · exact ⟨mul_tailCapPerBucket_add_lt_maxTailItems hb' (hr'.trans_le (htail.r_le b' hb')),
        fun _ => hr'⟩
  refine ⟨rfl, by rw [hpres.2.1]; omega,
    fun b' hb' => by
      rw [hr_fn b' hb']
      split_ifs
      exacts [by omega, htail.r_le b' hb'],
    fun b' hb' r' hr' => ?_, fun b' hb' r' hr' => ?_, fun t ht' => ?_⟩
  · obtain ⟨hd'_lt, hold⟩ := hslot_info b' hb' r' hr'
    rw [gmTailPtrIdx, hptr_val _ hd'_lt, hpres.2.1]
    split_ifs with hdeq
    exacts [Nat.lt_succ_self _, Nat.lt_succ_of_lt (htail.ptr_lt b' hb' r' (hold hdeq))]
  · obtain ⟨hd'_lt, hold⟩ := hslot_info b' hb' r' hr'
    rw [gmTailPtrIdx, hptr_val _ hd'_lt]
    split_ifs with hdeq
    · simp [hown_val (gm 1) ht, hdeq]
    · have ht'_lt := htail.ptr_lt b' hb' r' (hold hdeq)
      rw [← gmTailPtrIdx, hown_val _ (lt_trans ht'_lt ht), ite_eq_right (by omega)]
      exact htail.owner_ptr b' hb' r' (hold hdeq)
  · dsimp only
    rw [hpres.2.1] at ht'
    rw [hown_val t (by omega)]
    split_ifs with hteq
    · have ⟨hd, hm⟩ := mul_add_div_mod_of_lt (b := b) hr
      rw [hd, hm, hr_fn b hb, hptr_val _ hd_lt]
      simp [hb, hteq.symm]
    · have ht_old : t < gm 1 := by omega
      obtain ⟨hb_d, hr_d, hptr_d⟩ := htail.owner_valid t ht_old
      set d := gm (gmTailOwnerIdx n_max t)
      have hd_ne : d ≠ d_new := fun heq => by
        obtain ⟨hb_eq, hr_eq⟩ := flat_descriptor_inj
          (hr_d.trans_le (htail.r_le _ hb_d)) hr ((Nat.div_add_mod' d _).trans heq)
        exact (hb_eq ▸ hr_d).ne hr_eq
      refine ⟨hb_d, ?_, by
        rw [hptr_val d (htail.owner_lt_maxTailItems ht_old), ite_eq_right hd_ne, hptr_d]⟩
      rw [hr_fn _ hb_d]
      split_ifs with hbeq
      exacts [Nat.lt_succ_of_lt (hbeq ▸ hr_d), hr_d]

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
  obtain ⟨hptr_val, _⟩ := gmAppendTail_tail gm hb hr ht
  have ⟨hptr, _⟩ := slabBijection_gmAppendTail hb hr ht hslab
  refine ⟨?_, fun b' hb' j hj => ?_⟩
  · unfold slotOf
    rw [ite_eq_right hb0, hpres.2.2.2.2.1 b hb, ite_eq_right (by omega),
      Nat.add_sub_cancel_left, gmTailPtrIdx,
      hptr_val _ (mul_tailCapPerBucket_add_lt_maxTailItems hb hr), ite_eq_left rfl]
  · simp only [bCount, hb0, ↓reduceIte, hb'] at hj
    simp only [slotOf, hb0, ↓reduceIte, hpres.2.2.2.2.1 b' hb']
    split_ifs with hj_slab
    · rw [hptr]
    · have hr'_cap : j - gm (gmQIdx b') * slabSize n_max < tailCapPerBucket n_max :=
        lt_of_lt_of_le (by omega) (htail.r_le b' hb')
      have hne : b' * tailCapPerBucket n_max + (j - gm (gmQIdx b') * slabSize n_max) ≠
          b * tailCapPerBucket n_max + gm (gmRIdx b) := fun heq => by
        obtain ⟨rfl, _⟩ := flat_descriptor_inj hr'_cap hr heq
        omega
      rw [gmTailPtrIdx, hptr_val _ (mul_tailCapPerBucket_add_lt_maxTailItems hb' hr'_cap),
        ite_eq_right hne]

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
  have hpres := gmRemoveTail_preserves_nonTail hb hr_pos htail
  obtain ⟨hptr_val, hown_val⟩ := gmRemoveTail_tail hb hr_pos htail
  set r_del := gm (gmRIdx b) - 1
  set d_del := b * tailCapPerBucket n_max + r_del
  set t_del := gm (gmTailPtrIdx n_max b r_del)
  set t_last := gm 1 - 1
  set d_last := gm (gmTailOwnerIdx n_max t_last)
  have hr_del_cap : r_del < tailCapPerBucket n_max := lt_of_lt_of_le (by omega) (htail.r_le b hb)
  have ht_del_lt : t_del < gm 1 := htail.ptr_lt b hb r_del (by omega)
  have ht_last_lt : t_last < gm 1 := by omega
  obtain ⟨hb_last, hr_last, hptr_last⟩ := htail.owner_valid t_last ht_last_lt
  have hown_del : gm (gmTailOwnerIdx n_max t_del) = d_del := htail.owner_ptr b hb r_del (by omega)
  have hr_fn (b' : ℕ) (hb' : b' < numBuckets n_max) :
      gmRemoveTail n_max gm b (gmRIdx b') = if b' = b then r_del else gm (gmRIdx b') := by
    split_ifs with heq
    exacts [heq ▸ hpres.2.2.1, hpres.2.2.2.1 b' hb' heq]
  have hslot_info {b' r' : ℕ} (hb' : b' < numBuckets n_max)
      (hr' : r' < gmRemoveTail n_max gm b (gmRIdx b')) :
      r' < gm (gmRIdx b') ∧ b' * tailCapPerBucket n_max + r' < maxTailItems n_max ∧
      b' * tailCapPerBucket n_max + r' ≠ d_del := by
    rw [hr_fn b' hb'] at hr'
    split_ifs at hr' with heq
    · subst heq
      exact ⟨by omega, mul_tailCapPerBucket_add_lt_maxTailItems hb' (by omega), fun h => by omega⟩
    · have hr'_cap := hr'.trans_le (htail.r_le b' hb')
      exact ⟨hr', mul_tailCapPerBucket_add_lt_maxTailItems hb' hr'_cap,
        fun h => heq (flat_descriptor_inj hr'_cap hr_del_cap h).1⟩
  have howner_r (d : ℕ) (hbd : d / tailCapPerBucket n_max < numBuckets n_max)
      (hrd : d % tailCapPerBucket n_max < gm (gmRIdx (d / tailCapPerBucket n_max)))
      (hne : d ≠ d_del) :
      d % tailCapPerBucket n_max <
        gmRemoveTail n_max gm b (gmRIdx (d / tailCapPerBucket n_max)) := by
    rw [hr_fn _ hbd]
    split_ifs with hbeq
    · exact Nat.lt_of_le_of_ne (by rw [hbeq] at hrd; omega) fun h =>
        hne (by rw [← Nat.div_add_mod' d (tailCapPerBucket n_max), hbeq, h])
    · exact hrd
  refine ⟨rfl, by rw [hpres.2.1]; have := htail.ntails_le; omega,
    fun b' hb' => by
      rw [hr_fn b' hb']
      split_ifs
      exacts [by have := htail.r_le b hb; omega, htail.r_le b' hb'],
    fun b' hb' r' hr' => ?_, fun b' hb' r' hr' => ?_, fun t ht' => ?_⟩
  · obtain ⟨hr'_old, hd'_lt, hne_del⟩ := hslot_info hb' hr'
    rw [gmTailPtrIdx, hptr_val _ hd'_lt, hpres.2.1]
    split_ifs with hdeq
    · exact Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt ht_del_lt) fun (h : t_del = t_last) =>
        hne_del (by rw [hdeq, ← hown_del, h])
    · exact Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (htail.ptr_lt b' hb' r' hr'_old))
        fun (h : gm (gmTailPtrIdx n_max b' r') = t_last) =>
          hdeq (by rw [← htail.owner_ptr b' hb' r' hr'_old, h])
  · obtain ⟨hr'_old, hd'_lt, hne_del⟩ := hslot_info hb' hr'
    rw [gmTailPtrIdx, hptr_val _ hd'_lt]
    split_ifs with hdeq
    · simp [hown_val t_del (ht_del_lt.trans_le htail.ntails_le), hdeq]
    · have ht'_lt := htail.ptr_lt b' hb' r' hr'_old
      have ht'_ne : gm (gmTailPtrIdx n_max b' r') ≠ t_del := fun h =>
        hne_del (by rw [← htail.owner_ptr b' hb' r' hr'_old, h, hown_del])
      rw [← gmTailPtrIdx, hown_val _ (ht'_lt.trans_le htail.ntails_le), ite_eq_right ht'_ne]
      exact htail.owner_ptr b' hb' r' hr'_old
  · dsimp only
    rw [hpres.2.1] at ht'
    have ht_old : t < gm 1 := by omega
    rw [hown_val t (ht_old.trans_le htail.ntails_le)]
    split_ifs with hteq
    · have hne : d_last ≠ d_del := fun heq =>
        (hteq ▸ ht').ne' (hptr_last.symm.trans (congrArg (gm ∘ gmTailPtrFlatIdx n_max) heq))
      exact ⟨hb_last, howner_r d_last hb_last hr_last hne,
        by rw [hptr_val d_last (htail.owner_lt_maxTailItems ht_last_lt)]; simp [hteq.symm]⟩
    · obtain ⟨hb_t, hr_t, hptr_t⟩ := htail.owner_valid t ht_old
      set d_t := gm (gmTailOwnerIdx n_max t)
      have hne_del : d_t ≠ d_del := fun heq =>
        hteq (hptr_t.symm.trans (congrArg (fun x => gm (gmTailPtrFlatIdx n_max x)) heq))
      have hne_last : d_t ≠ d_last := fun heq => ht'.ne (by rw [← hptr_t, heq, hptr_last])
      exact ⟨hb_t, howner_r d_t hb_t hr_t hne_del,
        by rw [hptr_val d_t (htail.owner_lt_maxTailItems ht_old), ite_eq_right hne_last, hptr_t]⟩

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
  obtain ⟨hptr_val, _⟩ := gmRemoveTail_tail hb hr_pos htail
  have ⟨hptr, _⟩ := slabBijection_gmRemoveTail hb hr_pos htail hslab
  set r_del := gm (gmRIdx b) - 1
  set t_del := gm (gmTailPtrIdx n_max b r_del)
  set t_last := gm 1 - 1
  have hr_del_cap : r_del < tailCapPerBucket n_max := lt_of_lt_of_le (by omega) (htail.r_le b hb)
  have ht_del_lt : t_del < gm 1 := htail.ptr_lt b hb r_del (by omega)
  have hown_del : gm (gmTailOwnerIdx n_max t_del) = b * tailCapPerBucket n_max + r_del :=
    htail.owner_ptr b hb r_del (by omega)
  have hptr_last := (htail.owner_valid t_last (by omega)).2.2
  refine ⟨fun b' hb' j hj => ?_, fun g hg => Function.update_of_ne (by omega) ..⟩
  unfold bCount at hj; simp only [hb0, ↓reduceIte, hb', hpres.2.2.2.2.1 b' hb'] at hj
  unfold slotOf; rw [ite_eq_right hb0, ite_eq_right hb0, hpres.2.2.2.2.1 b' hb']
  split_ifs with hj_slab
  · rw [hptr]
    have hp_lt : slabPtrOf n_max gm b' (j / slabSize n_max) < gm 0 :=
      hslab.ptr_lt b' hb' _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))
    exact Function.update_of_ne (by stride_omega [slabSize_pos n_max]) ..
  · set r' := j - gm (gmQIdx b') * slabSize n_max
    have hr'_new : r' < gmRemoveTail n_max gm b (gmRIdx b') := by omega
    have hr'_old : r' < gm (gmRIdx b') := by
      rcases eq_or_ne b' b with rfl | hne
      · rw [hpres.2.2.1] at hr'_new; omega
      · rwa [hpres.2.2.2.1 b' hb' hne] at hr'_new
    have hr'_cap := lt_of_lt_of_le hr'_old (htail.r_le b' hb')
    have hd'_lt := mul_tailCapPerBucket_add_lt_maxTailItems hb' hr'_cap
    rw [gmTailPtrIdx, hptr_val _ hd'_lt]
    split_ifs with hdeq
    · rw [Function.update_self, ← hptr_last, ← hdeq, ← gmTailPtrIdx]
    · have ht'_lt := htail.ptr_lt b' hb' r' hr'_old
      have hne_del : b' * tailCapPerBucket n_max + r' ≠ b * tailCapPerBucket n_max + r_del := by
        intro heq; obtain ⟨rfl, _⟩ := flat_descriptor_inj hr'_cap hr_del_cap heq
        rw [hpres.2.2.1] at hr'_new; omega
      have ht'_ne : gm (gmTailPtrIdx n_max b' r') ≠ t_del := fun heq =>
        hne_del (by rw [← htail.owner_ptr b' hb' r' hr'_old, heq, hown_del])
      exact Function.update_of_ne (by unfold gmTailPtrIdx at ht'_lt ht'_ne; omega) ..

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
  let d_new := b * tailCapPerBucket n_max + gm (gmRIdx b)
  have hd_new_lt := mul_tailCapPerBucket_add_lt_maxTailItems hb hr_lt
  have hinj : Set.InjOn (fun t => gm (gmTailOwnerIdx n_max t)) (Finset.range (gm 1)) :=
    fun t₁ ht₁ t₂ ht₂ heq =>
      (htail.owner_valid t₁ (Finset.mem_range.mp ht₁)).2.2.symm.trans
        ((congrArg (fun x => gm (gmTailPtrFlatIdx n_max x)) heq).trans
          (htail.owner_valid t₂ (Finset.mem_range.mp ht₂)).2.2)
  have hsub : (Finset.range (gm 1)).image (fun t => gm (gmTailOwnerIdx n_max t)) ⊆
      (Finset.range (maxTailItems n_max)).erase d_new := fun d hd => by
    rcases Finset.mem_image.mp hd with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    refine Finset.mem_erase.mpr ⟨fun heq => (htail.owner_valid t ht).2.1.ne ?_,
      Finset.mem_range.mpr (htail.owner_lt_maxTailItems ht)⟩
    rw [heq, (mul_add_div_mod_of_lt hr_lt).1, (mul_add_div_mod_of_lt hr_lt).2]
  finset_card [Finset.card_image_of_injOn hinj, Finset.card_range (gm 1),
    Finset.card_range (maxTailItems n_max), (Finset.mem_range.mpr hd_new_lt : d_new ∈ _)]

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
  set gm := gmAt base U V w n_max h_space s.mem
  have hr_idx : 4 + 3 * b + 1 < globalMetaLen n_max := gmRIdx_lt hb_pos hb
  have h1_lt : 1 < globalMetaLen n_max := by wram_omega
  have hptr_lt := gmTailPtrIdx_lt hb_pos hb hr_lt
  have ht_cap := ntails_lt_maxTailItems_of_r_lt hb hr_lt htail
  have hmax_le := maxTailItems_le n_max
  have hown_lt := gmTailOwnerIdx_lt hb_pos ht_cap
  have eff := writeGM_tailWrite_effect (U := U) (V := V) (w := w) (h_space := h_space)
    (base := base) (b := b) (d := b * tailCapPerBucket n_max + gm (gmRIdx b)) (t := gm 1)
    (r := gm (gmRIdx b) + 1) (nt := gm 1 + 1) hw s hptr_lt
    (lt_two_pow_globalPtrBits_of_le_n_max (by omega)) hown_lt
    (lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos (by wram_omega [hptr_lt]))
    hr_idx (lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos (by wram_omega [hptr_lt]))
    h1_lt (lt_two_pow_globalPtrBits_of_le_n_max (by omega))
  simp only [s', appendTailItemProg, appendTailItemGenProg, readGMGenProg_mk, writeGMGenProg_mk,
    succinct_param_simps]
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    clientState_readGMProg, clientResult_readGMProg s hr_idx,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    clientState_readGMProg, clientResult_readGMProg s h1_lt]
  simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  exact ⟨rfl, eff⟩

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
  have hmax_le := maxTailItems_le n_max
  have hcap_le := tailCapPerBucket_le_globalMetaLen hb_pos
  intro r_b t_new; dsimp only [r_b, t_new]
  rw [clientState_readGMProg, clientResult_readGMProg s hr_idx, clientResult_readGMProg s h1_idx]
  exact ⟨hr_idx, h1_idx, gmTailPtrIdx_lt hb_pos hb hr_lt, gmTailOwnerIdx_lt hb_pos ht_cap,
    by change gmAt d.1 U V w₀ n_max h_space s.mem (gmRIdx d.2) + 1 ≤ _; omega, by omega⟩

theorem realizes_appendTailItemGen :
    Realizes .exact appendTailItemGenProg
      (WordEncoding.encode (α := DictParams × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      AppendTailItemGenPre
      (fun _ _ => 0) := by
  realizeDictWith [appendTailItemGenPre_mk] using
    [realizes_readGMGen, realizes_writeGMGen]
  all_goals
    obtain ⟨hdict, h2⟩ := h
    have hb_pos := h2.2.2.2
    rcases appendTailItem_bounds h2 with ⟨hr_i, h1_i, hptr_i, hown_i, hr1_le, ht1_le⟩
    first
    | dictSide
    | exact fits_of_le_globalMetaLen hdict hb_pos (by omega)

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
  have ht_del_lt : gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)) < gm 1 :=
    htail.ptr_lt b hb _ (by omega)
  exact ⟨gmRIdx_lt hb_pos hb,
    gmTailPtrIdx_lt hb_pos hb (lt_of_lt_of_le (by omega) (htail.r_le b hb)),
    by wram_omega, by omega, htail.ntails_le.trans (maxTailItems_le n_max), ht_del_lt,
    gmTailOwnerIdx_lt hb_pos (lt_of_lt_of_le (by omega) htail.ntails_le),
    gmTailPtrFlatIdx_lt hb_pos (htail.owner_lt_maxTailItems (by omega)),
    gmTailOwnerIdx_lt hb_pos (lt_of_lt_of_le ht_del_lt htail.ntails_le)⟩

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
  dsimp only [gmRemoveTailReadProg, succinct_param_simps]
  rw [StateTransitionSpec.clientResult_bind, clientState_readGmSliceProg,
    clientResult_readGmSliceProg s hr_idx, StateTransitionSpec.clientResult_bind,
    clientState_readGmSliceProg, clientResult_readGmSliceProg s hptr_del,
    StateTransitionSpec.clientResult_bind, clientState_readGmSliceProg,
    clientResult_readGmSliceProg s h1_lt, StateTransitionSpec.clientResult_bind,
    clientState_readGmSliceProg, clientResult_readGmSliceProg s hown_last]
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
    simp only [succinct_param_simps] at *
    repeat rw [clientState_readGmSliceProg] at *
    try rw [clientResult_readGmSliceProg s hr_idx] at *
    try rw [clientResult_readGmSliceProg s h1_lt] at *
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

/-- Pure `GmSliceFrame` and `gmTailWrite` effect of `gmRemoveTailWriteProg`. -/
private theorem gmRemoveTailWriteProg_effect {w N off base b : ℕ} {info : GmTailRemoveInfo}
    (hw : 0 < w) (s : Memory.State)
    (hptr : gmTailPtrBase N + info.dLast < globalMetaLen N)
    (ht : info.tDel < 2 ^ globalPtrBits N)
    (hown : gmTailOwnerBase N + info.tDel < globalMetaLen N)
    (hd : info.dLast < 2 ^ globalPtrBits N)
    (hri : 4 + 3 * b + 1 < globalMetaLen N)
    (hr : info.rDel < 2 ^ globalPtrBits N)
    (h1 : 1 < globalMetaLen N)
    (hnt : info.tLast < 2 ^ globalPtrBits N) :
    let s' := (Memory.spec 0).clientState s
      (gmRemoveTailWriteProg (((mkGmParams w N off, base), b), info))
    GmSliceFrame (base + off) N w s s' ∧
    gmSliceAt (base + off) N w s'.mem =
      gmTailWrite N (gmSliceAt (base + off) N w s.mem) b
        info.dLast info.tDel info.rDel info.tLast := by
  dsimp only [gmRemoveTailWriteProg, succinct_param_simps]
  repeat rw [StateTransitionSpec.clientState_bind]
  refine ⟨(gmSliceFrame_writeGmSliceProg hw hptr s).trans
    ((gmSliceFrame_writeGmSliceProg hw hown _).trans
      ((gmSliceFrame_writeGmSliceProg hw hri _).trans
        (gmSliceFrame_writeGmSliceProg hw h1 _))), ?_⟩
  rw [gmSliceAt_writeGmSliceProg hw h1 hnt, gmSliceAt_writeGmSliceProg hw hri hr,
    gmSliceAt_writeGmSliceProg hw hown hd, gmSliceAt_writeGmSliceProg hw hptr ht]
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
  have ⟨hr_idx, hptr_del, h1_lt, _, hnt_le, ht_del_lt, _, hptr_last, hown_del⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  dsimp only [gmRemoveTailOnlyProg]
  rw [StateTransitionSpec.clientState_bind, clientState_gmRemoveTailReadProg,
    clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos]
  exact gmRemoveTailWriteProg_effect
    (info := ⟨gmSliceAt (base + off) N w s.mem (gmRIdx b) - 1,
      gmSliceAt (base + off) N w s.mem
        (gmTailPtrIdx N b (gmSliceAt (base + off) N w s.mem (gmRIdx b) - 1)),
      gmSliceAt (base + off) N w s.mem 1 - 1,
      gmSliceAt (base + off) N w s.mem
        (gmTailOwnerIdx N (gmSliceAt (base + off) N w s.mem 1 - 1))⟩)
    hw s hptr_last
    (lt_two_pow_globalPtrBits_of_le_n_max (ht_del_lt.le.trans hnt_le)) hown_del
    (lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos (by wram_omega [hptr_last])) hr_idx
    (lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos (by wram_omega [hptr_del])) h1_lt
    (lt_two_pow_globalPtrBits_of_le_n_max ((Nat.sub_le _ _).trans hnt_le))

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
    have ⟨_, _, _, _, _, _, _, hptr_last, hown_del⟩ :=
      gmRemoveTail_idxBounds hb_pos hb hr_pos htail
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
  have ⟨_, _, _, _, _, _, _, hptr_last, hown_del⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  dsimp only [gmRemoveTailOnlyProg]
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
  have ⟨hr_idx, hptr_del, h1_lt, hgm1_pos, hnt_le, ht_del_lt, _, hptr_last, hown_del⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  set info : GmTailRemoveInfo :=
    ⟨gm (gmRIdx b) - 1, gm (gmTailPtrIdx n_max b (gm (gmRIdx b) - 1)),
      gm 1 - 1, gm (gmTailOwnerIdx n_max (gm 1 - 1))⟩
  have hg_last : n_max - 1 - info.tLast < n_max := by omega
  have hg_del : n_max - 1 - info.tDel < n_max := by omega
  obtain ⟨hf1, hout1, hq1, hv1, hl1, hg1⟩ :=
    writeQuotProg_effect (V := V) hw hg_del (quotAt_lt ..) s
  generalize hs₁ : (Memory.spec 0).clientState s
    (writeQuotProg U w n_max h_space
      ((base, n_max - 1 - info.tDel),
        quotAt base U w n_max h_space s.mem (n_max - 1 - info.tLast))) = s₁ at *
  obtain ⟨hf2, hout2, hq2, hv2, hl2, hg2⟩ :=
    writeValProg_effect (U := U) hw hg_del
      (valAt_lt (mem := s₁.mem) (idx := n_max - 1 - info.tLast) ..) s₁
  generalize hs₂ : (Memory.spec 0).clientState s₁
    (writeValProg U V w n_max h_space
      ((base, n_max - 1 - info.tDel),
        valAt base U V w n_max h_space s₁.mem (n_max - 1 - info.tLast))) = s₂ at *
  obtain ⟨hfr3, hgm3⟩ := gmRemoveTailWriteProg_effect (off := offGM U V w n_max h_space)
    (info := info) hw s₂
    hptr_last (lt_two_pow_globalPtrBits_of_le_n_max (ht_del_lt.le.trans hnt_le)) hown_del
    (lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos
      (by dsimp only [info]; wram_omega [hptr_last]))
    hr_idx
    (lt_two_pow_globalPtrBits_of_le_globalMetaLen hb_pos
      (by dsimp only [info]; wram_omega [hptr_del]))
    h1_lt (lt_two_pow_globalPtrBits_of_le_n_max ((Nat.sub_le _ _).trans hnt_le))
  rw [gmSliceAt_dict_eq, gmSliceAt_dict_eq] at hgm3
  obtain ⟨hf3, hout3, hq3, hv3, hl3, hg3⟩ := hfr3.toGmFrame.effect hw hgm3
  have hread : (Memory.spec 0).clientResult s
      (gmRemoveTailReadProg ((mkGmParams w n_max (offGM U V w n_max h_space), base), b)) = info :=
    clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos
  have hst : s' = (Memory.spec 0).clientState s₂
      (gmRemoveTailWriteProg
        (((mkGmParams w n_max (offGM U V w n_max h_space), base), b), info)) := by
    simp only [s', removeLastTailItemProg, removeLastTailItemGenProg, readQuotGenProg_mk,
      writeQuotGenProg_mk, readValGenProg_mk, writeValGenProg_mk, succinct_param_simps]
    rw [StateTransitionSpec.clientState_bind, clientState_gmRemoveTailReadProg, hread,
      StateTransitionSpec.clientState_bind, clientState_readQuotProg,
      clientResult_readQuotProg s hg_last, StateTransitionSpec.clientState_bind, hs₁,
      StateTransitionSpec.clientState_bind, clientState_readValProg,
      clientResult_readValProg s₁ hg_last, StateTransitionSpec.clientState_bind, hs₂]
  rw [hst]
  exact ⟨by rw [hf3, hf2, hf1],
    fun a ha => by
      rw [hout3 a (by wram_omega [ha]), hout2 a (by wram_omega [ha]), hout1 a (by wram_omega [ha])],
    by rw [hq3, hq2, hq1], by rw [hv3, hv2, hv1], by rw [hl3, hl2, hl1],
    by rw [hg3, hg2, hg1]; rfl⟩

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
    repeat rw [clientState_gmRemoveTailReadProg] at *
    try rw [clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos] at *
    try simp only [gmSliceAt_dict_eq] at *
  all_goals first
    | exact hdict
    | exact ⟨hdict.toGmEnv, htail, hb, hr_pos, hb_pos⟩
    | exact ⟨hdict.toGmEnv, hb_pos, hb, hptr_last, hown_del⟩
    | omega

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
