/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctTailOps
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega

/-!
# Pure Slab Bijection Preservation (`gmPushSlab`, `gmPopSlab`)

This module defines the pure `GlobalMeta` slab-stack updates (`gmPushSlab`, `gmUnlinkTopSlab`,
`gmCompactSlab`, `gmPopSlab`) and proves that they preserve `SlabBijection` and `TailBijection`
when promoting or demoting a full slab of `K = slabSize n_max` items.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmPushSlab`: pure `GlobalMeta` update
  allocating a new full slab as the top slab of bucket `b`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmUnlinkTopSlab`: Stage A of slab pop,
  unlinking the top slab of bucket `b`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmCompactSlab`: Stage B of slab pop,
  compacting the physical slab pool into the vacated slab `p_del`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmPopSlab`: composite `GlobalMeta` update
  popping the top slab of bucket `b` and compacting the slab pool.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmPushSlab_fields`: field-by-field description
  of `gmPushSlab`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.tailBijection_gmPushSlab`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.slabBijection_gmPushSlab`: `gmPushSlab`
  preserves `TailBijection` and `SlabBijection`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmUnlinkTopSlab_fields`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmCompactSlab_fields_lt`: field-by-field
  descriptions of the two stages of `gmPopSlab`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.tailBijection_gmPopSlab`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.slabBijection_gmPopSlab`: `gmPopSlab`
  preserves `TailBijection` and `SlabBijection`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket

theorem nslabs_lt_maxFullSlabs_of_mul_le {n_max n_slabs : ℕ}
    (hb_pos : 0 < bucketBits n_max)
    (hle : (n_slabs + 1) * slabSize n_max ≤ n_max) :
    n_slabs < maxFullSlabs n_max := by
  rw [maxFullSlabs, ite_eq_right (by omega)]
  stride_omega [slabSize_pos n_max]

theorem slabPtrOf_inj {n_max : ℕ} {gm q_fn : ℕ → ℕ} {n_slabs : ℕ}
    (hslab : SlabBijection n_max gm q_fn n_slabs)
    {b₁ : ℕ} (hb₁ : b₁ < numBuckets n_max) {s₁ : ℕ} (hs₁ : s₁ < q_fn b₁)
    {b₂ : ℕ} (hb₂ : b₂ < numBuckets n_max) {s₂ : ℕ} (hs₂ : s₂ < q_fn b₂)
    (heq : slabPtrOf n_max gm b₁ s₁ = slabPtrOf n_max gm b₂ s₂) :
    b₁ = b₂ ∧ s₁ = s₂ :=
  ⟨by rw [← hslab.ownerB_ptr b₁ hb₁ s₁ hs₁, heq, hslab.ownerB_ptr b₂ hb₂ s₂ hs₂],
   by rw [← hslab.ownerS_ptr b₁ hb₁ s₁ hs₁, heq, hslab.ownerS_ptr b₂ hb₂ s₂ hs₂]⟩

private theorem slabPtrOf_eq_iff {n_max : ℕ} {gm q_fn : ℕ → ℕ} {n_slabs b₀ s₀ p : ℕ}
    (hslab : SlabBijection n_max gm q_fn n_slabs)
    (hb₀ : b₀ < numBuckets n_max) (hs₀ : s₀ < q_fn b₀) (hp : p = slabPtrOf n_max gm b₀ s₀)
    {b' : ℕ} (hb' : b' < numBuckets n_max) {s : ℕ} (hs : s < q_fn b') :
    slabPtrOf n_max gm b' s = p ↔ b' = b₀ ∧ s = s₀ :=
  ⟨fun h => slabPtrOf_inj hslab hb' hs hb₀ hs₀ (h.trans hp), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hp.symm⟩

private theorem slabBijection_of_ptr {n_max : ℕ} {gm : ℕ → ℕ} (f : ℕ → ℕ → ℕ)
    (hle : gm 0 ≤ maxFullSlabs n_max)
    (hf_lt : ∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b), f b s < gm 0)
    (hf_ownB : ∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b),
      gm (gmSlabOwnerBIdx n_max (f b s)) = b)
    (hf_ownS : ∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b),
      gm (gmSlabOwnerSIdx n_max (f b s)) = s)
    (hown_valid : ∀ p < gm 0,
      gm (gmSlabOwnerBIdx n_max p) < numBuckets n_max ∧
      gm (gmSlabOwnerSIdx n_max p) < gm (gmQIdx (gm (gmSlabOwnerBIdx n_max p))) ∧
      f (gm (gmSlabOwnerBIdx n_max p)) (gm (gmSlabOwnerSIdx n_max p)) = p)
    (hdir : ∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b),
      s < dirSlabsPerBucket n_max → gm (gmSlabDirIdx n_max b s) = f b s)
    (htop : ∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b),
      s + 1 = gm (gmQIdx b) → gm (gmSlabTopIdx b) = f b s)
    (hbel : ∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b),
      0 < s → gm (gmSlabBelowIdx n_max (f b s)) = f b (s - 1))
    (habv : ∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b),
      s + 1 < gm (gmQIdx b) → gm (gmSlabAboveIdx n_max (f b s)) = f b (s + 1)) :
    (∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b), slabPtrOf n_max gm b s = f b s) ∧
    SlabBijection n_max gm (fun b => gm (gmQIdx b)) (gm 0) := by
  have hptr : ∀ b < numBuckets n_max, ∀ s < gm (gmQIdx b), slabPtrOf n_max gm b s = f b s :=
    fun b hb s hs => slabPtrOf_eq_of_owner (hf_lt b hb s hs) (hf_ownB b hb s hs)
      (hf_ownS b hb s hs) fun p₁ hp₁ p₂ hp₂ hB hS => by
        rw [← (hown_valid p₁ hp₁).2.2, ← (hown_valid p₂ hp₂).2.2, hB, hS]
  refine ⟨hptr, ⟨rfl, hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> grind

/-! ## Section 1: Pure `gmPushSlab` and `SlabBijection` preservation -/

/-- Pure `GlobalMeta` update allocating a new full slab `p_new = gm 0` as the new top slab
`s_new = gm (gmQIdx b)` of bucket `b`. -/
@[expose]
def gmPushSlab (n_max : ℕ) (gm : ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  let q_b := gm (gmQIdx b)
  let p_new := gm 0
  let top_old := gm (gmSlabTopIdx b)
  let gm₁ := Function.update
    (Function.update
      (Function.update gm (gmSlabOwnerBIdx n_max p_new) b)
      (gmSlabOwnerSIdx n_max p_new) q_b)
    (gmSlabBelowIdx n_max p_new) top_old
  let gm₂ := if 0 < q_b then Function.update gm₁ (gmSlabAboveIdx n_max top_old) p_new else gm₁
  let gm₃ := if q_b < dirSlabsPerBucket n_max then
    Function.update gm₂ (gmSlabDirIdx n_max b q_b) p_new else gm₂
  Function.update
    (Function.update
      (Function.update gm₃ (gmSlabTopIdx b) p_new)
      (gmQIdx b) (q_b + 1))
    0 (p_new + 1)

/-- Field-by-field description of `gmPushSlab` across all `GlobalMeta` sub-arrays. -/
theorem gmPushSlab_fields {n_max : ℕ} (gm : ℕ → ℕ) {b : ℕ} (hb : b < numBuckets n_max) :
    gmPushSlab n_max gm b 0 = gm 0 + 1 ∧
    gmPushSlab n_max gm b 1 = gm 1 ∧
    (∀ b' < numBuckets n_max, gmPushSlab n_max gm b (gmRIdx b') = gm (gmRIdx b')) ∧
    (∀ idx, gmTailPtrBase n_max ≤ idx → idx < gmSlabMetaBase n_max →
      gmPushSlab n_max gm b idx = gm idx) ∧
    (∀ b' < numBuckets n_max,
      gmPushSlab n_max gm b (gmQIdx b') =
        if b' = b then gm (gmQIdx b) + 1 else gm (gmQIdx b')) ∧
    (∀ b' < numBuckets n_max,
      gmPushSlab n_max gm b (gmSlabTopIdx b') =
        if b' = b then gm 0 else gm (gmSlabTopIdx b')) ∧
    (∀ b' < numBuckets n_max, ∀ s < dirSlabsPerBucket n_max,
      gmPushSlab n_max gm b (gmSlabDirIdx n_max b' s) =
        if b' = b ∧ s = gm (gmQIdx b) then gm 0 else gm (gmSlabDirIdx n_max b' s)) ∧
    (∀ p, gmPushSlab n_max gm b (gmSlabOwnerBIdx n_max p) =
      if p = gm 0 then b else gm (gmSlabOwnerBIdx n_max p)) ∧
    (∀ p, gmPushSlab n_max gm b (gmSlabOwnerSIdx n_max p) =
      if p = gm 0 then gm (gmQIdx b) else gm (gmSlabOwnerSIdx n_max p)) ∧
    (∀ p, gmPushSlab n_max gm b (gmSlabBelowIdx n_max p) =
      if p = gm 0 then gm (gmSlabTopIdx b) else gm (gmSlabBelowIdx n_max p)) ∧
    (∀ p, gmPushSlab n_max gm b (gmSlabAboveIdx n_max p) =
      if 0 < gm (gmQIdx b) ∧ p = gm (gmSlabTopIdx b) then gm 0
      else gm (gmSlabAboveIdx n_max p)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    (try split_ifs) <;> update_simp [gmPushSlab]

/-- `gmPushSlab` preserves `TailBijection`. -/
theorem tailBijection_gmPushSlab {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    TailBijection n_max (gmPushSlab n_max gm b)
      (fun b' => gmPushSlab n_max gm b (gmRIdx b')) (gmPushSlab n_max gm b 1) := by
  obtain ⟨-, h1, hr, hmeta, -⟩ := gmPushSlab_fields gm hb
  exact htail.congr h1 hr hmeta

/-- `gmPushSlab` assigns physical slab `gm 0` to `(b, gm (gmQIdx b))` and preserves
`SlabBijection`. -/
theorem slabBijection_gmPushSlab {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (hp_lt : gm 0 < maxFullSlabs n_max)
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0)) :
    let gm' := gmPushSlab n_max gm b
    (∀ b' < numBuckets n_max, ∀ s < gm' (gmQIdx b'),
      slabPtrOf n_max gm' b' s =
        if b' = b ∧ s = gm (gmQIdx b) then gm 0 else slabPtrOf n_max gm b' s) ∧
    SlabBijection n_max gm' (fun b' => gm' (gmQIdx b')) (gm' 0) := by
  rcases gmPushSlab_fields gm hb with
    ⟨h0, -, -, -, hQ, hTop, hDir, hOwnB, hOwnS, hBel, hAbv⟩
  have htop_b : 0 < gm (gmQIdx b) →
      gm (gmSlabTopIdx b) = slabPtrOf n_max gm b (gm (gmQIdx b) - 1) :=
    fun hq => hslab.top_eq b hb (gm (gmQIdx b) - 1) (by omega) (by omega)
  have htop_iff (hq : 0 < gm (gmQIdx b)) :=
    @slabPtrOf_eq_iff _ _ _ _ _ _ _ hslab hb (by omega) (htop_b hq)
  generalize gmPushSlab n_max gm b = gm' at h0 hQ hTop hDir hOwnB hOwnS hBel hAbv ⊢
  refine slabBijection_of_ptr (gm := gm')
    (fun b' s => if b' = b ∧ s = gm (gmQIdx b) then gm 0 else slabPtrOf n_max gm b' s)
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    try intro b' hb' s hs
    try have := hslab.ptr_lt b' hb' s
    grind [hslab.ownerB_ptr, hslab.ownerS_ptr, hslab.owner_valid,
      hslab.dir_eq, hslab.top_eq, hslab.below_eq, hslab.above_eq]

/-! ## Section 2: Pure `gmUnlinkTopSlab`, `gmCompactSlab`, `gmPopSlab` and `SlabBijection` -/

/-- Stage A of slab pop: unlink the top slab `p_del = gm (gmSlabTopIdx b)` of bucket `b` by setting
`gmSlabTopIdx b ↦ gm (gmSlabBelowIdx n_max p_del)` and decrementing `gmQIdx b`. -/
@[expose]
def gmUnlinkTopSlab (n_max : ℕ) (gm : ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  let q_b := gm (gmQIdx b)
  let p_del := gm (gmSlabTopIdx b)
  let p_below := gm (gmSlabBelowIdx n_max p_del)
  Function.update
    (Function.update gm (gmSlabTopIdx b) p_below)
    (gmQIdx b) (q_b - 1)

/-- Stage B of slab pop: compact the physical slab pool by relocating `p_last = gmA 0 - 1` into the
vacated physical slab `p_del` (when `p_del < p_last`) and decrementing `gmA 0`. -/
@[expose]
def gmCompactSlab (n_max : ℕ) (gmA : ℕ → ℕ) (p_del : ℕ) : ℕ → ℕ :=
  let p_last := gmA 0 - 1
  if p_del < p_last then
    let b_last := gmA (gmSlabOwnerBIdx n_max p_last)
    let s_last := gmA (gmSlabOwnerSIdx n_max p_last)
    let bel_last := gmA (gmSlabBelowIdx n_max p_last)
    let abv_last := gmA (gmSlabAboveIdx n_max p_last)
    let q_last := gmA (gmQIdx b_last)
    let gm₁ := if s_last < dirSlabsPerBucket n_max then
      Function.update gmA (gmSlabDirIdx n_max b_last s_last) p_del else gmA
    let gm₂ := if s_last + 1 = q_last then
      Function.update gm₁ (gmSlabTopIdx b_last) p_del else gm₁
    let gm₃ := if 0 < s_last then
      Function.update gm₂ (gmSlabAboveIdx n_max bel_last) p_del else gm₂
    let gm₄ := if s_last + 1 < q_last then
      Function.update gm₃ (gmSlabBelowIdx n_max abv_last) p_del else gm₃
    let gm₅ := Function.update
      (Function.update
        (Function.update
          (Function.update gm₄ (gmSlabOwnerBIdx n_max p_del) b_last)
          (gmSlabOwnerSIdx n_max p_del) s_last)
        (gmSlabBelowIdx n_max p_del) bel_last)
      (gmSlabAboveIdx n_max p_del) abv_last
    Function.update gm₅ 0 p_last
  else
    Function.update gmA 0 p_last

/-- Pure `GlobalMeta` update popping the top slab of bucket `b` and compacting the physical slab
pool. -/
@[expose]
def gmPopSlab (n_max : ℕ) (gm : ℕ → ℕ) (b : ℕ) : ℕ → ℕ :=
  gmCompactSlab n_max (gmUnlinkTopSlab n_max gm b) (gm (gmSlabTopIdx b))

/-- Field-by-field description of `gmUnlinkTopSlab` (Stage A of slab pop). -/
theorem gmUnlinkTopSlab_fields {n_max : ℕ} (gm : ℕ → ℕ) {b : ℕ} (hb : b < numBuckets n_max) :
    gmUnlinkTopSlab n_max gm b 0 = gm 0 ∧
    gmUnlinkTopSlab n_max gm b 1 = gm 1 ∧
    (∀ b' < numBuckets n_max, gmUnlinkTopSlab n_max gm b (gmRIdx b') = gm (gmRIdx b')) ∧
    (∀ b' < numBuckets n_max,
      gmUnlinkTopSlab n_max gm b (gmQIdx b') =
        if b' = b then gm (gmQIdx b) - 1 else gm (gmQIdx b')) ∧
    (∀ b' < numBuckets n_max,
      gmUnlinkTopSlab n_max gm b (gmSlabTopIdx b') =
        if b' = b then gm (gmSlabBelowIdx n_max (gm (gmSlabTopIdx b)))
        else gm (gmSlabTopIdx b')) ∧
    (∀ idx, gmSlabDirBase n_max ≤ idx → gmUnlinkTopSlab n_max gm b idx = gm idx) ∧
    (∀ b' s, slabPtrOf n_max (gmUnlinkTopSlab n_max gm b) b' s = slabPtrOf n_max gm b' s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, slabPtrOf_congr ?_ ?_ ?_⟩ <;> intros <;>
    (try split_ifs) <;> update_simp [gmUnlinkTopSlab]

/-- Field-by-field description of `gmCompactSlab` when `p_del < gmA 0 - 1` (Stage B of slab pop). -/
theorem gmCompactSlab_fields_lt {n_max : ℕ} (gmA : ℕ → ℕ) {p_del : ℕ}
    (hlt : p_del < gmA 0 - 1)
    (hb_last : gmA (gmSlabOwnerBIdx n_max (gmA 0 - 1)) < numBuckets n_max) :
    let p_last := gmA 0 - 1
    let b_last := gmA (gmSlabOwnerBIdx n_max p_last)
    let s_last := gmA (gmSlabOwnerSIdx n_max p_last)
    let bel_last := gmA (gmSlabBelowIdx n_max p_last)
    let abv_last := gmA (gmSlabAboveIdx n_max p_last)
    let q_last := gmA (gmQIdx b_last)
    gmCompactSlab n_max gmA p_del 0 = p_last ∧
    gmCompactSlab n_max gmA p_del 1 = gmA 1 ∧
    (∀ b' < numBuckets n_max, gmCompactSlab n_max gmA p_del (gmRIdx b') = gmA (gmRIdx b')) ∧
    (∀ b' < numBuckets n_max, gmCompactSlab n_max gmA p_del (gmQIdx b') = gmA (gmQIdx b')) ∧
    (∀ idx, gmTailPtrBase n_max ≤ idx → idx < gmSlabMetaBase n_max →
      gmCompactSlab n_max gmA p_del idx = gmA idx) ∧
    (∀ b' < numBuckets n_max,
      gmCompactSlab n_max gmA p_del (gmSlabTopIdx b') =
        if b' = b_last ∧ s_last + 1 = q_last then p_del else gmA (gmSlabTopIdx b')) ∧
    (∀ b' < numBuckets n_max, ∀ s < dirSlabsPerBucket n_max,
      gmCompactSlab n_max gmA p_del (gmSlabDirIdx n_max b' s) =
        if b' = b_last ∧ s = s_last then p_del else gmA (gmSlabDirIdx n_max b' s)) ∧
    (∀ p, gmCompactSlab n_max gmA p_del (gmSlabOwnerBIdx n_max p) =
      if p = p_del then b_last else gmA (gmSlabOwnerBIdx n_max p)) ∧
    (∀ p, gmCompactSlab n_max gmA p_del (gmSlabOwnerSIdx n_max p) =
      if p = p_del then s_last else gmA (gmSlabOwnerSIdx n_max p)) ∧
    (∀ p, gmCompactSlab n_max gmA p_del (gmSlabBelowIdx n_max p) =
      if p = p_del then bel_last
      else if s_last + 1 < q_last ∧ p = abv_last then p_del
      else gmA (gmSlabBelowIdx n_max p)) ∧
    (∀ p, gmCompactSlab n_max gmA p_del (gmSlabAboveIdx n_max p) =
      if p = p_del then abv_last
      else if 0 < s_last ∧ p = bel_last then p_del
      else gmA (gmSlabAboveIdx n_max p)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    (try split_ifs) <;> update_simp [gmCompactSlab]

/-- `gmPopSlab` decrements `gm 0` and `gm (gmQIdx b)` while preserving all tail fields. -/
theorem gmPopSlab_preserves_tail {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0)) :
    gmPopSlab n_max gm b 0 = gm 0 - 1 ∧
    gmPopSlab n_max gm b 1 = gm 1 ∧
    (∀ b' < numBuckets n_max, gmPopSlab n_max gm b (gmRIdx b') = gm (gmRIdx b')) ∧
    (∀ b' < numBuckets n_max,
      gmPopSlab n_max gm b (gmQIdx b') =
        if b' = b then gm (gmQIdx b) - 1 else gm (gmQIdx b')) ∧
    (∀ idx, gmTailPtrBase n_max ≤ idx → idx < gmSlabMetaBase n_max →
      gmPopSlab n_max gm b idx = gm idx) := by
  rcases gmUnlinkTopSlab_fields gm hb with ⟨hu0, hu1, huR, huQ, -, huGe, -⟩
  unfold gmPopSlab
  by_cases hlt : gm (gmSlabTopIdx b) < gmUnlinkTopSlab n_max gm b 0 - 1
  · rcases gmCompactSlab_fields_lt (n_max := n_max) (gmUnlinkTopSlab n_max gm b) hlt
      (by simpa (disch := wram_omega) only [hu0, huGe] using
        (hslab.owner_valid (gm 0 - 1) (by omega)).1) with ⟨hc0, hc1, hcR, hcQ, hcMid, -⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp (disch := first | assumption | wram_omega) only
        [hc0, hc1, hcR, hcQ, hcMid, hu0, hu1, huR, huQ, huGe]
  · rw [gmCompactSlab, ite_eq_right hlt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp (disch := first | assumption | omega | wram_omega) only
        [Function.update_self, Function.update_of_ne, hu0, hu1, huR, huQ, huGe]

/-- `gmPopSlab` preserves `TailBijection`. -/
theorem tailBijection_gmPopSlab {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0))
    (htail : TailBijection n_max gm (fun b' => gm (gmRIdx b')) (gm 1)) :
    TailBijection n_max (gmPopSlab n_max gm b)
      (fun b' => gmPopSlab n_max gm b (gmRIdx b')) (gmPopSlab n_max gm b 1) := by
  obtain ⟨-, h1, hr, -, hmeta⟩ := gmPopSlab_preserves_tail hb hslab
  exact htail.congr h1 hr hmeta

/-- `gmPopSlab` relocates the last physical slab `gm 0 - 1` into `gm (gmSlabTopIdx b)` and
preserves `SlabBijection`. -/
theorem slabBijection_gmPopSlab {n_max : ℕ} {gm : ℕ → ℕ} {b : ℕ}
    (hb : b < numBuckets n_max)
    (hq_pos : 1 ≤ gm (gmQIdx b))
    (hslab : SlabBijection n_max gm (fun b' => gm (gmQIdx b')) (gm 0)) :
    (∀ b' < numBuckets n_max, ∀ s < gmPopSlab n_max gm b (gmQIdx b'),
      slabPtrOf n_max (gmPopSlab n_max gm b) b' s =
        if slabPtrOf n_max gm b' s = gm 0 - 1 then gm (gmSlabTopIdx b)
        else slabPtrOf n_max gm b' s) ∧
    SlabBijection n_max (gmPopSlab n_max gm b)
      (fun b' => gmPopSlab n_max gm b (gmQIdx b')) (gmPopSlab n_max gm b 0) := by
  unfold gmPopSlab
  set p_del := gm (gmSlabTopIdx b)
  set p_last := gm 0 - 1
  rcases gmUnlinkTopSlab_fields gm hb with ⟨hu0, -, -, huQ, huTop, huGe, -⟩
  have htop_b := hslab.top_eq b hb (gm (gmQIdx b) - 1) (by omega) (by omega)
  have hdel_iff := @slabPtrOf_eq_iff _ _ _ _ _ _ _ hslab hb (by omega) htop_b
  have hbel_del (h : 1 < gm (gmQIdx b)) :=
    htop_b ▸ hslab.below_eq b hb (gm (gmQIdx b) - 1) (by omega) (by omega)
  by_cases hlt : p_del < p_last
  · obtain ⟨hb_last, hs_last, hptr_last⟩ := hslab.owner_valid p_last (by omega)
    set b_last := gm (gmSlabOwnerBIdx n_max p_last)
    set s_last := gm (gmSlabOwnerSIdx n_max p_last)
    have hlast_iff := @slabPtrOf_eq_iff _ _ _ _ _ _ _ hslab hb_last hs_last hptr_last.symm
    have hc := gmCompactSlab_fields_lt (n_max := n_max) (gmUnlinkTopSlab n_max gm b) (by rwa [hu0])
      (by simpa (disch := wram_omega) only [hu0, huGe] using hb_last)
    simp (disch := wram_omega) only [hu0, huGe] at hc
    rcases hc with ⟨hc0, -, -, hcQ, -, hcTop, hcDir, hcOwnB, hcOwnS, hcBel, hcAbv⟩
    clear huGe
    generalize gmCompactSlab n_max (gmUnlinkTopSlab n_max gm b) p_del = gm'
      at hc0 hcQ hcTop hcDir hcOwnB hcOwnS hcBel hcAbv ⊢
    generalize gmUnlinkTopSlab n_max gm b = gmA at hcQ huQ huTop hcTop hcBel hcAbv
    refine slabBijection_of_ptr (n_max := n_max) (gm := gm')
      (fun b' s => if slabPtrOf n_max gm b' s = p_last then p_del else slabPtrOf n_max gm b' s)
      (hc0.trans_le ((Nat.sub_le _ 1).trans hslab.nslabs_le)) ?_ ?_ ?_ ?_ ?_ ?_
      (fun b' hb' s hs hpos => by
        have habv_iff (h : s_last + 1 < gm (gmQIdx b_last)) := @slabPtrOf_eq_iff _ _ _ _ _ _ _
          hslab hb_last h (hptr_last ▸ hslab.above_eq b_last hb_last s_last hs_last h)
        have := hslab.below_eq b' hb' s
        clear hc0 huTop hbel_del hcTop hcDir hcOwnB hcOwnS hcAbv
        grind)
      (fun b' hb' s hs habv => by
        have hbel_iff (h : 0 < s_last) := @slabPtrOf_eq_iff _ _ _ _ _ _ _
          hslab hb_last (by omega) (hptr_last ▸ hslab.below_eq b_last hb_last s_last hs_last h)
        have := hslab.above_eq b' hb' s
        clear hc0 huTop hbel_del hcTop hcDir hcOwnB hcOwnS hcBel
        grind)
    all_goals
      clear hcBel hcAbv
      try intro b' hb' s hs
      try have := hslab.ptr_lt b' hb' s
      try intro p hp
      try have := hslab.owner_valid p (by omega)
      grind [hslab.ownerB_ptr, hslab.ownerS_ptr, hslab.dir_eq, hslab.top_eq]
  · have hp_eq : p_del = p_last :=
      Nat.le_antisymm (Nat.le_sub_one_of_lt (hslab.top_lt hb (by omega))) (not_lt.mp hlt)
    rw [gmCompactSlab, ite_eq_right (by rwa [hu0]), hu0]
    generalize gmUnlinkTopSlab n_max gm b = gmA at huQ huTop huGe ⊢
    refine slabBijection_of_ptr (n_max := n_max) (gm := Function.update gmA 0 p_last)
      (fun b' s => if slabPtrOf n_max gm b' s = p_last then p_del else slabPtrOf n_max gm b' s)
      ((Function.update_self 0 p_last gmA).trans_le ((Nat.sub_le _ 1).trans hslab.nslabs_le))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      try intro b' hb' s hs
      try have := hslab.ptr_lt b' hb' s
      simp (disch := wram_omega) only [Function.update_self, Function.update_of_ne, huGe] at *
      grind [hslab.ownerB_ptr, hslab.ownerS_ptr, hslab.owner_valid,
        hslab.dir_eq, hslab.top_eq, hslab.below_eq, hslab.above_eq]

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
