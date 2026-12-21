/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctLayout
import CslibFrontier.Tactic.WramOmega

/-!
# Slab/Tail Slot-Store Invariant for Succinct Dictionaries

This module defines the `GlobalMeta` index map, the logical-to-physical slot mapping `slotOf`,
the table hysteresis potential `slotPotential`, and the bijection invariants
(`TailBijection`, `SlabBijection`, `SlotStoreInv`) governing physical slot allocation in the
fixed-capacity succinct dictionary.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.gmQIdx`, `gmRIdx`, `gmSlabTopIdx`,
  `gmSlabDirBase`, `gmSlabDirIdx`, `gmTailPtrBase`, `gmTailPtrFlatIdx`, `gmTailPtrIdx`,
  `gmTailOwnerBase`, `gmTailOwnerIdx`, `gmSlabMetaBase`, `gmSlabOwnerBIdx`, `gmSlabOwnerSIdx`,
  `gmSlabBelowIdx`, `gmSlabAboveIdx`: index map of per-bucket, per-tail, and per-slab fields inside
  `GlobalMeta`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.bCount`, `slabPtrOf`, `slotOf`: bucket item
  count, physical slab lookup, and logical-to-physical slot map `(b, j) ↦ g < n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.TailBijection`, `SlabBijection`, `SlotStoreInv`:
  bijection invariants for the tail pool, full-slab pool, and overall `GlobalMeta` slot store.
* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.slotPotential`: table-wide hysteresis potential
  `∑_{b < numBuckets n_max} bucketPotential (slabSize n_max) (gm (gmQIdx b)) (gm (gmRIdx b))`.

## Main results

* `slotStoreInv_of_zero`: an all-zero `GlobalMeta` array satisfies `SlotStoreInv` with `bCount = 0`
  and `slotPotential = 0`.
* `slotOf_lt_and_injective`: under `SlotStoreInv`, `slotOf` maps every active `(b, j)` into
  `[0, n_max)` and is injective across all active `(b, j)`.
* `bCount_le_n_max`: under `SlotStoreInv`, every bucket contains at most `n_max` items.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.ExactLog
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## `GlobalMeta` layout, `SlotStoreInv`, and physical slot injectivity -/

theorem max_n_one_lt_two_pow_w {w U n_max : ℕ} (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) :
    Fits w (max n_max 1) :=
  max_lt (lt_of_le_of_lt hnU hU) (Nat.one_lt_pow (by omega) (by decide))

theorem one_le_n_max_of_bucketBits_pos {n_max : ℕ} (hb : 0 < bucketBits n_max) : 1 ≤ n_max :=
  Nat.pos_of_ne_zero fun h => by simp [h, bucketBits] at hb

/-- `GlobalMeta` index `4 + 3 * b` holding `q_b` (number of full slabs in bucket `b`). -/
@[expose, wram_arith]
def gmQIdx (b : ℕ) : ℕ :=
  4 + 3 * b

/-- `GlobalMeta` index `4 + 3 * b + 1` holding `r_b` (number of tail items in bucket `b`). -/
@[expose, wram_arith]
def gmRIdx (b : ℕ) : ℕ :=
  4 + 3 * b + 1

/-- `GlobalMeta` index `4 + 3 * b + 2` holding `slabTop_b` (physical slab index of the top slab
`s = q_b - 1` of bucket `b`). -/
@[expose, wram_arith]
def gmSlabTopIdx (b : ℕ) : ℕ :=
  4 + 3 * b + 2

/-- Base index `4 + 3 * numBuckets n_max` of the `slabDir` table in `GlobalMeta`. -/
@[expose, wram_arith]
def gmSlabDirBase (n_max : ℕ) : ℕ :=
  4 + 3 * numBuckets n_max

/-- `GlobalMeta` index of `slabDir(b, s)` (`s < dirSlabsPerBucket n_max`). -/
@[expose, wram_arith]
def gmSlabDirIdx (n_max b s : ℕ) : ℕ :=
  gmSlabDirBase n_max + b * dirSlabsPerBucket n_max + s

/-- Base index of the `tailPtr` table in `GlobalMeta`. -/
@[expose, wram_arith]
def gmTailPtrBase (n_max : ℕ) : ℕ :=
  gmSlabDirBase n_max + numBuckets n_max * dirSlabsPerBucket n_max

/-- `GlobalMeta` index of flat tail descriptor `d < maxTailItems n_max`. -/
@[expose, wram_arith]
def gmTailPtrFlatIdx (n_max d : ℕ) : ℕ :=
  gmTailPtrBase n_max + d

/-- `GlobalMeta` index of `tailPtr(b, r)` (`r < tailCapPerBucket n_max`). -/
@[expose, wram_arith]
def gmTailPtrIdx (n_max b r : ℕ) : ℕ :=
  gmTailPtrFlatIdx n_max (b * tailCapPerBucket n_max + r)

/-- Base index of the `tailOwner` table in `GlobalMeta`. -/
@[expose, wram_arith]
def gmTailOwnerBase (n_max : ℕ) : ℕ :=
  gmTailPtrBase n_max + maxTailItems n_max

/-- `GlobalMeta` index of `tailOwner(t)` (`t < maxTailItems n_max`). -/
@[expose, wram_arith]
def gmTailOwnerIdx (n_max t : ℕ) : ℕ :=
  gmTailOwnerBase n_max + t

/-- Base index of the per-physical-slab metadata table in `GlobalMeta`. -/
@[expose, wram_arith]
def gmSlabMetaBase (n_max : ℕ) : ℕ :=
  gmTailOwnerBase n_max + maxTailItems n_max

/-- `GlobalMeta` index of `slabOwnerB(p)` (`p < maxFullSlabs n_max`). -/
@[expose, wram_arith]
def gmSlabOwnerBIdx (n_max p : ℕ) : ℕ :=
  gmSlabMetaBase n_max + 4 * p

/-- `GlobalMeta` index of `slabOwnerS(p)` (`p < maxFullSlabs n_max`). -/
@[expose, wram_arith]
def gmSlabOwnerSIdx (n_max p : ℕ) : ℕ :=
  gmSlabMetaBase n_max + 4 * p + 1

/-- `GlobalMeta` index of `slabBelow(p)` (`p < maxFullSlabs n_max`). -/
@[expose, wram_arith]
def gmSlabBelowIdx (n_max p : ℕ) : ℕ :=
  gmSlabMetaBase n_max + 4 * p + 2

/-- `GlobalMeta` index of `slabAbove(p)` (`p < maxFullSlabs n_max`). -/
@[expose, wram_arith]
def gmSlabAboveIdx (n_max p : ℕ) : ℕ :=
  gmSlabMetaBase n_max + 4 * p + 3

theorem gmSlabMetaBase_add_eq_globalMetaLen {n_max : ℕ} (hb : 0 < bucketBits n_max) :
    gmSlabMetaBase n_max + 4 * maxFullSlabs n_max = globalMetaLen n_max := by
  simp only [globalMetaLen, globalMetaVarLen, gmSlabMetaBase, gmTailOwnerBase, gmTailPtrBase,
    gmSlabDirBase, maxTailItems, ite_eq_right (Nat.ne_of_gt hb)]
  ring

theorem gmQIdx_lt {n_max b : ℕ} (hb : 0 < bucketBits n_max) (hb_lt : b < numBuckets n_max) :
    gmQIdx b < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

theorem gmRIdx_lt {n_max b : ℕ} (hb : 0 < bucketBits n_max) (hb_lt : b < numBuckets n_max) :
    gmRIdx b < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

theorem gmSlabTopIdx_lt {n_max b : ℕ} (hb : 0 < bucketBits n_max) (hb_lt : b < numBuckets n_max) :
    gmSlabTopIdx b < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

theorem gmSlabDirIdx_lt {n_max b s : ℕ} (hb : 0 < bucketBits n_max)
    (hb_lt : b < numBuckets n_max) (hs_lt : s < dirSlabsPerBucket n_max) :
    gmSlabDirIdx n_max b s < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by
    wram_omega [Nat.mul_add_lt_mul_of_lt_of_lt hb_lt hs_lt,
      Nat.mul_comm b (dirSlabsPerBucket n_max),
      Nat.mul_comm (numBuckets n_max) (dirSlabsPerBucket n_max)]

theorem gmTailPtrFlatIdx_lt {n_max d : ℕ} (hb : 0 < bucketBits n_max)
    (hd_lt : d < maxTailItems n_max) :
    gmTailPtrFlatIdx n_max d < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

/-- The flat tail descriptor `b * tailCapPerBucket n_max + r` of a bucket `b < numBuckets n_max`
and a position `r < tailCapPerBucket n_max` indexes the `maxTailItems n_max` tail tables. -/
theorem mul_tailCapPerBucket_add_lt_maxTailItems {n_max b r : ℕ} (hb : b < numBuckets n_max)
    (hr : r < tailCapPerBucket n_max) :
    b * tailCapPerBucket n_max + r < maxTailItems n_max := by
  simpa only [maxTailItems, Nat.mul_comm b] using Nat.mul_add_lt_mul_of_lt_of_lt hb hr

theorem gmTailPtrIdx_lt {n_max b r : ℕ} (hb : 0 < bucketBits n_max)
    (hb_lt : b < numBuckets n_max) (hr_lt : r < tailCapPerBucket n_max) :
    gmTailPtrIdx n_max b r < globalMetaLen n_max :=
  gmTailPtrFlatIdx_lt hb (mul_tailCapPerBucket_add_lt_maxTailItems hb_lt hr_lt)

theorem gmTailOwnerIdx_lt {n_max t : ℕ} (hb : 0 < bucketBits n_max)
    (ht_lt : t < maxTailItems n_max) :
    gmTailOwnerIdx n_max t < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

theorem gmSlabOwnerBIdx_lt {n_max p : ℕ} (hb : 0 < bucketBits n_max)
    (hp_lt : p < maxFullSlabs n_max) :
    gmSlabOwnerBIdx n_max p < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

theorem gmSlabOwnerSIdx_lt {n_max p : ℕ} (hb : 0 < bucketBits n_max)
    (hp_lt : p < maxFullSlabs n_max) :
    gmSlabOwnerSIdx n_max p < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

theorem gmSlabBelowIdx_lt {n_max p : ℕ} (hb : 0 < bucketBits n_max)
    (hp_lt : p < maxFullSlabs n_max) :
    gmSlabBelowIdx n_max p < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

theorem gmSlabAboveIdx_lt {n_max p : ℕ} (hb : 0 < bucketBits n_max)
    (hp_lt : p < maxFullSlabs n_max) :
    gmSlabAboveIdx n_max p < globalMetaLen n_max :=
  gmSlabMetaBase_add_eq_globalMetaLen hb ▸ by wram_omega

/-- Number of items currently stored in bucket `b` according to `gm : ℕ → ℕ`. -/
@[expose]
def bCount (n_max : ℕ) (gm : ℕ → ℕ) (b : ℕ) : ℕ :=
  if bucketBits n_max = 0 then
    if b = 0 then gm 0 else 0
  else
    if b < numBuckets n_max then gm (gmQIdx b) * slabSize n_max + gm (gmRIdx b) else 0

/-- Physical slab `p < gm 0` owned by `(b, s)` in `gm`. -/
@[expose]
def slabPtrOf (n_max : ℕ) (gm : ℕ → ℕ) (b s : ℕ) : ℕ :=
  ((List.range (gm 0)).find? (fun p =>
    decide (gm (gmSlabOwnerBIdx n_max p) = b ∧ gm (gmSlabOwnerSIdx n_max p) = s))).getD 0

theorem slabPtrOf_congr {n_max : ℕ} {gm₁ gm₂ : ℕ → ℕ}
    (h0 : gm₁ 0 = gm₂ 0)
    (hB : ∀ p < gm₁ 0, gm₁ (gmSlabOwnerBIdx n_max p) = gm₂ (gmSlabOwnerBIdx n_max p))
    (hS : ∀ p < gm₁ 0, gm₁ (gmSlabOwnerSIdx n_max p) = gm₂ (gmSlabOwnerSIdx n_max p))
    (b s : ℕ) :
    slabPtrOf n_max gm₁ b s = slabPtrOf n_max gm₂ b s := by
  unfold slabPtrOf
  rw [← h0, List.find?_congr rfl fun p hp => by
    rw [hB p (List.mem_range.mp hp), hS p (List.mem_range.mp hp)]]

theorem slabPtrOf_eq_of_owner {n_max : ℕ} {gm : ℕ → ℕ} {b s p : ℕ}
    (hp : p < gm 0)
    (hB : gm (gmSlabOwnerBIdx n_max p) = b)
    (hS : gm (gmSlabOwnerSIdx n_max p) = s)
    (hinj : ∀ p₁ < gm 0, ∀ p₂ < gm 0,
      gm (gmSlabOwnerBIdx n_max p₁) = gm (gmSlabOwnerBIdx n_max p₂) →
      gm (gmSlabOwnerSIdx n_max p₁) = gm (gmSlabOwnerSIdx n_max p₂) → p₁ = p₂) :
    slabPtrOf n_max gm b s = p := by
  let pred := fun q => decide (gm (gmSlabOwnerBIdx n_max q) = b ∧ gm (gmSlabOwnerSIdx n_max q) = s)
  obtain ⟨q, hfind⟩ := Option.isSome_iff_exists.mp <| (List.find?_isSome (p := pred)).mpr
    ⟨p, List.mem_range.mpr hp, decide_eq_true ⟨hB, hS⟩⟩
  obtain ⟨hqB, hqS⟩ : gm (gmSlabOwnerBIdx n_max q) = b ∧ gm (gmSlabOwnerSIdx n_max q) = s :=
    of_decide_eq_true (by simpa [pred] using List.find?_some hfind)
  rw [slabPtrOf, hfind]
  exact hinj q (List.mem_range.mp (List.mem_of_find?_eq_some hfind)) p hp
    (hqB.trans hB.symm) (hqS.trans hS.symm)

/-- Physical slot `g < n_max` of logical bucket index `j` in bucket `b`.
Within full slabs, intra-slab offsets are reversed (`slabSize n_max - 1 - j % slabSize n_max`)
so that the `K`-step slab promotion and demotion loops preserve disjointness of active slab and
tail slots at every intermediate step even when `gm 0 * slabSize n_max + gm 1 = n_max`. -/
@[expose]
def slotOf (n_max : ℕ) (gm : ℕ → ℕ) (b j : ℕ) : ℕ :=
  if bucketBits n_max = 0 then j
  else if j < gm (gmQIdx b) * slabSize n_max then
    slabPtrOf n_max gm b (j / slabSize n_max) * slabSize n_max +
      (slabSize n_max - 1 - j % slabSize n_max)
  else
    n_max - 1 - gm (gmTailPtrIdx n_max b (j - gm (gmQIdx b) * slabSize n_max))

/-- Flat 1-D bijection between active tail descriptors `d = b * tailCapPerBucket n_max + r`
(`b < numBuckets n_max`, `r < r_fn b`) and physical tail offsets `0 .. n_tails - 1`. -/
structure TailBijection (n_max : ℕ) (gm : ℕ → ℕ) (r_fn : ℕ → ℕ) (n_tails : ℕ) : Prop where
  ntails_eq : gm 1 = n_tails
  ntails_le : n_tails ≤ maxTailItems n_max
  r_le : ∀ b < numBuckets n_max, r_fn b ≤ tailCapPerBucket n_max
  ptr_lt : ∀ b < numBuckets n_max, ∀ r < r_fn b,
    gm (gmTailPtrIdx n_max b r) < n_tails
  owner_ptr : ∀ b < numBuckets n_max, ∀ r < r_fn b,
    gm (gmTailOwnerIdx n_max (gm (gmTailPtrIdx n_max b r))) =
      b * tailCapPerBucket n_max + r
  owner_valid : ∀ t < n_tails,
    let d := gm (gmTailOwnerIdx n_max t)
    d / tailCapPerBucket n_max < numBuckets n_max ∧
    d % tailCapPerBucket n_max < r_fn (d / tailCapPerBucket n_max) ∧
    gm (gmTailPtrFlatIdx n_max d) = t

/-- Pointwise algebraic bijection between active logical slabs `(b, s)` (`b < numBuckets n_max`,
`s < q_fn b`) and physical slabs `0 .. n_slabs - 1`. -/
structure SlabBijection (n_max : ℕ) (gm : ℕ → ℕ) (q_fn : ℕ → ℕ) (n_slabs : ℕ) : Prop where
  nslabs_eq : gm 0 = n_slabs
  nslabs_le : n_slabs ≤ maxFullSlabs n_max
  ptr_lt : ∀ b < numBuckets n_max, ∀ s < q_fn b,
    slabPtrOf n_max gm b s < n_slabs
  ownerB_ptr : ∀ b < numBuckets n_max, ∀ s < q_fn b,
    gm (gmSlabOwnerBIdx n_max (slabPtrOf n_max gm b s)) = b
  ownerS_ptr : ∀ b < numBuckets n_max, ∀ s < q_fn b,
    gm (gmSlabOwnerSIdx n_max (slabPtrOf n_max gm b s)) = s
  owner_valid : ∀ p < n_slabs,
    let b := gm (gmSlabOwnerBIdx n_max p)
    let s := gm (gmSlabOwnerSIdx n_max p)
    b < numBuckets n_max ∧ s < q_fn b ∧ slabPtrOf n_max gm b s = p
  dir_eq : ∀ b < numBuckets n_max, ∀ s < q_fn b,
    s < dirSlabsPerBucket n_max → gm (gmSlabDirIdx n_max b s) = slabPtrOf n_max gm b s
  top_eq : ∀ b < numBuckets n_max, ∀ s < q_fn b,
    s + 1 = q_fn b → gm (gmSlabTopIdx b) = slabPtrOf n_max gm b s
  below_eq : ∀ b < numBuckets n_max, ∀ s < q_fn b,
    0 < s → gm (gmSlabBelowIdx n_max (slabPtrOf n_max gm b s)) = slabPtrOf n_max gm b (s - 1)
  above_eq : ∀ b < numBuckets n_max, ∀ s < q_fn b,
    s + 1 < q_fn b → gm (gmSlabAboveIdx n_max (slabPtrOf n_max gm b s)) =
      slabPtrOf n_max gm b (s + 1)

/-- Full invariant of the slab/tail slot store in `GlobalMeta`. -/
structure SlotStoreInv (n_max : ℕ) (gm : ℕ → ℕ) : Prop where
  single_valid : bucketBits n_max = 0 → gm 0 ≤ n_max
  multi_tail : 0 < bucketBits n_max →
    TailBijection n_max gm (fun b => gm (gmRIdx b)) (gm 1)
  multi_slab : 0 < bucketBits n_max →
    SlabBijection n_max gm (fun b => gm (gmQIdx b)) (gm 0)
  multi_r_bounds : 0 < bucketBits n_max →
    ∀ b < numBuckets n_max,
      gm (gmRIdx b) < tailCapPerBucket n_max ∧
      (0 < gm (gmQIdx b) → 1 ≤ gm (gmRIdx b))
  multi_total_le : 0 < bucketBits n_max →
    gm 0 * slabSize n_max + gm 1 ≤ n_max

/-- Potential function `∑_{b < numBuckets n_max} bucketPotential (slabSize n_max) q_b r_b`
controlling amortized slab promotions and demotions (`0` in the single-bucket regime), where for
`K = slabSize n_max`, `q_b = gm (gmQIdx b)`, and `r_b = gm (gmRIdx b)`, each per-bucket term is
`r_b - K` if `K ≤ r_b`, `K - r_b` if `0 < q_b ∧ r_b < K`, and `0` when `q_b = 0 ∧ r_b < K`. -/
@[expose]
def slotPotential (n_max : ℕ) (gm : ℕ → ℕ) : ℕ :=
  if bucketBits n_max = 0 then 0
  else
    ∑ b ∈ Finset.range (numBuckets n_max),
      bucketPotential (slabSize n_max) (gm (gmQIdx b)) (gm (gmRIdx b))

/-- An all-zero `GlobalMeta` array satisfies `SlotStoreInv` with `bCount = 0` and
`slotPotential = 0`. -/
theorem slotStoreInv_of_zero (n_max : ℕ) {gm : ℕ → ℕ} (hzero : ∀ i, gm i = 0) :
    SlotStoreInv n_max gm ∧
      (∀ b, bCount n_max gm b = 0) ∧
      slotPotential n_max gm = 0 := by
  refine ⟨⟨fun _ => by simp [hzero],
    fun _ => by refine ⟨rfl, by simp [hzero], ?_, ?_, ?_, ?_⟩ <;> simp_all,
    fun _ => by refine ⟨rfl, by simp [hzero], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all,
    fun hb _ _ => by
      have := slabSize_pos n_max
      simp only [hzero, tailCapPerBucket, ite_eq_right (Nat.ne_of_gt hb)]
      omega,
    fun _ => by simp [hzero]⟩,
    fun _ => by simp [bCount, hzero], by simp [slotPotential, hzero, bucketPotential]⟩

/-- Key slot-store theorem: under `SlotStoreInv n_max gm`, every logical slot `(b, j)` with
`b < numBuckets n_max` and `j < bCount n_max gm b` maps to a valid physical slot
`slotOf n_max gm b j < n_max`, and `slotOf n_max gm` is injective across all active `(b, j)`. -/
theorem slotOf_lt_and_injective {n_max : ℕ} {gm : ℕ → ℕ} (hinv : SlotStoreInv n_max gm) :
    (∀ b < numBuckets n_max, ∀ j < bCount n_max gm b, slotOf n_max gm b j < n_max) ∧
    (∀ b₁ < numBuckets n_max, ∀ j₁ < bCount n_max gm b₁,
      ∀ b₂ < numBuckets n_max, ∀ j₂ < bCount n_max gm b₂,
      slotOf n_max gm b₁ j₁ = slotOf n_max gm b₂ j₂ → b₁ = b₂ ∧ j₁ = j₂) := by
  rcases Nat.eq_zero_or_pos (bucketBits n_max) with hb0 | hb_pos
  · have := hinv.single_valid hb0
    have : numBuckets n_max = 1 := by simp [numBuckets, hb0]
    simp only [slotOf, bCount, hb0, ↓reduceIte]
    exact ⟨fun b hb j hj => by grind, fun b₁ hb₁ _ _ b₂ hb₂ _ _ heq => ⟨by omega, heq⟩⟩
  · have ⟨htail, hslab, htot⟩ : _ ∧ _ ∧ _ :=
      ⟨hinv.multi_tail hb_pos, hinv.multi_slab hb_pos, hinv.multi_total_le hb_pos⟩
    set K := slabSize n_max with hK_def
    let T := tailCapPerBucket n_max
    let decode s := if s < gm 0 * K then
        (gm (gmSlabOwnerBIdx n_max (s / K)),
          gm (gmSlabOwnerSIdx n_max (s / K)) * K + (K - 1 - s % K))
      else
        let d := gm (gmTailOwnerIdx n_max (n_max - 1 - s))
        (d / T, gm (gmQIdx (d / T)) * K + d % T)
    have hdm {x y M : ℕ} (hy : y < M) : (x * M + y) / M = x ∧ (x * M + y) % M = y :=
      ⟨by rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hy), Nat.div_eq_of_lt hy,
          Nat.add_zero],
        by simp [Nat.mod_eq_of_lt hy]⟩
    have hdec : ∀ b < numBuckets n_max, ∀ j < bCount n_max gm b,
        slotOf n_max gm b j < n_max ∧ decode (slotOf n_max gm b j) = (b, j) := fun b hb j hj => by
      simp only [bCount, slotOf, Nat.ne_of_gt hb_pos, ↓reduceIte, hb, ← hK_def] at hj ⊢
      by_cases hj_slab : j < gm (gmQIdx b) * K
      · have hs_lt : j / K < gm (gmQIdx b) := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hj_slab)
        have hm_lt : K - 1 - j % K < K :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (slabSize_pos n_max) Nat.one_pos)
        have hs_bnd := Nat.mul_comm K _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt
          (hslab.nslabs_eq ▸ hslab.ptr_lt b hb _ hs_lt) hm_lt
        simp only [decode, hj_slab, hs_bnd, ↓reduceIte, (hdm hm_lt).1, (hdm hm_lt).2,
          hslab.ownerB_ptr b hb _ hs_lt, hslab.ownerS_ptr b hb _ hs_lt]
        exact ⟨by omega,
          Prod.ext rfl (by grind [Nat.mod_lt j (slabSize_pos n_max), Nat.div_add_mod' j K])⟩
      · set r := j - gm (gmQIdx b) * K
        set t := gm (gmTailPtrIdx n_max b r)
        have ht_lt : t < gm 1 := htail.ntails_eq ▸ htail.ptr_lt b hb r (by omega)
        have hr_cap : r < T := lt_of_lt_of_le (by omega) (htail.r_le b hb)
        have hown : gm (gmTailOwnerIdx n_max t) = b * T + r := htail.owner_ptr b hb r (by omega)
        simp only [decode, hj_slab, show ¬n_max - 1 - t < gm 0 * K by omega, ↓reduceIte,
          show n_max - 1 - (n_max - 1 - t) = t by omega, hown, (hdm hr_cap).1, (hdm hr_cap).2]
        exact ⟨by omega, Prod.ext rfl (by omega)⟩
    exact ⟨fun b hb j hj => (hdec b hb j hj).1, fun b₁ hb₁ j₁ hj₁ b₂ hb₂ j₂ hj₂ heq =>
      Prod.mk.inj <| (hdec b₁ hb₁ j₁ hj₁).2.symm.trans (heq ▸ (hdec b₂ hb₂ j₂ hj₂).2)⟩

theorem r_le_ntails_of_tailBijection {n_max : ℕ} {gm r_fn : ℕ → ℕ} {n_tails : ℕ}
    (htail : TailBijection n_max gm r_fn n_tails) {b : ℕ} (hb : b < numBuckets n_max) :
    r_fn b ≤ n_tails := by
  simpa using Finset.card_le_card_of_injOn (s := Finset.range (r_fn b))
    (t := Finset.range n_tails) (fun r => gm (gmTailPtrIdx n_max b r))
    (fun _ hr => Finset.mem_range.mpr (htail.ptr_lt b hb _ (Finset.mem_range.mp hr)))
    fun _ hr₁ _ hr₂ heq => Nat.add_left_cancel <|
      (htail.owner_ptr b hb _ (Finset.mem_range.mp hr₁)).symm.trans <|
        (congrArg (gm <| gmTailOwnerIdx n_max ·) heq).trans <|
          htail.owner_ptr b hb _ (Finset.mem_range.mp hr₂)

/-- The flat descriptor owning an active tail offset `t < n_tails` is a valid index into the tail
tables. -/
theorem TailBijection.owner_lt_maxTailItems {n_max : ℕ} {gm r_fn : ℕ → ℕ} {n_tails : ℕ}
    (htail : TailBijection n_max gm r_fn n_tails) {t : ℕ} (ht : t < n_tails) :
    gm (gmTailOwnerIdx n_max t) < maxTailItems n_max := by
  obtain ⟨hb, hr, _⟩ := htail.owner_valid t ht
  exact Nat.div_add_mod' (gm (gmTailOwnerIdx n_max t)) (tailCapPerBucket n_max) ▸
    mul_tailCapPerBucket_add_lt_maxTailItems hb (lt_of_lt_of_le hr (htail.r_le _ hb))

/-- `TailBijection` reads `gm` only through the tail count `gm 1`, the per-bucket tail lengths
`r_fn`, and the `tailPtr`/`tailOwner` tables, so it transfers to any `gm'` agreeing with `gm` there.
-/
theorem TailBijection.congr {n_max : ℕ} {gm gm' : ℕ → ℕ} {r_fn r_fn' : ℕ → ℕ} {n_tails : ℕ}
    (htail : TailBijection n_max gm r_fn n_tails) (h1 : gm' 1 = gm 1)
    (hr_fn : ∀ b < numBuckets n_max, r_fn' b = r_fn b)
    (hmeta : ∀ idx, gmTailPtrBase n_max ≤ idx → idx < gmSlabMetaBase n_max → gm' idx = gm idx) :
    TailBijection n_max gm' r_fn' (gm' 1) := by
  have hflat {d} (hd : d < maxTailItems n_max) :=
    hmeta (gmTailPtrFlatIdx n_max d) (by wram_omega) (by wram_omega)
  have hown {t} (ht : t < n_tails) :=
    hmeta (gmTailOwnerIdx n_max t) (by wram_omega) (by wram_omega [htail.ntails_le])
  have hptr {b r} (hb : b < numBuckets n_max) (hr : r < r_fn b) :=
    hflat (mul_tailCapPerBucket_add_lt_maxTailItems hb (lt_of_lt_of_le hr (htail.r_le b hb)))
  rw [h1.trans htail.ntails_eq]
  refine ⟨h1.trans htail.ntails_eq, htail.ntails_le, fun b hb => hr_fn b hb ▸ htail.r_le b hb,
    fun b hb r hr => hptr hb (hr_fn b hb ▸ hr) ▸ htail.ptr_lt b hb r (hr_fn b hb ▸ hr),
    fun b hb r hr => hptr hb (hr_fn b hb ▸ hr) ▸
      (hown (htail.ptr_lt b hb r (hr_fn b hb ▸ hr))).trans
        (htail.owner_ptr b hb r (hr_fn b hb ▸ hr)),
    fun t ht => ?_⟩
  obtain ⟨hb, hr, hptr'⟩ := htail.owner_valid t ht
  simpa only [hown ht, hr_fn _ hb] using
    ⟨hb, hr, (hflat (htail.owner_lt_maxTailItems ht)).trans hptr'⟩

theorem q_le_nslabs_of_slabBijection {n_max : ℕ} {gm q_fn : ℕ → ℕ} {n_slabs : ℕ}
    (hslab : SlabBijection n_max gm q_fn n_slabs) {b : ℕ} (hb : b < numBuckets n_max) :
    q_fn b ≤ n_slabs := by
  simpa using Finset.card_le_card_of_injOn (s := Finset.range (q_fn b))
    (t := Finset.range n_slabs) (slabPtrOf n_max gm b)
    (fun _ hs => Finset.mem_range.mpr (hslab.ptr_lt b hb _ (Finset.mem_range.mp hs)))
    fun _ hs₁ _ hs₂ heq => (hslab.ownerS_ptr b hb _ (Finset.mem_range.mp hs₁)).symm.trans
      (heq ▸ hslab.ownerS_ptr b hb _ (Finset.mem_range.mp hs₂))

/-- `slabPtrOf` reads `gm` only through the slab count `gm 0` and the per-slab metadata above
`gmSlabMetaBase n_max`. -/
theorem slabPtrOf_congr_of_slabMeta {n_max : ℕ} {gm gm' : ℕ → ℕ} (h0 : gm' 0 = gm 0)
    (hmeta : ∀ idx, gmSlabMetaBase n_max ≤ idx → gm' idx = gm idx) (b s : ℕ) :
    slabPtrOf n_max gm' b s = slabPtrOf n_max gm b s :=
  slabPtrOf_congr h0 (fun _ _ => hmeta _ (by wram_omega))
    (fun _ _ => hmeta _ (by wram_omega)) b s

/-- `SlabBijection` reads `gm` only through the slab count `gm 0`, the per-bucket slab counts
`q_fn`, the `slabTop`/`slabDir` entries, and the per-slab metadata above `gmSlabMetaBase n_max`, so
it transfers to any `gm'` agreeing with `gm` there. -/
theorem SlabBijection.congr {n_max : ℕ} {gm gm' : ℕ → ℕ} {q_fn q_fn' : ℕ → ℕ} {n_slabs : ℕ}
    (hslab : SlabBijection n_max gm q_fn n_slabs) (h0 : gm' 0 = gm 0)
    (hq_fn : ∀ b < numBuckets n_max, q_fn' b = q_fn b)
    (htop : ∀ b < numBuckets n_max, gm' (gmSlabTopIdx b) = gm (gmSlabTopIdx b))
    (hdir : ∀ b < numBuckets n_max, ∀ s < dirSlabsPerBucket n_max,
      gm' (gmSlabDirIdx n_max b s) = gm (gmSlabDirIdx n_max b s))
    (hmeta : ∀ idx, gmSlabMetaBase n_max ≤ idx → gm' idx = gm idx) :
    SlabBijection n_max gm' q_fn' (gm' 0) := by
  have hptr := slabPtrOf_congr_of_slabMeta h0 hmeta
  rw [h0.trans hslab.nslabs_eq]
  refine ⟨h0.trans hslab.nslabs_eq, hslab.nslabs_le,
    fun b hb s hs => hptr b s ▸ hslab.ptr_lt b hb s (hq_fn b hb ▸ hs),
    ?_, ?_, fun p hp => ?_, ?_, ?_, ?_, ?_⟩
  all_goals try grind [gmSlabOwnerBIdx, gmSlabOwnerSIdx, gmSlabBelowIdx, gmSlabAboveIdx,
    hslab.ownerB_ptr, hslab.ownerS_ptr, hslab.dir_eq, hslab.top_eq, hslab.below_eq, hslab.above_eq]
  obtain ⟨hb_p, hs_p, hptr_p⟩ := hslab.owner_valid p hp
  simpa only [hmeta _ (by wram_omega : gmSlabMetaBase n_max ≤ gmSlabOwnerBIdx n_max p),
    hmeta _ (by wram_omega : gmSlabMetaBase n_max ≤ gmSlabOwnerSIdx n_max p), hq_fn _ hb_p] using
    ⟨hb_p, hs_p, (hptr _ _).trans hptr_p⟩

theorem bCount_le_n_max {n_max : ℕ} {gm : ℕ → ℕ} (hinv : SlotStoreInv n_max gm) (b : ℕ) :
    bCount n_max gm b ≤ n_max := by
  unfold bCount
  split_ifs with hb0 _ hb_lt <;> try exact Nat.zero_le _
  · exact hinv.single_valid hb0
  · have hb_pos := Nat.pos_of_ne_zero hb0
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_right _
      (q_le_nslabs_of_slabBijection (hinv.multi_slab hb_pos) hb_lt))
      (r_le_ntails_of_tailBijection (hinv.multi_tail hb_pos) hb_lt))
      (hinv.multi_total_le hb_pos)

/-- The physical slab holding an active logical slab is below the slab-pool capacity. -/
theorem SlabBijection.ptr_lt_maxFullSlabs {n_max : ℕ} {gm q_fn : ℕ → ℕ} {n_slabs : ℕ}
    (hslab : SlabBijection n_max gm q_fn n_slabs) {b s : ℕ} (hb : b < numBuckets n_max)
    (hs : s < q_fn b) : slabPtrOf n_max gm b s < maxFullSlabs n_max :=
  lt_of_lt_of_le (hslab.ptr_lt b hb s hs) hslab.nslabs_le

/-- The top slab of a bucket with at least one full slab is an active physical slab. -/
theorem SlabBijection.top_lt {n_max : ℕ} {gm q_fn : ℕ → ℕ} {n_slabs : ℕ}
    (hslab : SlabBijection n_max gm q_fn n_slabs) {b : ℕ} (hb : b < numBuckets n_max)
    (hq : 0 < q_fn b) : gm (gmSlabTopIdx b) < n_slabs :=
  hslab.top_eq b hb (q_fn b - 1) (by omega) (by omega) ▸ hslab.ptr_lt b hb _ (by omega)

/-- An item index `j` past the full slabs of bucket `b` but below `bCount` lies in the bucket's
tail: its tail offset is below the tail length and hence below the per-bucket tail capacity. -/
theorem SlotStoreInv.tailOffset_lt {n_max : ℕ} {gm : ℕ → ℕ} (hinv : SlotStoreInv n_max gm)
    (hb_pos : 0 < bucketBits n_max) {b j : ℕ} (hb : b < numBuckets n_max)
    (hj_bc : j < bCount n_max gm b) (hj_tail : ¬j < gm (gmQIdx b) * slabSize n_max) :
    j - gm (gmQIdx b) * slabSize n_max < gm (gmRIdx b) ∧
      j - gm (gmQIdx b) * slabSize n_max < tailCapPerBucket n_max := by
  simp only [bCount, Nat.ne_of_gt hb_pos, ↓reduceIte, hb] at hj_bc
  exact ⟨by omega, lt_trans (by omega) (hinv.multi_r_bounds hb_pos b hb).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
