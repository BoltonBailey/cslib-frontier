/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Tail
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Root Value Pool: `2 * K` Slab Promotion (`promoteRootSlabGenProg`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2, 5.3,
and 5.6, `arXiv:2310.20536v1`, building on `RootPool.Base` and `RootPool.Tail`). Introduces
directory-pointer width bounds (`RootPoolPtrBounds`) and compiles `2 * K` slab promotion
(`promoteRootSlabGenProg`, `cost ≤ 46 * e.slabSize + 22`) using `forRangeProg` over
`Memory.FramedTriple` and `Realizes .exact`: moving the `K` lower tail entries `(u₁, 0 .. K - 1)`
into slab `sUsed`, shifting `(u₁, K .. 2 * K - 1)` down to `(u₁, 0 .. K - 1)`, and updating the
5 slab-directory header fields.

Amortized `O(1)` push-back (`rootSlabPot`, `rootPoolPot`, `poolPushBackGenProg`) and `O(N_1)`
directory initialization (`poolInitDirGenProg`) are deferred to `RootPool.Push`.

## Main definitions

* `RootPoolPtrBounds`: directory-entry width bounds ensuring `maxRootSlabs e`,
  `maxPoolSlabs e`, and `tailDirCap e` fit in `ptrBits`.
* `promoteRootSlabGenProg`, `PromoteRootSlabPre`: parameter-free (`¬ReadsWidth`) slab-promotion
  program and admissibility domain.

## Main results

* `rootPool_numRoots_lt_pow`, `slabDir_congr_of_ne`, `RootPoolRep.of_updateRoot`: shared root-count
  pointer-width bound, single-link slab-directory congruence, and single-root `RootPoolRep`
  reconstruction reused by promotion, push-back, slab swap, demotion, and pop-back.
* `writeSlabLink_framedTriple`: `Memory.FramedTriple` (`cost ≤ 12`) for writing a matching
  `(rootSlab, slabOwnerRoot, slabOwnerOrd)` directory triple.
* `promoteRootSlab_framedTriple`, `realizes_promoteRootSlabGen`: `Memory.FramedTriple`
  (`cost ≤ 46 * e.slabSize + 22`) and `Realizes .exact` certificates for `promoteRootSlabGenProg`.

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

/-! ## Section 1: Directory Pointer Bounds, Tail Headroom, and Layout Helpers -/

/-- Capacity preconditions ensuring all root-pool directory entries fit in `ptrBits`. -/
structure RootPoolPtrBounds (e : RootPoolEnv) : Prop where
  /-- Maximum slabs per root fits in `ptrBits`. -/
  maxRootSlabs_le : maxRootSlabs e ≤ 2 ^ e.ptrBits
  /-- Maximum slabs in the shared pool fits in `ptrBits`. -/
  maxPoolSlabs_le : maxPoolSlabs e ≤ 2 ^ e.ptrBits
  /-- Global tail-directory capacity fits in `ptrBits`. -/
  tailDir_le : tailDirCap e ≤ 2 ^ e.ptrBits

private theorem dir_basic_lt (e : RootPoolEnv) :
    dirSUsedIdx < poolDirFields e ∧ dirTUsedIdx < poolDirFields e ∧
    dirTUsedIdx < dirRootTailPosOff e ∧ dirRootTailPosOff e ≤ poolDirFields e := by
  wram_omega

private theorem dir_offs_lt {e : RootPoolEnv} (hnr : 0 < e.numRoots) (hK : 1 ≤ e.slabSize) :
    maxRootSlabs e < poolDirFields e ∧ maxPoolSlabs e < poolDirFields e ∧
    dirRootSlabOff e < poolDirFields e ∧ dirSlabOwnerRootOff e < poolDirFields e ∧
    dirSlabOwnerOrdOff e < poolDirFields e ∧ dirRootTailPosOff e < poolDirFields e ∧
    dirTailOwnerRootOff e < poolDirFields e ∧ dirTailOwnerOrdOff e < poolDirFields e ∧
    2 * e.slabSize < poolDirFields e ∧ 2 * e.numRoots < poolDirFields e := by
  wram_omega [Nat.le_mul_of_pos_left (maxRootSlabs e) hnr,
    Nat.le_mul_of_pos_left (2 * e.slabSize) hnr,
    Nat.le_mul_of_pos_right (2 * e.numRoots) hK]

private theorem dir_hdr_bounds {e : RootPoolEnv} {u₁ q s : ℕ} (hK : 1 ≤ e.slabSize)
    (hu : u₁ < e.numRoots) (hqK : (q + 1) * e.slabSize ≤ e.tableCap1)
    (hsK : (s + 1) * e.slabSize ≤ e.poolCap) :
    q + 1 < maxRootSlabs e ∧ s + 1 < maxPoolSlabs e ∧
    dirRootSlabIdx e u₁ q < poolDirFields e ∧
    dirSlabOwnerRootIdx e s < poolDirFields e ∧
    dirSlabOwnerOrdIdx e s < poolDirFields e ∧
    dirSUsedIdx < dirTUsedIdx ∧ dirTUsedIdx < dirSlabCntIdx u₁ ∧
    dirSlabCntIdx u₁ < dirRootSlabIdx e u₁ q ∧
    dirRootSlabIdx e u₁ q < dirSlabOwnerRootIdx e s ∧
    dirSlabOwnerRootIdx e s < dirSlabOwnerOrdIdx e s ∧
    dirSlabOwnerOrdIdx e s < dirRootTailPosOff e := by
  have hq : q + 1 < maxRootSlabs e := lt_div_max_succ le_rfl hK hqK
  have hs : s + 1 < maxPoolSlabs e := lt_div_max_succ le_rfl hK hsK
  wram_omega [dirRootSlabIdx_lt_slabOwnerRootOff hu (Nat.lt_of_succ_lt hq)]

private theorem dir_tail_bounds {e : RootPoolEnv} {u₁ ord t : ℕ} (hu : u₁ < e.numRoots)
    (hord : ord < 2 * e.slabSize) (ht : t < tailDirCap e) :
    dirRootTailPosIdx e u₁ ord < poolDirFields e ∧
    dirTailOwnerOrdIdx e t < poolDirFields e ∧
    dirRootTailPosOff e ≤ dirRootTailPosIdx e u₁ ord ∧
    dirRootTailPosIdx e u₁ ord < dirTailOwnerRootOff e ∧
    dirRootTailPosIdx e u₁ ord < dirTailOwnerOrdIdx e t := by
  wram_omega [dirRootTailPosIdx_lt_tailOwnerRootOff hu hord]

/-- When `1 ≤ e.slabSize` and `tailDirCap e ≤ 2 ^ e.ptrBits`, `e.numRoots` fits strictly in
`e.ptrBits` bits. -/
theorem rootPool_numRoots_lt_pow {e : RootPoolEnv} (hK : 1 ≤ e.slabSize)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits) : e.numRoots < 2 ^ e.ptrBits := by
  wram_omega [Nat.le_mul_of_pos_right (2 * e.numRoots) hK]

/-- Slab-directory congruence across an update leaving all fields below `dirRootTailPosOff e`
unchanged except possibly `dirSUsedIdx`, `dirTUsedIdx`, `dirSlabCntIdx u₁`, and the single slab
link `(u₀, j₀) ↔ s₀`. -/
theorem slabDir_congr_of_ne {e : RootPoolEnv} {mem₀ mem' : ℕ → ℕ} {u₁ u₀ j₀ s₀ : ℕ}
    (hu₁ : u₁ < e.numRoots) (hu₀ : u₀ < e.numRoots)
    (hj₀ : j₀ < maxRootSlabs e) (hs₀ : s₀ < maxPoolSlabs e)
    (hd : ∀ fidx, fidx ≠ dirSUsedIdx → fidx ≠ dirTUsedIdx → fidx ≠ dirSlabCntIdx u₁ →
      fidx ≠ dirRootSlabIdx e u₀ j₀ → fidx ≠ dirSlabOwnerRootIdx e s₀ →
      fidx ≠ dirSlabOwnerOrdIdx e s₀ → fidx < dirRootTailPosOff e →
      readDirField e mem' fidx = readDirField e mem₀ fidx) :
    (∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem' (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) ∧
    (∀ u < e.numRoots, ∀ j < maxRootSlabs e, ¬(u = u₀ ∧ j = j₀) →
      readDirField e mem' (dirRootSlabIdx e u j) = readDirField e mem₀ (dirRootSlabIdx e u j)) ∧
    (∀ s < maxPoolSlabs e, s ≠ s₀ →
      readDirField e mem' (dirSlabOwnerRootIdx e s) =
        readDirField e mem₀ (dirSlabOwnerRootIdx e s) ∧
      readDirField e mem' (dirSlabOwnerOrdIdx e s) =
        readDirField e mem₀ (dirSlabOwnerOrdIdx e s)) := by
  have hrs₀ := dirRootSlabIdx_lt_slabOwnerRootOff hu₀ hj₀
  refine ⟨fun u hu hne => ?_, fun u hu j hj hne => ?_, fun s hs hne => ⟨?_, ?_⟩⟩
  · apply hd <;> wram_omega
  · have hrs := dirRootSlabIdx_lt_slabOwnerRootOff hu hj
    refine hd _ ?_ ?_ ?_ (fun heq => hne (Nat.mul_add_inj_right hj hj₀ (by wram_omega))) ?_ ?_ ?_
      <;> wram_omega
  · apply hd <;> wram_omega
  · apply hd <;> wram_omega

/-- Reconstruct `RootPoolRep` after updating a single root `u₁`'s count to `newCount` (and
optionally its value row in `vals'`), preserving all other valid roots' slab counts and value rows,
given the new slab bijection and a `PoolRawTailRep` matching `u₁` and the unchanged roots. -/
theorem RootPoolRep.of_updateRoot {V u₁ newCount lowBound : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals vals' : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ}
    {active' : ℕ → ℕ → Prop} {tVals' : ℕ → ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hcap_pool : (∑ u ∈ range e.numRoots, counts u) + newCount ≤ e.poolCap + counts u₁)
    (hst_eq : readDirField e mem' dirSUsedIdx * e.slabSize +
        readDirField e mem' dirTUsedIdx + counts u₁ =
      (∑ u ∈ range e.numRoots, counts u) + newCount)
    (hq_other : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem' (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hvals_other : ∀ u < e.numRoots, u ≠ u₁ → vals' u = vals u)
    (hroot_u1 : newCount ≤ e.tableCap1 ∧
      readDirField e mem' (dirSlabCntIdx u₁) * e.slabSize ≤ newCount ∧
      newCount - readDirField e mem' (dirSlabCntIdx u₁) * e.slabSize < 2 * e.slabSize ∧
      ∀ idx < newCount, vals' u₁ idx < V)
    (hslab_f : ∀ u < e.numRoots, ∀ j < readDirField e mem' (dirSlabCntIdx u),
      let s := readDirField e mem' (dirRootSlabIdx e u j)
      s < readDirField e mem' dirSUsedIdx ∧
      readDirField e mem' (dirSlabOwnerRootIdx e s) = u ∧
      readDirField e mem' (dirSlabOwnerOrdIdx e s) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem' (s * e.slabSize + off) = vals' u (j * e.slabSize + off))
    (hslab_b : ∀ s < readDirField e mem' dirSUsedIdx,
      let u := readDirField e mem' (dirSlabOwnerRootIdx e s)
      let j := readDirField e mem' (dirSlabOwnerOrdIdx e s)
      u < e.numRoots ∧ j < readDirField e mem' (dirSlabCntIdx u) ∧
      readDirField e mem' (dirRootSlabIdx e u j) = s)
    (hraw : PoolRawTailRep V e lowBound active' tVals' mem')
    (hact_u1 : ∀ o, o < newCount - readDirField e mem' (dirSlabCntIdx u₁) * e.slabSize ↔
      active' u₁ o)
    (hact_ne : ∀ u o, u ≠ u₁ →
      ((u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize) ↔
        active' u o))
    (hval_u1 : ∀ o, active' u₁ o →
      tVals' u₁ o = vals' u₁ (readDirField e mem' (dirSlabCntIdx u₁) * e.slabSize + o))
    (hval_ne : ∀ u o, u ≠ u₁ → active' u o →
      tVals' u o = vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) :
    RootPoolRep V e (Function.update counts u₁ newCount) vals' mem' := by
  have hsum := Finset.sum_apply_update_add_of_mem (mem_range.mpr hu) (fun _ c => c)
    counts newCount
  refine RootPoolRep.of_rawTail (lowBound := lowBound)
    (Nat.le_of_add_le_add_right (hsum.trans_le hcap_pool))
    (Nat.add_right_cancel (hst_eq.trans hsum.symm))
    (fun u hu_lt => ?_) hslab_f hslab_b
    (hraw.relabel le_rfl (fun u o => ?_) fun u o hao => ?_)
  · rcases eq_or_ne u u₁ with rfl | hne
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hne, hq_other u hu_lt hne, hvals_other u hu_lt hne]
      exact hrep.root_bounds u hu_lt
  · rcases eq_or_ne u u₁ with rfl | hne
    · rw [Function.update_self]
      exact (hact_u1 o).symm.trans (and_iff_right hu).symm
    · rw [Function.update_of_ne hne]
      exact (hact_ne u o hne).symm.trans (and_congr_right fun h1 => by rw [hq_other u h1 hne])
  · rcases eq_or_ne u u₁ with rfl | hne
    · exact hval_u1 o ((hact_u1 o).mp (Function.update_self u newCount counts ▸ hao.2))
    · rw [hvals_other u hao.1 hne, hq_other u hao.1 hne]
      exact hval_ne u o hne ((hact_ne u o hne).mp ⟨hao.1,
        Function.update_of_ne hne newCount counts ▸ hq_other u hao.1 hne ▸ hao.2⟩)

/-! ## Section 2: `K`-Step Tail-to-Slab Move Loop (`forRangeProg`) -/

private def promoteMoveStepGenProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((e, (u₁, sNew)), i) => do
    let vi ← poolRawTailRemoveGenProg (e, (u₁, i))
    writePoolSlotGenProg (e, (sNew * e.slabSize + i, vi))

private def PromoteMoveStepPre (w : ℕ) : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, (u₁, sNew)), i), s =>
    ∃ totalBits V active tVals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      PoolRawTailRep V e (sNew * e.slabSize + i) active tVals s.mem ∧
      active u₁ i

private theorem realizes_promoteMoveStepGen :
    Realizes .exact promoteMoveStepGenProg WordEncoding.encode WordEncoding.encode
      PromoteMoveStepPre (fun _ _ => 0) := by
  realize [realizes_poolRawTailRemoveGen, realizes_writePoolSlotGen]
  all_goals
    rcases d with ⟨⟨e, ⟨u₁, sNew⟩⟩, i⟩
    obtain ⟨totalBits, V, active, tVals, hv, hfr, hptr, hraw, hact⟩ := h
  · exact ⟨totalBits, V, sNew * e.slabSize + i, active, tVals, hv, hfr, hptr.tailDir_le, hraw,
      hact⟩
  · exact ((Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt (hraw.tail_fwd u₁ i hact).1)).trans_le
      hraw.low_le).trans
      (encRootPoolEnv_coord_6 e ▸ rootPool_coord_fit_left hwords 6 : wordWords e.poolCap 0 < 2 ^ w)
  · have hft := poolRawTailRemove_framedTriple hv hmem hfr hptr.tailDir_le hraw hact
    obtain ⟨hft_r, hft_fr, hft_raw, _⟩ := hft.post
    have hfr_rm := (congrArg Memory.State.frontier (clientState_width w _ _)).symm.trans hft_fr
    have hres_rm := (clientResult_width w _ _).symm.trans hft_r
    exact ⟨totalBits, V, hv, hfr_rm ▸ hfr,
      (Nat.lt_succ_self _).trans_le ((Nat.le_add_right _ _).trans hft_raw.low_le),
      hres_rm ▸ (hraw.active_bounds u₁ i hact).2.2⟩

private def promoteMoveLoopProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit :=
  fun (env, n) => forRangeProg promoteMoveStepGenProg env n

private theorem realizes_promoteMoveLoop :
    Realizes .exact promoteMoveLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe promoteMoveStepGenProg PromoteMoveStepPre w env n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_promoteMoveStepGen fun ⟨⟨_, _⟩, _⟩ _ => by
    rw [promoteMoveStepGenProg, memoryCost_bind', memoryCost_writePoolSlotGenProg]
    omega

private abbrev MoveInv (w V u₁ sNew : ℕ) (e : RootPoolEnv) (active₀ : ℕ → ℕ → Prop)
    (tVals₀ : ℕ → ℕ → ℕ) (s₀ : Memory.State) (k : ℕ) (t : Memory.State) : Prop :=
  t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
  PoolRawTailRep V e (sNew * e.slabSize + k)
    (fun u o => active₀ u o ∧ ¬(u = u₁ ∧ o < k)) tVals₀ t.mem ∧
  readDirField e t.mem dirTUsedIdx + k = readDirField e s₀.mem dirTUsedIdx ∧
  (∀ fidx < dirRootTailPosOff e, fidx ≠ dirTUsedIdx →
    readDirField e t.mem fidx = readDirField e s₀.mem fidx) ∧
  (∀ p < sNew * e.slabSize, readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
  (∀ j < k, readPoolSlot e t.mem (sNew * e.slabSize + j) = tVals₀ u₁ j) ∧
  (∀ off width,
    (off + width ≤ e.dirBitOff ∨
      (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
      e.valPoolBitOff + poolValBits e ≤ off) →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem)

private theorem promoteMoveLoop_framed {w totalBits V u₁ sNew fuel : ℕ} {e : RootPoolEnv}
    {active₀ : ℕ → ℕ → Prop} {tVals₀ : ℕ → ℕ → ℕ} {s₀ : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) (hptr : RootPoolPtrBounds e)
    (hraw₀ : PoolRawTailRep V e (sNew * e.slabSize) active₀ tVals₀ s₀.mem)
    (hact₀ : ∀ j < fuel, active₀ u₁ j) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    forRangeSafe promoteMoveStepGenProg PromoteMoveStepPre w (e, (u₁, sNew)) fuel s₀ ∧
    Memory.FramedTriple w s₀ (promoteMoveLoopProg ((e, (u₁, sNew)), fuel)) (36 * fuel) S
      (fun () => MoveInv w V u₁ sNew e active₀ tVals₀ s₀ fuel) := by
  refine forRangeProg_framed (MoveInv w V u₁ sNew e active₀ tVals₀ s₀)
    ⟨rfl, hwf₀, hraw₀.relabel (Nat.add_zero _).le
        (fun _ _ => by simp only [Nat.not_lt_zero, and_false, not_false_eq_true, and_true])
        (fun _ _ _ => rfl),
      Nat.add_zero _, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hfr_t, hwf_t, hraw_k, htu_k, hdir_k, hlow_k, hslab_k, hdis_k⟩ _ => ?_)
    (fun _ hi _ => hi)
  have hk_a : active₀ u₁ k ∧ ¬(u₁ = u₁ ∧ k < k) := ⟨hact₀ k hk, fun ⟨_, h⟩ => Nat.lt_irrefl k h⟩
  refine ⟨⟨totalBits, V, _, tVals₀, hv, hfr_t ▸ hfr₀, hptr, hraw_k, hk_a⟩, ?_⟩
  dsimp only [promoteMoveStepGenProg]
  refine (((poolRawTailRemove_framedTriple hv hwf_t (hfr_t ▸ hfr₀) hptr.tailDir_le hraw_k
    hk_a).wellFormed hwf_t).mono le_rfl
    fun _ tA ⟨⟨hv_eq, hfrA, hrawA, htuA, hdirA, hlowA, hdisA⟩, hwfA⟩ => ?_).bind_same
    (c₁ := 32) (c₂ := 4)
  rw [hv_eq]
  refine ((writePoolSlot_framedTriple hv hwfA (hfrA ▸ hfr_t ▸ hfr₀)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_add_right _ _).trans hrawA.low_le))
    (hraw_k.active_bounds u₁ k hk_a).2.2).wellFormed hwfA).mono le_rfl
    fun _ t' ⟨⟨hfr', hp_new, hp_oth, hdir', hdis'⟩, hwf_t'⟩ => ?_
  have ⟨_, htu_lt, _, hrt_le⟩ := dir_basic_lt e
  refine ⟨hfr'.trans (hfrA.trans hfr_t), hwf_t',
    (hrawA.congr (hdir' _ htu_lt) (fun idx _ hidx => hdir' idx hidx)
      fun _ hlow _ => hp_oth _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlow))
    ).relabel (Nat.add_assoc _ _ _).symm.le
      (fun _ _ => ⟨fun ⟨⟨ha, h1⟩, h2⟩ => ⟨ha, fun ⟨hu, h⟩ =>
          (Nat.lt_succ_iff_lt_or_eq.mp h).elim (fun h' => h1 ⟨hu, h'⟩) (fun h' => h2 ⟨hu, h'⟩)⟩,
        fun ⟨ha, h⟩ => ⟨⟨ha, fun ⟨hu, h1⟩ => h ⟨hu, Nat.lt_succ_of_lt h1⟩⟩,
          fun ⟨hu, h2⟩ => h ⟨hu, h2 ▸ Nat.lt_succ_self k⟩⟩⟩)
      (fun _ _ _ => rfl),
    by rw [hdir' _ htu_lt, Nat.add_comm k 1, ← Nat.add_assoc, htuA, htu_k],
    fun fidx hf hne =>
      (hdir' fidx (hf.trans_le hrt_le)).trans ((hdirA fidx hf hne).trans (hdir_k fidx hf hne)),
    fun p hp => (hp_oth p (Nat.ne_of_lt (hp.trans_le (Nat.le_add_right _ k)))).trans
      ((hlowA p (Nat.lt_succ_of_lt (hp.trans_le (Nat.le_add_right _ k)))).trans (hlow_k p hp)),
    fun j hj => (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim (· ▸ hp_new) fun hj' =>
      (hp_oth _ (Nat.ne_of_lt (Nat.add_lt_add_left hj' _))).trans
        ((hlowA _ (Nat.lt_succ_of_lt (Nat.add_lt_add_left hj' _))).trans (hslab_k j hj')),
    fun off width hd => by
      rw [hdis' off width (hd.elim (fun h1 => Or.inl (h1.trans (le_trans (Nat.le_add_right _ _)
          hv.hdir_val))) (fun h2 => h2.elim (fun ⟨_, h2b⟩ => Or.inl h2b) Or.inr)),
        hdisA off width hd, hdis_k off width hd]⟩

/-! ## Section 3: `K`-Step Tail-Ordinal Shift Loop (`forRangeProg`) -/

private def promoteShiftOrdStepGenProg : (RootPoolEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((e, u₁), j) => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offTP ← pure (2 + e.numRoots + e.numRoots * mrs + 2 * mps)
    let offTR ← pure (offTP + e.numRoots * (2 * e.slabSize))
    let offTO ← pure (offTR + (2 * e.numRoots * e.slabSize + 2))
    let baseU ← pure (offTP + u₁ * (2 * e.slabSize))
    let tPos ← readDirFieldGenProg (e, baseU + (e.slabSize + j))
    writeDirFieldGenProg (e, (baseU + j, tPos))
    writeDirFieldGenProg (e, (offTO + tPos, j))

private def PromoteShiftOrdStepPre (w : ℕ) : (RootPoolEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, u₁), j), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      u₁ < e.numRoots ∧ j < e.slabSize ∧
      readDirField e s.mem (dirRootTailPosIdx e u₁ (e.slabSize + j)) < tailDirCap e

private theorem realizes_promoteShiftOrdStepGen :
    Realizes .exact promoteShiftOrdStepGenProg WordEncoding.encode WordEncoding.encode
      PromoteShiftOrdStepPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨⟨e, u₁⟩, j⟩
    obtain ⟨totalBits, V, hv, hfr, hptr, hu, hj, htp⟩ := h
    dsimp only at *
    obtain ⟨hmr, hmp⟩ := slab_caps_eq hv.hslab
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := dir_offs_lt (Nat.zero_lt_of_lt hu) hv.hslab
    have := dirRootTailPosIdx_lt_poolDirFields hu (show e.slabSize + j < 2 * e.slabSize by omega)
    have := rootPool_dirFields_lt_pow hv
    have := hptr.tailDir_le
    have := Nat.le_mul_of_pos_left e.slabSize (show 0 < 2 * e.numRoots by omega)
    have := hv.hslab
    try rw [dirRootTailPosOff_eq hv.hslab]
    simp only [clientResult_readDirFieldGenProg, hmr, hmp, dirRootTailPosIdx] at *
    first
    | exact ⟨totalBits, V, hv, hfr, by omega⟩
    | (refine ⟨totalBits, V, hv, ?_, by first | omega | wram_omega⟩
       repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState (w := 0) _ _)))
    | omega
    | wram_omega

private abbrev shiftAct (K u₁ k : ℕ) (activeBase : ℕ → ℕ → Prop) (u o : ℕ) : Prop :=
  if u = u₁ then o < k ∨ (K + k ≤ o ∧ o < 2 * K) else activeBase u o

private abbrev shiftVal (K u₁ : ℕ) (uValsNew : ℕ → ℕ) (tValsBase : ℕ → ℕ → ℕ) (u o : ℕ) : ℕ :=
  if u = u₁ then (if o < K then uValsNew o else uValsNew (o - K)) else tValsBase u o

private theorem shiftAct_prev {K u₁ k : ℕ} {activeBase : ℕ → ℕ → Prop} {u o : ℕ}
    (hne : ¬(u = u₁ ∧ o = k)) (hao : shiftAct K u₁ (k + 1) activeBase u o) :
    shiftAct K u₁ k activeBase u o := by
  dsimp only [shiftAct] at hao ⊢
  by_cases hu : u = u₁
  · simp only [hu, ↓reduceIte, true_and] at hne hao ⊢
    omega
  · simpa only [hu, ↓reduceIte] using hao

private theorem shiftOrd_dir_congr {V lowBound : ℕ} {e : RootPoolEnv} {activeBase : ℕ → ℕ → Prop}
    {uValsNew : ℕ → ℕ} {tValsBase : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ} {u₁ k tPos : ℕ}
    (hu : u₁ < e.numRoots) (hk : k < e.slabSize) (htp : tPos < tailDirCap e)
    (hraw_k : PoolRawTailRep V e lowBound (shiftAct e.slabSize u₁ k activeBase)
      (shiftVal e.slabSize u₁ uValsNew tValsBase) mem)
    (hd_eq : ∀ fidx, fidx ≠ dirRootTailPosIdx e u₁ k → fidx ≠ dirTailOwnerOrdIdx e tPos →
      readDirField e mem' fidx = readDirField e mem fidx) :
    (∀ fidx < dirRootTailPosOff e, readDirField e mem' fidx = readDirField e mem fidx) ∧
    (∀ t' < tailDirCap e,
      readDirField e mem' (dirTailOwnerRootIdx e t') =
        readDirField e mem (dirTailOwnerRootIdx e t')) ∧
    (∀ t', t' ≠ tPos → t' < tailDirCap e →
      readDirField e mem' (dirTailOwnerOrdIdx e t') =
        readDirField e mem (dirTailOwnerOrdIdx e t')) ∧
    (∀ u o, shiftAct e.slabSize u₁ k activeBase u o →
      readDirField e mem' (dirRootTailPosIdx e u o) =
        readDirField e mem (dirRootTailPosIdx e u o)) :=
  have hk2 := hk.trans_le (Nat.le_mul_of_pos_left e.slabSize zero_lt_two)
  have ⟨_, _, hrt_ge, hrt_lt, _⟩ := dir_tail_bounds hu hk2 htp
  ⟨fun _ hf => hd_eq _ (Nat.ne_of_lt (hf.trans_le hrt_ge))
      (Nat.ne_of_lt (hf.trans_le (hrt_ge.trans (dir_tail_bounds hu hk2 htp).2.2.2.2.le))),
    fun _ ht => hd_eq _ (Nat.ne_of_gt (hrt_lt.trans_le (Nat.le_add_right _ _)))
      (Nat.ne_of_lt ((Nat.add_lt_add_left ht _).trans_le (Nat.le_add_right _ _))),
    fun _ hne ht => hd_eq _ (Nat.ne_of_gt (dir_tail_bounds hu hk2 ht).2.2.2.2)
      (hne ∘ Nat.add_left_cancel),
    fun u o hao => by
      obtain ⟨hu', ho', _⟩ := hraw_k.active_bounds u o hao
      refine hd_eq _ (fun h => ?_) (Nat.ne_of_lt (dir_tail_bounds hu' ho' htp).2.2.2.2)
      obtain ⟨rfl, rfl⟩ := dirRootTailPosIdx_inj ho' hk2 h
      exact ((ite_eq_left rfl).mp hao).elim (Nat.lt_irrefl _) fun ⟨h1, _⟩ =>
        Nat.not_lt.mpr h1 (hk.trans_le (Nat.le_add_right _ _))⟩

private theorem promoteShiftOrdStep_tail_fwd {V lowBound u₁ k tPos : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {uValsNew : ℕ → ℕ} {tValsBase : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ} (hk : k < e.slabSize)
    (hraw_k : PoolRawTailRep V e lowBound (shiftAct e.slabSize u₁ k activeBase)
      (shiftVal e.slabSize u₁ uValsNew tValsBase) mem)
    (htp_lt : tPos < readDirField e mem dirTUsedIdx)
    (htor_k : readDirField e mem (dirTailOwnerRootIdx e tPos) = u₁)
    (htoo_k : readDirField e mem (dirTailOwnerOrdIdx e tPos) = e.slabSize + k)
    (hpv_k : readPoolSlot e mem (e.poolCap - 1 - tPos) =
      shiftVal e.slabSize u₁ uValsNew tValsBase u₁ k)
    (htp_new : readDirField e mem' (dirRootTailPosIdx e u₁ k) = tPos)
    (hrd' : readDirField e mem' (dirTailOwnerOrdIdx e tPos) = k)
    (hd_tu : readDirField e mem' dirTUsedIdx = readDirField e mem dirTUsedIdx)
    (hd_tor : ∀ t' < tailDirCap e,
      readDirField e mem' (dirTailOwnerRootIdx e t') =
        readDirField e mem (dirTailOwnerRootIdx e t'))
    (hd_too : ∀ t', t' ≠ tPos → t' < tailDirCap e →
      readDirField e mem' (dirTailOwnerOrdIdx e t') =
        readDirField e mem (dirTailOwnerOrdIdx e t'))
    (hd_rt : ∀ u o, shiftAct e.slabSize u₁ k activeBase u o →
      readDirField e mem' (dirRootTailPosIdx e u o) =
        readDirField e mem (dirRootTailPosIdx e u o))
    (hp_tail : ∀ t,
      readPoolSlot e mem' (e.poolCap - 1 - t) = readPoolSlot e mem (e.poolCap - 1 - t))
    (u o : ℕ) (hao : shiftAct e.slabSize u₁ (k + 1) activeBase u o) :
    let t := readDirField e mem' (dirRootTailPosIdx e u o)
    t < readDirField e mem' dirTUsedIdx ∧
      readDirField e mem' (dirTailOwnerRootIdx e t) = u ∧
      readDirField e mem' (dirTailOwnerOrdIdx e t) = o ∧
      readPoolSlot e mem' (e.poolCap - 1 - t) = shiftVal e.slabSize u₁ uValsNew tValsBase u o := by
  dsimp only
  by_cases huo : u = u₁ ∧ o = k
  · rw [huo.1, huo.2, htp_new, hd_tor _ (htp_lt.trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)),
      htor_k, hrd', hd_tu, hp_tail, hpv_k]
    exact ⟨htp_lt, rfl, rfl, rfl⟩
  · obtain ⟨ht_old, htr_old, hto_old, hpv_old⟩ := hraw_k.tail_fwd u o (shiftAct_prev huo hao)
    have htc := ht_old.trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)
    rw [hd_rt u o (shiftAct_prev huo hao), hd_tu, hd_tor _ htc, hd_too _ (fun heq => by
      have h := (htr_old.symm.trans (heq ▸ htor_k)) ▸ (hto_old.symm.trans (heq ▸ htoo_k)) ▸ hao
      exact ((ite_eq_left rfl).mp h).elim
        (Nat.not_lt.mpr (Nat.le_trans hk (Nat.le_add_right _ _)))
        fun ⟨h1, _⟩ => Nat.not_lt.mpr h1 (Nat.lt_succ_self _)) htc, hp_tail]
    exact ⟨ht_old, htr_old, hto_old, hpv_old⟩

private theorem promoteShiftOrdStep_tail_bwd {V lowBound u₁ k tPos : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {uValsNew : ℕ → ℕ} {tValsBase : ℕ → ℕ → ℕ}
    {mem mem' : ℕ → ℕ}
    (hraw_k : PoolRawTailRep V e lowBound (shiftAct e.slabSize u₁ k activeBase)
      (shiftVal e.slabSize u₁ uValsNew tValsBase) mem)
    (htp_eq : readDirField e mem (dirRootTailPosIdx e u₁ (e.slabSize + k)) = tPos)
    (htp_tc : tPos < tailDirCap e)
    (htor_k : readDirField e mem (dirTailOwnerRootIdx e tPos) = u₁)
    (htp_new : readDirField e mem' (dirRootTailPosIdx e u₁ k) = tPos)
    (hrd' : readDirField e mem' (dirTailOwnerOrdIdx e tPos) = k)
    (hd_tu : readDirField e mem' dirTUsedIdx = readDirField e mem dirTUsedIdx)
    (hd_tor : ∀ t' < tailDirCap e,
      readDirField e mem' (dirTailOwnerRootIdx e t') =
        readDirField e mem (dirTailOwnerRootIdx e t'))
    (hd_too : ∀ t', t' ≠ tPos → t' < tailDirCap e →
      readDirField e mem' (dirTailOwnerOrdIdx e t') =
        readDirField e mem (dirTailOwnerOrdIdx e t'))
    (hd_rt : ∀ u o, shiftAct e.slabSize u₁ k activeBase u o →
      readDirField e mem' (dirRootTailPosIdx e u o) =
        readDirField e mem (dirRootTailPosIdx e u o))
    (t' : ℕ) (ht' : t' < readDirField e mem' dirTUsedIdx) :
    let u := readDirField e mem' (dirTailOwnerRootIdx e t')
    let o := readDirField e mem' (dirTailOwnerOrdIdx e t')
    shiftAct e.slabSize u₁ (k + 1) activeBase u o ∧
      readDirField e mem' (dirRootTailPosIdx e u o) = t' := by
  dsimp only
  rcases eq_or_ne t' tPos with rfl | hne_tp
  · rw [hd_tor _ htp_tc, htor_k, hrd', shiftAct, ite_eq_left rfl]
    exact ⟨Or.inl (Nat.lt_succ_self k), htp_new⟩
  · obtain ⟨hao_old, htp_old⟩ := hraw_k.tail_bwd t' (hd_tu ▸ ht')
    have ht_tc := (hd_tu ▸ ht').trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)
    rw [hd_tor _ ht_tc, hd_too _ hne_tp ht_tc, hd_rt _ _ hao_old]
    refine ⟨?_, htp_old⟩
    by_cases hu_eq : readDirField e mem (dirTailOwnerRootIdx e t') = u₁
    · exact (ite_eq_left hu_eq).mpr (((ite_eq_left hu_eq).mp hao_old).imp
        (·.trans (Nat.lt_succ_self k)) fun ⟨h1, h2⟩ =>
          ⟨Nat.lt_of_le_of_ne h1 fun ho =>
            hne_tp (htp_old.symm.trans ((hu_eq ▸ ho ▸ htp_eq : _ = tPos))), h2⟩)
    · exact (ite_eq_right hu_eq).mpr ((ite_eq_right hu_eq).mp hao_old)

private def promoteShiftOrdLoopProg : (RootPoolEnv × ℕ) × ℕ → Memory.Prog Unit :=
  fun (env, n) => forRangeProg promoteShiftOrdStepGenProg env n

private theorem realizes_promoteShiftOrdLoop :
    Realizes .exact promoteShiftOrdLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe promoteShiftOrdStepGenProg PromoteShiftOrdStepPre w env n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_promoteShiftOrdStepGen fun ⟨⟨_, _⟩, _⟩ _ => by
    simp only [promoteShiftOrdStepGenProg, pure_bind, memoryCost_bind',
      memoryCost_readDirFieldGenProg]
    omega

private abbrev ShiftOrdInv (w V lowBound u₁ : ℕ) (e : RootPoolEnv)
    (activeBase : ℕ → ℕ → Prop) (tValsBase : ℕ → ℕ → ℕ) (uValsNew : ℕ → ℕ)
    (s₁ : Memory.State) (k : ℕ) (t : Memory.State) : Prop :=
  t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
  PoolRawTailRep V e lowBound (shiftAct e.slabSize u₁ k activeBase)
    (shiftVal e.slabSize u₁ uValsNew tValsBase) t.mem ∧
  (∀ fidx < dirRootTailPosOff e, readDirField e t.mem fidx = readDirField e s₁.mem fidx) ∧
  (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s₁.mem p) ∧
  (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₁.mem)

private theorem promoteShiftOrdLoop_framed {w totalBits V lowBound u₁ fuel : ℕ}
    {e : RootPoolEnv} {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ}
    {uValsNew : ℕ → ℕ} {s₁ : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf₁ : Memory.WellFormed w s₁)
    (hfr₁ : e.streamBase + packedWords totalBits 1 w ≤ s₁.frontier) (hptr : RootPoolPtrBounds e)
    (hu : u₁ < e.numRoots) (hfuel : fuel ≤ e.slabSize)
    (hraw₁ : PoolRawTailRep V e lowBound
      (fun u o => if u = u₁ then e.slabSize ≤ o ∧ o < 2 * e.slabSize else activeBase u o)
      (fun u o => if u = u₁ then uValsNew (o - e.slabSize) else tValsBase u o) s₁.mem) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    forRangeSafe promoteShiftOrdStepGenProg PromoteShiftOrdStepPre w (e, u₁) fuel s₁ ∧
    Memory.FramedTriple w s₁ (promoteShiftOrdLoopProg ((e, u₁), fuel)) (10 * fuel) S
      (fun () =>
        ShiftOrdInv w V lowBound u₁ e activeBase tValsBase uValsNew s₁ fuel) := by
  refine forRangeProg_framed (ShiftOrdInv w V lowBound u₁ e activeBase tValsBase uValsNew s₁)
    ⟨rfl, hwf₁, hraw₁.relabel le_rfl
        (fun _ _ => by simp only [shiftAct, Nat.add_zero, Nat.not_lt_zero, false_or])
        (fun _ _ hao => by
          dsimp only [shiftVal]
          split_ifs at hao ⊢ <;> first | rfl | omega),
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    (fun k hk t ⟨hfr_t, hwf_t, hraw_k, hdir_k, hp_k, hdis_k⟩ _ => ?_) fun _ hi _ => hi
  have hk_lt := hk.trans_le hfuel
  have hk2 := hk_lt.trans_le (Nat.le_mul_of_pos_left e.slabSize zero_lt_two)
  have hKk2 := Nat.two_mul e.slabSize ▸ Nat.add_lt_add_left hk_lt e.slabSize
  have hact_k : shiftAct e.slabSize u₁ k activeBase u₁ (e.slabSize + k) :=
    (ite_eq_left rfl).mpr (Or.inr ⟨le_rfl, hKk2⟩)
  obtain ⟨htp_lt, htor_k, htoo_k, hpv_k⟩ := hraw_k.tail_fwd u₁ (e.slabSize + k) hact_k
  have htp_tc := htp_lt.trans (Nat.lt_of_succ_lt hraw_k.tUsed_lt)
  have ⟨hrt_new, htoo_lt, _, _, hrt_lt_to⟩ := dir_tail_bounds hu hk2 htp_tc
  refine ⟨⟨totalBits, V, hv, hfr_t ▸ hfr₁, hptr, hu, hk_lt, htp_tc⟩, ?_⟩
  simp only [promoteShiftOrdStepGenProg, pure_bind, dirRootTailPosOff_eq hv.hslab]
  refine framed_readDir (cost := 8) (idx := dirRootTailPosIdx e u₁ (e.slabSize + k)) hv
    (hfr_t ▸ hfr₁) (dir_tail_bounds hu hKk2 htp_tc).1 ?_
  refine framed_writeDir (cost := 4) (idx := dirRootTailPosIdx e u₁ k) hv hwf_t (hfr_t ▸ hfr₁)
    hrt_new (htp_tc.trans_le hptr.tailDir_le) fun t₂ hwf2 hfr2 hrd2 hd_oth2 hp_oth2 hdis2 => ?_
  refine ((writeDirField_framedTriple hv hwf2 (hfr2 ▸ hfr_t ▸ hfr₁) htoo_lt
    (by wram_omega [hptr.tailDir_le,
      Nat.le_mul_of_pos_left e.slabSize (show 0 < 2 * e.numRoots by omega)])).wellFormed
    hwf2).mono le_rfl fun _ t' ⟨⟨hfr', hrd', hd_oth', hp_oth', hdis'⟩, hwf_t'⟩ => ?_
  have ⟨hd_low, hd_tor, hd_too, hd_rt⟩ := shiftOrd_dir_congr (mem' := t'.mem)
    (tPos := readDirField e t.mem (dirRootTailPosIdx e u₁ (e.slabSize + k))) hu hk_lt htp_tc hraw_k
    fun fidx h1 h2 => (hd_oth' fidx h2).trans (hd_oth2 fidx h1)
  have hd_tu := hd_low dirTUsedIdx (dir_basic_lt e).2.2.1
  have htp_new := (hd_oth' _ (Nat.ne_of_lt hrt_lt_to)).trans hrd2
  have hp_oth p hp := (hp_oth' p hp).trans (hp_oth2 p hp)
  have hpc := (Nat.zero_lt_of_lt htp_lt).trans_le ((Nat.le_add_left _ _).trans hraw_k.low_le)
  have hval_eq : shiftVal e.slabSize u₁ uValsNew tValsBase u₁ (e.slabSize + k) =
      shiftVal e.slabSize u₁ uValsNew tValsBase u₁ k := by
    simp only [shiftVal, ↓reduceIte, Nat.not_lt.mpr (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ite_eq_left hk_lt]
  exact ⟨hfr'.trans (hfr2.trans hfr_t), hwf_t',
    ⟨hd_tu ▸ hraw_k.low_le, fun u o hao => if huo : u = u₁ ∧ o = k then
        huo.1.symm ▸ huo.2.symm ▸
          ⟨hu, hk2, hval_eq ▸ (hraw_k.active_bounds u₁ (e.slabSize + k) hact_k).2.2⟩
      else hraw_k.active_bounds u o (shiftAct_prev huo hao),
      promoteShiftOrdStep_tail_fwd hk_lt hraw_k htp_lt htor_k htoo_k (hval_eq ▸ hpv_k) htp_new hrd'
        hd_tu hd_tor hd_too hd_rt
        (fun _ => hp_oth _ ((Nat.sub_le _ _).trans_lt (Nat.sub_lt hpc Nat.zero_lt_one))),
      promoteShiftOrdStep_tail_bwd hraw_k rfl htp_tc htor_k htp_new hrd' hd_tu hd_tor hd_too hd_rt⟩,
    fun fidx hf => (hd_low fidx hf).trans (hdir_k fidx hf),
    fun p hp => (hp_oth p hp).trans (hp_k p hp),
    fun o n hd => (hdis' o n hd).trans ((hdis2 o n hd).trans (hdis_k o n hd))⟩

/-! ## Section 4: 5-Field Slab Header Finalizer -/

/-- `Memory.FramedTriple` (`cost ≤ 12`) for writing a matching
`(rootSlab[u, j], slabOwnerRoot[sb], slabOwnerOrd[sb])` directory link. -/
theorem writeSlabLink_framedTriple {w totalBits V u j sb : ℕ} {e : RootPoolEnv}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hu : u < e.numRoots) (hj : j < maxRootSlabs e) (hsb : sb < maxPoolSlabs e) :
    Memory.FramedTriple w s
      (do
        writeDirFieldGenProg (e, (dirRootSlabIdx e u j, sb))
        writeDirFieldGenProg (e, (dirSlabOwnerRootIdx e sb, u))
        writeDirFieldGenProg (e, (dirSlabOwnerOrdIdx e sb, j))) 12
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem (dirRootSlabIdx e u j) = sb ∧
      readDirField e t.mem (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e t.mem (dirSlabOwnerOrdIdx e sb) = j ∧
      (∀ fidx, fidx ≠ dirRootSlabIdx e u j → fidx ≠ dirSlabOwnerRootIdx e sb →
        fidx ≠ dirSlabOwnerOrdIdx e sb → readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  have hrs := dirRootSlabIdx_lt_slabOwnerRootOff hu hj
  refine framed_writeDir (cost := 8) hv hwf hfr (by wram_omega)
    (hsb.trans_le hptr.maxPoolSlabs_le) fun t₁ hw₁ hr₁ hw1 ho1 hp1 hd1 => ?_
  refine framed_writeDir (cost := 4) hv hw₁ (hr₁ ▸ hfr) (by wram_omega)
    (hu.trans (rootPool_numRoots_lt_pow hv.hslab hptr.tailDir_le))
    fun t₂ hw₂ hr₂ hw2 ho2 hp2 hd2 => ?_
  refine ((writeDirField_framedTriple hv hw₂ (hr₂ ▸ hr₁ ▸ hfr) (by wram_omega)
    (hj.trans_le hptr.maxRootSlabs_le)).wellFormed hw₂).mono le_rfl
    fun _ t ⟨⟨hr₃, hw3, ho3, hp3, hd3⟩, hw_t⟩ => ?_
  exact ⟨hr₃.trans (hr₂.trans hr₁), hw_t,
    (ho3 _ (by wram_omega)).trans ((ho2 _ (by wram_omega)).trans hw1),
    (ho3 _ (by wram_omega)).trans hw2, hw3,
    fun f h1 h2 h3 => (ho3 f h3).trans ((ho2 f h2).trans (ho1 f h1)),
    fun p hp => (hp3 p hp).trans ((hp2 p hp).trans (hp1 p hp)),
    fun o wd hd => (hd3 o wd hd).trans ((hd2 o wd hd).trans (hd1 o wd hd))⟩

private def promoteFinishHdrGenProg : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (u₁, (q_b, sNew))) => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offRS ← pure (2 + e.numRoots)
    let offSR ← pure (offRS + e.numRoots * mrs)
    let offSO ← pure (offSR + mps)
    writeDirFieldGenProg (e, (offRS + u₁ * mrs + q_b, sNew))
    writeDirFieldGenProg (e, (offSR + sNew, u₁))
    writeDirFieldGenProg (e, (offSO + sNew, q_b))
    writeDirFieldGenProg (e, (2 + u₁, q_b + 1))
    writeDirFieldGenProg (e, (0, sNew + 1))

private def PromoteFinishHdrPre (w : ℕ) : RootPoolEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (u₁, (q_b, sNew))), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      u₁ < e.numRoots ∧ (q_b + 1) * e.slabSize ≤ e.tableCap1 ∧ (sNew + 1) * e.slabSize ≤ e.poolCap

private theorem realizes_promoteFinishHdrGen :
    Realizes .exact promoteFinishHdrGenProg WordEncoding.encode WordEncoding.encode
      PromoteFinishHdrPre (fun _ _ => 0) := by
  realize [realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, ⟨q_b, sNew⟩⟩⟩
    obtain ⟨totalBits, V, hv, hfr, hptr, hu, hqK, hsK⟩ := h
    dsimp only at *
    obtain ⟨hmr, hmp⟩ := slab_caps_eq hv.hslab
    obtain ⟨_, _, _, _, _, _⟩ := dir_offs_lt (Nat.zero_lt_of_lt hu) hv.hslab
    obtain ⟨_, _, _, _, _, _⟩ := dir_hdr_bounds hv.hslab hu hqK hsK
    have := rootPool_dirFields_lt_pow hv
    have := rootPool_numRoots_lt_pow hv.hslab hptr.tailDir_le
    obtain ⟨_, _, _⟩ := hptr
    have := hv.hslab
    try simp only [hmr, hmp]
    first
    | (refine ⟨totalBits, V, hv, ?_, by first | omega | wram_omega, by omega⟩
       repeat (first | exact hfr | refine le_trans ?_ (frontier_le_clientState (w := 0) _ _)))
    | omega
    | wram_omega

private theorem promoteFinishHdr_framedTriple {w totalBits V u₁ q_b sNew : ℕ} {e : RootPoolEnv}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hu : u₁ < e.numRoots) (hqK : (q_b + 1) * e.slabSize ≤ e.tableCap1)
    (hsK : (sNew + 1) * e.slabSize ≤ e.poolCap) :
    Memory.FramedTriple w s (promoteFinishHdrGenProg (e, (u₁, (q_b, sNew)))) 20
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem dirSUsedIdx = sNew + 1 ∧
      readDirField e t.mem (dirSlabCntIdx u₁) = q_b + 1 ∧
      readDirField e t.mem (dirRootSlabIdx e u₁ q_b) = sNew ∧
      readDirField e t.mem (dirSlabOwnerRootIdx e sNew) = u₁ ∧
      readDirField e t.mem (dirSlabOwnerOrdIdx e sNew) = q_b ∧
      (∀ fidx, fidx ≠ dirSUsedIdx → fidx ≠ dirSlabCntIdx u₁ →
        fidx ≠ dirRootSlabIdx e u₁ q_b → fidx ≠ dirSlabOwnerRootIdx e sNew →
        fidx ≠ dirSlabOwnerOrdIdx e sNew → readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  obtain ⟨hq1, hs1, _, _, _, h01, h12, h23, h34, h45, _⟩ := dir_hdr_bounds hv.hslab hu hqK hsK
  simp only [promoteFinishHdrGenProg, pure_bind, (slab_caps_eq hv.hslab).1,
    (slab_caps_eq hv.hslab).2]
  rw [← bind_assoc, ← bind_assoc, bind_assoc (writeDirFieldGenProg _)]
  refine ((writeSlabLink_framedTriple hv hwf hfr hptr hu (Nat.lt_of_succ_lt hq1)
    (Nat.lt_of_succ_lt hs1)).mono le_rfl
    fun _ t₃ ⟨hr3, hw_t3, hw1, hw2, hw3, ho3, hp3, hd3⟩ => ?_).bind_same (c₁ := 12) (c₂ := 8)
  refine framed_writeDir (cost := 4) (idx := dirSlabCntIdx u₁) hv hw_t3 (hr3 ▸ hfr)
    (dir_slabCnt_lt_poolDirFields hu) (hq1.trans_le hptr.maxRootSlabs_le)
    fun t₄ hw_t4 hr4 hw4 ho4 hp4 hd4 => ?_
  refine ((writeDirField_framedTriple hv hw_t4 (hr4 ▸ hr3 ▸ hfr) (dir_basic_lt e).1
    (hs1.trans_le hptr.maxPoolSlabs_le)).wellFormed hw_t4).mono le_rfl
    fun _ t ⟨⟨hr5, hw5, ho5, hp5, hd5⟩, hw_t⟩ => ?_
  exact ⟨hr5.trans (hr4.trans hr3), hw_t, hw5, (ho5 _ (by omega)).trans hw4,
    (ho5 _ (by omega)).trans ((ho4 _ (by omega)).trans hw1),
    (ho5 _ (by omega)).trans ((ho4 _ (by omega)).trans hw2),
    (ho5 _ (by omega)).trans ((ho4 _ (by omega)).trans hw3),
    fun _ h1 h2 h3 h4 h5 => (ho5 _ h1).trans ((ho4 _ h2).trans (ho3 _ h3 h4 h5)),
    fun p hp => (hp5 p hp).trans ((hp4 p hp).trans (hp3 p hp)),
    fun off width hd => (hd5 off width hd).trans ((hd4 off width hd).trans (hd3 off width hd))⟩

/-! ## Section 5: Complete `2 * K` Slab Promotion (`promoteRootSlabGenProg`) -/

/-- Parameter-free `Memory.Prog` promoting root `u₁`'s `K` lower tail entries `(u₁, 0 .. K - 1)`
into physical slab `sNew = sUsed`, shifting `(u₁, K .. 2 * K - 1)` down to `(u₁, 0 .. K - 1)`,
and updating the 5 slab-directory header fields (`cost ≤ 46 * e.slabSize + 22`). -/
def promoteRootSlabGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (u₁, q_b)) => do
    let sNew ← readDirFieldGenProg (e, 0)
    promoteMoveLoopProg ((e, (u₁, sNew)), e.slabSize)
    promoteShiftOrdLoopProg ((e, u₁), e.slabSize)
    promoteFinishHdrGenProg (e, (u₁, (q_b, sNew)))

/-- Admissibility domain for `promoteRootSlabGenProg` on root `u₁` with current slab count `q_b`
and `2 * K` active tail items `(u₁, 0 .. 2 * K - 1)`. -/
@[expose] def PromoteRootSlabPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, q_b)), s =>
    ∃ (totalBits V : ℕ) (activeBase : ℕ → ℕ → Prop) (tValsBase : ℕ → ℕ → ℕ) (uVals : ℕ → ℕ),
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      (q_b + 1) * e.slabSize ≤ e.tableCap1 ∧
      PoolRawTailRep V e (readDirField e s.mem dirSUsedIdx * e.slabSize)
        (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o)
        (fun u o => if u = u₁ then uVals o else tValsBase u o) s.mem

private theorem promote_sNew_slab_le {V : ℕ} {e : RootPoolEnv} {u₁ : ℕ}
    {activeBase : ℕ → ℕ → Prop} {tVals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw : PoolRawTailRep V e (readDirField e mem dirSUsedIdx * e.slabSize)
      (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o) tVals mem) :
    (readDirField e mem dirSUsedIdx + 1) * e.slabSize ≤ e.poolCap := by
  have hcard := card_le_card_of_injOn (s := range (2 * e.slabSize))
    (t := range (readDirField e mem dirTUsedIdx))
    (fun o => readDirField e mem (dirRootTailPosIdx e u₁ o))
    (fun o ho => mem_range.mpr (hraw.tail_fwd u₁ o ((ite_eq_left rfl).mpr (mem_range.mp ho))).1)
    fun o₁ ho₁ o₂ ho₂ heq =>
      (hraw.tail_fwd u₁ o₁ ((ite_eq_left rfl).mpr (mem_range.mp ho₁))).2.2.1.symm.trans
        ((congrArg (fun t => readDirField e mem (dirTailOwnerOrdIdx e t)) heq).trans
          (hraw.tail_fwd u₁ o₂ ((ite_eq_left rfl).mpr (mem_range.mp ho₂))).2.2.1)
  rw [card_range, card_range] at hcard
  exact (Nat.add_one_mul _ _).le.trans
    ((Nat.add_le_add_left ((Nat.le_mul_of_pos_left _ zero_lt_two).trans hcard) _).trans
      hraw.low_le)

private theorem promoteRootSlab_bridge1 {V low u₁ : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uVals : ℕ → ℕ} {mem : ℕ → ℕ}
    (hraw_m : PoolRawTailRep V e low
      (fun u o => (if u = u₁ then o < 2 * e.slabSize else activeBase u o) ∧
        ¬(u = u₁ ∧ o < e.slabSize))
      (fun u o => if u = u₁ then uVals o else tValsBase u o) mem) :
    PoolRawTailRep V e low
      (fun u o => if u = u₁ then e.slabSize ≤ o ∧ o < 2 * e.slabSize else activeBase u o)
      (fun u o => if u = u₁ then uVals (e.slabSize + (o - e.slabSize)) else tValsBase u o) mem :=
  hraw_m.relabel le_rfl
    (fun u o => by
      by_cases hu : u = u₁
      · simp only [hu, ↓reduceIte, true_and]
        omega
      · simp only [hu, ↓reduceIte, false_and, not_false_eq_true, and_true])
    fun u o hao => by
      split_ifs at hao ⊢
      · exact congrArg uVals (Nat.add_sub_of_le hao.1).symm
      · rfl

/-- `Memory.FramedTriple` specification for `promoteRootSlabGenProg`
(`cost ≤ 46 * slabSize + 22`). -/
theorem promoteRootSlab_framedTriple {w totalBits V u₁ q_b : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uVals : ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hqK : (q_b + 1) * e.slabSize ≤ e.tableCap1)
    (hraw : PoolRawTailRep V e (readDirField e s.mem dirSUsedIdx * e.slabSize)
      (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o)
      (fun u o => if u = u₁ then uVals o else tValsBase u o) s.mem) :
    let sNew := readDirField e s.mem dirSUsedIdx
    Memory.FramedTriple w s (promoteRootSlabGenProg (e, (u₁, q_b))) (46 * e.slabSize + 22)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem dirSUsedIdx = sNew + 1 ∧
      readDirField e t.mem dirTUsedIdx + e.slabSize = readDirField e s.mem dirTUsedIdx ∧
      readDirField e t.mem (dirSlabCntIdx u₁) = q_b + 1 ∧
      readDirField e t.mem (dirRootSlabIdx e u₁ q_b) = sNew ∧
      readDirField e t.mem (dirSlabOwnerRootIdx e sNew) = u₁ ∧
      readDirField e t.mem (dirSlabOwnerOrdIdx e sNew) = q_b ∧
      (∀ fidx, fidx ≠ dirSUsedIdx → fidx ≠ dirTUsedIdx → fidx ≠ dirSlabCntIdx u₁ →
        fidx ≠ dirRootSlabIdx e u₁ q_b → fidx ≠ dirSlabOwnerRootIdx e sNew →
        fidx ≠ dirSlabOwnerOrdIdx e sNew → fidx < dirRootTailPosOff e →
        readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < sNew * e.slabSize, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off < e.slabSize, readPoolSlot e t.mem (sNew * e.slabSize + off) = uVals off) ∧
      PoolRawTailRep V e ((sNew + 1) * e.slabSize)
        (fun u o => if u = u₁ then o < e.slabSize else activeBase u o)
        (fun u o => if u = u₁ then uVals (e.slabSize + o) else tValsBase u o) t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  intro sNew
  have hu : u₁ < e.numRoots :=
    (hraw.active_bounds u₁ 0 ((ite_eq_left rfl).mpr (Nat.mul_pos zero_lt_two hv.hslab))).1
  have hsK := promote_sNew_slab_le hraw
  dsimp only [promoteRootSlabGenProg]
  rw [show (46 * e.slabSize + 22 : ℕ) = 2 + (36 * e.slabSize + (10 * e.slabSize + 20)) from by
    omega]
  refine framed_readDir (idx := dirSUsedIdx) hv hfr (dir_basic_lt e).1 ?_
  refine ((promoteMoveLoop_framed (fuel := e.slabSize) hv hwf hfr hptr hraw
    fun _ hj => (ite_eq_left rfl).mpr (hj.trans_le (Nat.le_mul_of_pos_left _ zero_lt_two))).2.mono
    le_rfl fun _ _ ⟨hfr1, hwf1, hraw1, htu1, hdir1, hlow1, hslab1, hdis1⟩ => ?_).bind_same
  refine ((promoteShiftOrdLoop_framed (uValsNew := fun k => uVals (e.slabSize + k)) hv hwf1
    (hfr1 ▸ hfr) hptr hu le_rfl
    (promoteRootSlab_bridge1 (low := (sNew + 1) * e.slabSize)
      (Nat.add_one_mul sNew e.slabSize ▸ hraw1))).2.mono le_rfl
    fun _ _ ⟨hfr2, hwf2, hraw2, hdir2, hp2, hdis2⟩ => ?_).bind_same
  refine (promoteFinishHdr_framedTriple hv hwf2 (hfr2 ▸ hfr1 ▸ hfr) hptr hu hqK hsK).mono le_rfl
    fun _ t ⟨hfr3, hwf3, hs3, hq3, hrs3, hsr3, hso3, hd_oth3, hp3, hdis3⟩ => ?_
  have hs_mul := Nat.add_one_mul (readDirField e s.mem dirSUsedIdx) e.slabSize ▸ hsK
  obtain ⟨_, _, _, _, _, h01, h12, h23, h34, h45, h56⟩ := dir_hdr_bounds hv.hslab hu hqK hsK
  have hd_f {f} (hf : f = dirTUsedIdx ∨ dirRootTailPosOff e ≤ f) :=
    hd_oth3 f (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only [sNew]
  refine ⟨hfr3.trans (hfr2.trans hfr1), hwf3, hs3,
    by rw [hd_f (Or.inl rfl), hdir2 dirTUsedIdx (by wram_omega), htu1],
    hq3, hrs3, hsr3, hso3,
    fun f h1 h2 h3 h4 h5 h6 hf =>
      (hd_oth3 _ h1 h3 h4 h5 h6).trans ((hdir2 f hf).trans (hdir1 f hf h2)),
    fun p hp => (hp3 p (hp.trans_le ((Nat.le_add_right _ _).trans hs_mul))).trans
      ((hp2 p (hp.trans_le ((Nat.le_add_right _ _).trans hs_mul))).trans (hlow1 p hp)),
    fun off hoff => (hp3 _ ((Nat.add_lt_add_left hoff _).trans_le hs_mul)).trans
      ((hp2 _ ((Nat.add_lt_add_left hoff _).trans_le hs_mul)).trans
        (by simpa only [↓reduceIte] using hslab1 off hoff)),
    (hraw2.relabel le_rfl
      (fun u o => by
        dsimp only [shiftAct]
        split_ifs with hu
        · exact ⟨fun h => h.elim id fun ⟨h1, h2⟩ =>
            absurd (Nat.two_mul e.slabSize ▸ h1) (Nat.not_le_of_gt h2), Or.inl⟩
        · rfl)
      fun _ _ hao => by
        dsimp only [shiftVal]
        split_ifs at hao ⊢ <;> rfl).congr (hd_f (Or.inl rfl)) (fun _ hge _ => hd_f (Or.inr hge))
      (fun p _ hp => hp3 p hp),
    fun off width hd => by
      have := hv.hdir_val
      rw [hdis3 off width (by omega), hdis2 off width (by omega), hdis1 off width hd]⟩

private theorem promoteRootSlab_loops {w totalBits V u₁ : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uVals : ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hraw : PoolRawTailRep V e (readDirField e s.mem dirSUsedIdx * e.slabSize)
      (fun u o => if u = u₁ then o < 2 * e.slabSize else activeBase u o)
      (fun u o => if u = u₁ then uVals o else tValsBase u o) s.mem) :
    let sNew := readDirField e s.mem 0
    let s1 := (Memory.spec 0).clientState s (promoteMoveLoopProg ((e, (u₁, sNew)), e.slabSize))
    let s2 := (Memory.spec 0).clientState s1 (promoteShiftOrdLoopProg ((e, u₁), e.slabSize))
    u₁ < e.numRoots ∧ (sNew + 1) * e.slabSize ≤ e.poolCap ∧
    forRangeSafe promoteMoveStepGenProg PromoteMoveStepPre w (e, (u₁, sNew)) e.slabSize s ∧
    forRangeSafe promoteShiftOrdStepGenProg PromoteShiftOrdStepPre w (e, u₁) e.slabSize s1 ∧
    s2.frontier = s.frontier := by
  have hu : u₁ < e.numRoots :=
    (hraw.active_bounds u₁ 0 ((ite_eq_left rfl).mpr (Nat.mul_pos zero_lt_two hv.hslab))).1
  have hmv := promoteMoveLoop_framed (fuel := e.slabSize) hv hwf hfr hptr hraw
    fun _ hj => (ite_eq_left rfl).mpr (hj.trans_le (Nat.le_mul_of_pos_left _ zero_lt_two))
  obtain ⟨hmv_fr, hmv_wf, hmv_raw, _⟩ := hmv.2.post
  have hfr1 := (congrArg Memory.State.frontier (clientState_width w _ _)).symm.trans hmv_fr
  rw [clientState_width w, ← Nat.add_one_mul] at hmv_raw
  have hsh := promoteShiftOrdLoop_framed (uValsNew := fun k => uVals (e.slabSize + k))
    hv (clientState_width w _ _ ▸ hmv_wf) (hfr1 ▸ hfr) hptr hu le_rfl
    (promoteRootSlab_bridge1 hmv_raw)
  exact ⟨hu, promote_sNew_slab_le hraw, hmv.1, hsh.1,
    ((congrArg Memory.State.frontier (clientState_width w _ _)).symm.trans hsh.2.post.1).trans
      hfr1⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `promoteRootSlabGenProg`. -/
theorem realizes_promoteRootSlabGen :
    Realizes .exact promoteRootSlabGenProg WordEncoding.encode WordEncoding.encode
      PromoteRootSlabPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_promoteMoveLoop, realizes_promoteShiftOrdLoop,
    realizes_promoteFinishHdrGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, q_b⟩⟩
    obtain ⟨totalBits, V, _, _, _, hv, hfr, hptr, hqK, hraw⟩ := h
  · exact ⟨totalBits, V, hv, hfr, (dir_basic_lt e).1⟩
  · rw [clientState_readDirFieldGenProg, clientResult_readDirFieldGenProg]
    exact (promoteRootSlab_loops hv hmem hfr hptr hraw).2.2.1
  · rw [clientState_readDirFieldGenProg, clientResult_readDirFieldGenProg]
    exact (promoteRootSlab_loops hv hmem hfr hptr hraw).2.2.2.1
  · rw [clientState_readDirFieldGenProg, clientResult_readDirFieldGenProg]
    obtain ⟨hu, hsK, _, _, hfr2⟩ := promoteRootSlab_loops hv hmem hfr hptr hraw
    exact ⟨totalBits, V, hv, hfr2 ▸ hfr, hptr, hu, hqK, hsK⟩

/-! ## Section 6: Inline Non-Vacuity Witness -/

private def samplePromoteEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 100, numRoots := 1,
    tableCap1 := 2, poolCap := 2, slabSize := 1, ptrBits := 4, valBits := 4 }

private theorem samplePromote_raw2 {mem : ℕ → ℕ} {tv : ℕ → ℕ → ℕ}
    (hraw_1 : PoolRawTailRep 16 samplePromoteEnv 0
      (fun u o => (False ∨ (u = 0 ∧ o = 0)) ∨ (u = 0 ∧ o = 1)) tv mem)
    (htv0 : tv 0 0 = 5) (htv1 : tv 0 1 = 6) :
    PoolRawTailRep 16 samplePromoteEnv 0 (fun u o => if u = 0 then o < 2 else False)
      (fun u o => if u = 0 then 5 + o else 0) mem :=
  hraw_1.relabel le_rfl
    (fun u o => by
      split_ifs with hu
      · simp only [hu, true_and, false_or]
        omega
      · simp only [hu, false_and, or_self])
    fun u o hao => by
      split_ifs at hao ⊢ with hu
      exact (Nat.lt_succ_iff_lt_or_eq.mp hao).elim
        (fun h => hu.symm ▸ (Nat.lt_one_iff.mp h).symm ▸ htv0) (fun h => hu.symm ▸ h.symm ▸ htv1)

private example :
    ∃ (e : RootPoolEnv) (s0 : Memory.State),
      PromoteRootSlabPre 64 (e, (0, 0)) s0 ∧ Memory.WellFormed 64 s0 ∧
        let s1 := (Memory.spec 64).clientState s0 (promoteRootSlabGenProg (e, (0, 0)))
        s1.mem ≠ s0.mem ∧ s1.mem 4 = 77 ∧
        readDirField e s1.mem dirSUsedIdx = 1 ∧ readDirField e s1.mem dirTUsedIdx = 1 ∧
        readPoolSlot e s1.mem 0 = 5 := by
  let sEmpty : Memory.State := { mem := fun a => if a = 4 then 77 else 0, frontier := 5 }
  have hwf0 : Memory.WellFormed 64 sEmpty :=
    ⟨by decide, fun a => by by_cases h : a = 4 <;> simp only [sEmpty, h, ↓reduceIte] <;> decide⟩
  have hv0 : RootPoolEnvValid 64 108 16 samplePromoteEnv :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  have hfr0 : samplePromoteEnv.streamBase + packedWords 108 1 64 ≤ sEmpty.frontier := by decide
  have hptr0 : RootPoolPtrBounds samplePromoteEnv := ⟨by decide, by decide, by decide⟩
  have hd0 : readDirField samplePromoteEnv sEmpty.mem dirSUsedIdx = 0 := by decide
  have hd1 : readDirField samplePromoteEnv sEmpty.mem dirTUsedIdx = 0 := by decide
  have hraw0 : PoolRawTailRep 16 samplePromoteEnv 2 (fun _ _ => False) (fun _ _ => 0) sEmpty.mem :=
    ⟨by decide, fun _ _ h => h.elim, fun _ _ h => h.elim,
      fun t ht => absurd (hd1 ▸ ht) (Nat.not_lt_zero _)⟩
  have f0 := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 0) (val := 5)
    hv0 hwf0 hfr0 hptr0.tailDir_le hraw0 (by decide) (by decide) (by decide) id
  obtain ⟨hfr_0, hraw_0, htu_0, hdir_0, _⟩ := f0.post
  let s1 := (Memory.spec 64).clientState sEmpty
    (poolRawTailInsertGenProg (samplePromoteEnv, (0, (0, 5))))
  have hwf1 : Memory.WellFormed 64 s1 := (f0.wellFormed hwf0).post.2
  have f1 := poolRawTailInsert_framedTriple (u₁ := 0) (ord := 1) (val := 6)
    hv0 hwf1 (hfr_0 ▸ hfr0) hptr0.tailDir_le hraw_0 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hfr_1, hraw_1, htu_1, hdir_1, _⟩ := f1.post
  let s2 := (Memory.spec 64).clientState s1
    (poolRawTailInsertGenProg (samplePromoteEnv, (0, (1, 6))))
  have hwf2 : Memory.WellFormed 64 s2 := (f1.wellFormed hwf1).post.2
  have hfr2 : samplePromoteEnv.streamBase + packedWords 108 1 64 ≤ s2.frontier :=
    hfr_1 ▸ hfr_0 ▸ hfr0
  have hs2_su : readDirField samplePromoteEnv s2.mem dirSUsedIdx = 0 :=
    (hdir_1 dirSUsedIdx (by decide) Nat.zero_ne_one).trans
      ((hdir_0 dirSUsedIdx (by decide) Nat.zero_ne_one).trans hd0)
  have hraw2 : PoolRawTailRep 16 samplePromoteEnv
      (readDirField samplePromoteEnv s2.mem dirSUsedIdx * 1)
      (fun u o => if u = 0 then o < 2 else False)
      (fun u o => if u = 0 then 5 + o else 0) s2.mem := by
    rw [hs2_su, Nat.zero_mul]
    exact samplePromote_raw2 hraw_1 (by decide) (by decide)
  have fp := promoteRootSlab_framedTriple (u₁ := 0) (q_b := 0) hv0 hwf2 hfr2 hptr0 (by decide)
    hraw2
  obtain ⟨hfrP, _, hsP, htuP, _, _, _, _, _, _, hslotP, _, _⟩ := fp.post
  have hm4 : ((Memory.spec 64).clientState s2
      (promoteRootSlabGenProg (samplePromoteEnv, (0, 0)))).mem 4 = 77 := by
    rw [Memory.FramedTriple.mem_eq_of_frontier_eq fp hfrP 4 (by decide),
      Memory.FramedTriple.mem_eq_of_frontier_eq f1 hfr_1 4 (by decide),
      Memory.FramedTriple.mem_eq_of_frontier_eq f0 hfr_0 4 (by decide)]
    decide
  refine ⟨samplePromoteEnv, s2, ⟨108, 16, fun _ _ => False, fun _ _ => 0, fun o => 5 + o,
    hv0, hfr2, hptr0, by decide, hraw2⟩, hwf2, fun hm => ?_, hm4,
    hsP.trans (hs2_su ▸ rfl),
    Nat.add_right_cancel
      (htuP.trans (htu_1.trans (congrArg (· + 1) (htu_0.trans (congrArg (· + 1) hd1))))),
    by simpa only [hs2_su, Nat.zero_mul, Nat.zero_add] using hslotP 0 (by decide)⟩
  exact absurd (hs2_su.symm.trans ((congrArg (fun m => readDirField samplePromoteEnv m
    dirSUsedIdx) hm).symm.trans (hsP.trans (congrArg (· + 1) hs2_su)))) (by decide)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
