/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Promote
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.DemoteSwap
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.WramOmega

/-!
# Shared Root Value Pool: `(K - 1)`-Step Slab Demotion (`demoteAndPopSlabGenProg`)

Implements the collision-free slab-demotion stage of shared opposite-ends root-pool pop-back
([LiLiangYuZhou2024], Sections 5.2, 5.3, and 5.6, `arXiv:2310.20536v1`, built atop
`RootPool.DemoteSwap`), leaving the outer amortized `O(1)` pop-back dispatcher to follow-up
slices:
* Moves the top slab's `K - 1` prefix entries (`ord = K - 2` down to `0`) back into the shared
  raw tail via `forRangeProg` (`demoteFeedLoopProg`, `cost = 24 * (e.slabSize - 1)`) using `0`
  extra `valBits` slots.
* Exposes parameter-free (`¬ReadsWidth`) `demoteAndPopSlabGenProg` (`cost ≤ 36 * e.slabSize + 6`),
  which swaps `(u₁, qPrev)` to the top physical slab via `demoteSwapIfLtGenProg`, reads the popped
  last slot `vRet`, decrements `dirSlabCnt[u₁]` and `dirSUsed`, and feeds the remaining `K - 1`
  entries into the raw tail, certified by `demoteAndPopSlab_framedTriple` (`Memory.FramedTriple`)
  and `realizes_demoteAndPopSlabGen` (`Realizes .exact`).

## Main definitions

* `demoteAndPopSlabGenProg`, `DemoteAndPopSlabPre`: parameter-free (`¬ReadsWidth`) slab-demotion
  and top-element pop program and admissibility domain.

## Main results

* `demoteAndPopSlab_framedTriple`, `realizes_demoteAndPopSlabGen`: `Memory.FramedTriple`
  (`cost ≤ 36 * e.slabSize + 6`, preserving `t.frontier = s.frontier`, `RootPoolRep`, and disjoint
  bitstream slices) and `Realizes .exact` certificates for `demoteAndPopSlabGenProg`.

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

/-! ## Section 1: `(K - 1)`-Step Slab-to-Tail Feed Loop (`demoteFeedLoopProg`) -/

private theorem slab_slot_lt {s K off B : ℕ} (hsK : (s + 1) * K ≤ B) (hoff : off < K) :
    s * K + off < B :=
  (Nat.add_lt_add_left hoff _).trans_le (Nat.add_one_mul s K ▸ hsK)

private def wSlab : Wire RootPoolEnv.slabSize :=
  ⟨fun _ => 7, fun e _ => (encRootPoolEnv_coord_7 e).symm⟩

private theorem wireBindSubConst {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {a : ε → ℕ} (wa : Wire a) (c : ℕ) {q : ε × ℕ → Memory.Prog α}
    {safeQ : ℕ → ε × ℕ → Memory.State → Prop}
    (hQ : Realizes .exact q WordEncoding.encode WordEncoding.encode safeQ (fun _ _ => 0)) :
    Realizes .exact (fun e => q (e, a e - c)) WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w c ∧ c ≤ a e ∧ Fits w (a e) ∧ safeQ w (e, a e - c) s) (fun _ _ => 0) := by
  exact ((Wire.bindConst c ((Wire.pureSub wa.liftFst Wire.snd).bind₀_of_run
      ((Wire.fst.liftFst.prod Wire.snd).realizes hQ) (fun p _ => a p.1 - p.2) (fun _ s => s)
      (fun _ _ => rfl) (fun _ _ => rfl))).congr fun _ => rfl).consequence
    (fun _ _ _ _ _ ⟨hc, hle, ha, hq⟩ => ⟨hc, ⟨hle, ha⟩, hq⟩) fun _ _ => le_rfl

private theorem realizes_readSlabSlot :
    Realizes .exact (fun ((e, sTop), ord) =>
        readPoolSlotGenProg (e, sTop * e.slabSize + ord))
      WordEncoding.encode WordEncoding.encode
      (fun w ((e, sTop), ord) s =>
        Fits w sTop ∧ Fits w e.slabSize ∧ Fits w (sTop * e.slabSize + ord) ∧
        ReadPoolSlotPre w (e, sTop * e.slabSize + ord) s)
      (fun _ _ => 0) := by
  exact (((Wire.pureMulAdd Wire.snd.liftFst (wSlab.comp Wire.fst.liftFst) Wire.snd).bind₀_of_run
      ((Wire.fst.liftFst.liftFst.prod Wire.snd).realizes realizes_readPoolSlotGen)
      (fun x _ => x.1.2 * x.1.1.slabSize + x.2) (fun _ s => s) (fun _ _ => rfl)
      (fun _ _ => rfl)).congr fun ⟨⟨_, _⟩, _⟩ => rfl).consequence
    (fun _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩) fun _ _ => le_rfl

private def demoteFeedStepGenProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((e, (u₁, sTop)), m) => do
    let ord ← pure (e.slabSize - 2 - m)
    let v ← readPoolSlotGenProg (e, sTop * e.slabSize + ord)
    poolRawTailInsertGenProg (e, (u₁, (ord, v)))

private def DemoteFeedStepPre (w : ℕ) : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, (u₁, sTop)), m), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      tailDirCap e ≤ 2 ^ e.ptrBits ∧
      u₁ < e.numRoots ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      m + 1 < e.slabSize ∧
      readPoolSlot e s.mem (sTop * e.slabSize + (e.slabSize - 2 - m)) < V ∧
      readDirField e s.mem dirTUsedIdx < e.poolCap ∧
      readDirField e s.mem dirTUsedIdx + 1 < tailDirCap e

private theorem realizes_demoteFeedStepGen :
    Realizes .exact demoteFeedStepGenProg WordEncoding.encode WordEncoding.encode
      DemoteFeedStepPre (fun _ _ => 0) := by
  refine (((wireBindSubConst (wSlab.comp Wire.fst.liftFst) 2
        (Wire.pureSub Wire.snd Wire.snd.liftFst)).bind₀_of_run
      ((((Wire.fst.liftFst.liftFst.prod Wire.snd.liftSnd.liftFst.liftFst).prod Wire.snd).realizes
          realizes_readSlabSlot).bind₀
        ((Wire.fst.liftFst.liftFst.liftFst.prod (Wire.fst.liftSnd.liftFst.liftFst.liftFst.prod
          (Wire.snd.liftFst.prod Wire.snd))).realizes realizes_poolRawTailInsertGen))
      (fun x _ => x.1.1.slabSize - 2 - x.2) (fun _ s => s) (fun _ _ => rfl) (fun _ _ => rfl)).congr
      fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl).consequence
    (fun w ⟨⟨e, ⟨u₁, sTop⟩⟩, m⟩ s hwords _ h => ?_) fun _ _ => le_rfl
  obtain ⟨totalBits, V, hv, hfr, htd_ptr, hu, hsK, hm_lt, hv_lt, htu_pc, htu_td⟩ := h
  have hpc_w : e.poolCap < 2 ^ w :=
    (encRootPoolEnv_coord_6 e ▸ rootPool_coord_fit_left hwords 6 : wordWords e.poolCap 0 < 2 ^ w)
  have hK_w := ((Nat.le_mul_of_pos_left _ (Nat.succ_pos sTop)).trans hsK).trans_lt hpc_w
  have hord_K := (Nat.sub_le _ m).trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt hm_lt) Nat.two_pos)
  have hp_pc := slab_slot_lt hsK hord_K
  have hpost := (readPoolSlot_framedTriple hv hfr hp_pc).post
  dsimp only
  rw [← clientState_width w, ← clientResult_width w, hpost.2, hpost.1]
  exact ⟨⟨rootPool_two_lt_pow hv, (Nat.le_add_left 2 m).trans hm_lt, hK_w,
      Nat.le_sub_of_add_le hm_lt, (Nat.sub_le _ 2).trans_lt hK_w⟩,
    ⟨(Nat.le_mul_of_pos_right sTop hv.hslab).trans_lt
        ((Nat.le_add_right _ _).trans_lt (hp_pc.trans hpc_w)),
      hK_w, hp_pc.trans hpc_w, totalBits, V, hv, hfr, hp_pc⟩,
    totalBits, V, hv, hfr, htd_ptr, hu, hord_K.trans_le (Nat.le_mul_of_pos_left _ Nat.two_pos),
    hv_lt, htu_pc, htu_td⟩

private def demoteFeedLoopProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit :=
  fun (env, n) => forRangeProg demoteFeedStepGenProg env n

private theorem realizes_demoteFeedLoop :
    Realizes .exact demoteFeedLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe demoteFeedStepGenProg DemoteFeedStepPre w env n s)
      (fun _ _ => 0) := by
  exact realizes_forRangeProg realizes_demoteFeedStepGen fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ _ => by
    rw [demoteFeedStepGenProg, pure_bind, memoryCost_bind', memoryCost_readPoolSlotGenProg]
    exact (Nat.le_succ 1).trans (Nat.le_add_right 2 _)

private abbrev DemoteFeedInv (w V u₁ sTop : ℕ) (e : RootPoolEnv) (activeBase : ℕ → ℕ → Prop)
    (tValsBase : ℕ → ℕ → ℕ) (uVals : ℕ → ℕ) (s₀ : Memory.State) (k : ℕ) (t : Memory.State) :
    Prop :=
  t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
  PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - k))
    (fun u o => if u = u₁ then e.slabSize - 1 - k ≤ o ∧ o < e.slabSize - 1 else activeBase u o)
    (fun u o => if u = u₁ then uVals o else tValsBase u o) t.mem ∧
  readDirField e t.mem dirTUsedIdx = readDirField e s₀.mem dirTUsedIdx + k ∧
  (∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
    readDirField e t.mem f = readDirField e s₀.mem f) ∧
  (∀ p < sTop * e.slabSize + (e.slabSize - 1 - k),
    readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
  (∀ off width,
    (off + width ≤ e.dirBitOff ∨
      (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
      e.valPoolBitOff + poolValBits e ≤ off) →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem)

private theorem demote_ord_arith {K fuel k : ℕ} (hfuel : fuel ≤ K - 1) (hk : k < fuel) :
    (k + 1 < K ∧ K - 2 - k < K - 1 ∧ K - 2 - k < K ∧ K - 2 - k < 2 * K ∧
      K - 2 - k < K - 1 - k ∧ (K - 2 - k) + 1 = K - 1 - k ∧ K - 2 - k = K - 1 - (k + 1)) ∧
    ∀ o, ((K - 1 - k ≤ o ∧ o < K - 1) ∨ o = K - 2 - k) ↔
      (K - 1 - (k + 1) ≤ o ∧ o < K - 1) := by
  exact ⟨by omega, fun _ => by omega⟩

private theorem demoteFeedLoop_framed {w totalBits V u₁ sTop fuel : ℕ} {e : RootPoolEnv}
    {activeBase : ℕ → ℕ → Prop} {tValsBase : ℕ → ℕ → ℕ} {uVals : ℕ → ℕ}
    {s₀ : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf₀ : Memory.WellFormed w s₀) (hfr : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (htd_ptr : tailDirCap e ≤ 2 ^ e.ptrBits) (hu : u₁ < e.numRoots)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap) (hfuel_le : fuel ≤ e.slabSize - 1)
    (hraw₀ : PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1))
      (fun u o => if u = u₁ then False else activeBase u o)
      (fun u o => if u = u₁ then uVals o else tValsBase u o) s₀.mem)
    (hsl_vals : ∀ ord < e.slabSize - 1,
      readPoolSlot e s₀.mem (sTop * e.slabSize + ord) = uVals ord ∧ uVals ord < V) :
    forRangeSafe demoteFeedStepGenProg DemoteFeedStepPre w (e, (u₁, sTop)) fuel s₀ ∧
    Memory.FramedTriple w s₀ (demoteFeedLoopProg ((e, (u₁, sTop)), fuel)) (24 * fuel)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
      (fun () => DemoteFeedInv w V u₁ sTop e activeBase tValsBase uVals s₀ fuel) := by
  refine forRangeProg_framed (DemoteFeedInv w V u₁ sTop e activeBase tValsBase uVals s₀)
    ⟨rfl, hwf₀, hraw₀.relabel (Nat.sub_zero _).le
        (fun _ _ => by
          split_ifs <;> first | rfl | exact ⟨False.elim, fun ⟨h1, h2⟩ => not_lt_of_ge h1 h2⟩)
        (fun _ _ _ => rfl),
      (Nat.add_zero _).symm, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    (fun k hk t ⟨ht_fr, hwf_t, hraw_t, htu_t, hd_t, hp_t, hdis_t⟩ _ => ?_) fun _ h _ => h
  obtain ⟨⟨hk_lt, hord_k1, hord_K, hord_2K, hord_lt, hord_s, hord_next⟩, hord_iff⟩ :=
    demote_ord_arith hfuel_le hk
  have hv_eq := (hp_t _ (Nat.add_lt_add_left hord_lt _)).trans (hsl_vals _ hord_k1).1
  have hv_lt := hv_eq ▸ (hsl_vals _ hord_k1).2
  refine ⟨⟨totalBits, V, hv, ht_fr ▸ hfr, htd_ptr, hu, hsK, hk_lt, hv_lt,
    (Nat.lt_add_of_pos_left (Nat.add_pos_right _ (hord_s ▸ Nat.succ_pos _))).trans_le hraw_t.low_le,
    hraw_t.tUsed_lt⟩, ?_⟩
  rw [demoteFeedStepGenProg, pure_bind]
  refine (((readPoolSlot_framedTriple hv (ht_fr ▸ hfr) (slab_slot_lt hsK hord_K)).mono le_rfl
    fun _ _ ⟨hv0, ht0⟩ => ?_).bind (c₁ := 2) (c₂ := 22)).frame_mono (Set.empty_union _).subset
  rw [ht0, hv0]
  have hraw_k' : PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 2 - k) + 1) _ _ t.mem :=
    ((Nat.add_assoc _ _ 1).trans (congrArg (sTop * e.slabSize + ·) hord_s)).symm ▸ hraw_t
  refine ((poolRawTailInsert_framedTriple (lowBound := sTop * e.slabSize + (e.slabSize - 2 - k))
    hv hwf_t (ht_fr ▸ hfr) htd_ptr hraw_k' hu hord_2K hv_lt
    (fun h => Nat.not_lt.mpr ((ite_eq_left rfl).mp h).1 hord_lt)).wellFormed hwf_t).mono le_rfl
    fun _ t' ⟨⟨hfr', hraw', htu', hd', hp', hdis'⟩, hwf'⟩ => ?_
  refine ⟨hfr'.trans ht_fr, hwf', hraw'.relabel (congrArg (sTop * e.slabSize + ·) hord_next).symm.le
      (fun u o => by split_ifs with h <;> simp only [h, true_and, false_and, or_false, hord_iff])
      (fun u o _ => by
        simp only [Function.update_apply, apply_ite (fun f : ℕ → ℕ => f o), ↓reduceIte]
        split_ifs with h1 h2 <;> first | exact h2 ▸ hv_eq | rfl),
    htu'.trans (by rw [htu_t, Nat.add_assoc]),
    fun f h1 h2 => (hd' f h2 h1).trans (hd_t f h1 h2),
    fun p hp => (hp' p (hord_next.symm ▸ hp)).trans
      (hp_t p ((hord_next.symm ▸ hp).trans (Nat.add_lt_add_left hord_lt _))),
    fun off wd hd => (hdis' off wd hd).trans (hdis_t off wd hd)⟩

/-! ## Section 2: Slab Demotion & Top-Element Pop (`demoteAndPopSlabGenProg`) -/

/-- Parameter-free `Memory.Prog` demoting slab `(u₁, qPrev)` into `e.slabSize - 1` tail entries
and popping its last element (`vals u₁ (counts u₁ - 1)`). -/
def demoteAndPopSlabGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, qPrev)) => do
    let sTop ← demoteSwapIfLtGenProg (e, (u₁, qPrev))
    let vRet ← readPoolSlotGenProg (e, sTop * e.slabSize + (e.slabSize - 1))
    writeDirFieldGenProg (e, (2 + u₁, qPrev))
    writeDirFieldGenProg (e, (0, sTop))
    demoteFeedLoopProg ((e, (u₁, sTop)), e.slabSize - 1)
    pure vRet

/-- Admissibility domain for `demoteAndPopSlabGenProg` on full slab boundary
`counts u₁ = (qPrev + 1) * e.slabSize`. -/
@[expose] def DemoteAndPopSlabPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, qPrev)), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧
      qPrev + 1 = readDirField e s.mem (dirSlabCntIdx u₁) ∧
      counts u₁ = (qPrev + 1) * e.slabSize

private theorem demote_slab_dir_range {e : RootPoolEnv} (hs : 1 ≤ e.slabSize) {u : ℕ}
    (hu : u < e.numRoots) (j sb : ℕ) (hj : (j + 1) * e.slabSize ≤ e.tableCap1)
    (hsb : (sb + 1) * e.slabSize ≤ e.poolCap) :
    dirRootSlabOff e ≤ dirRootSlabIdx e u j ∧ dirRootSlabIdx e u j < dirRootTailPosOff e ∧
    dirRootSlabOff e ≤ dirSlabOwnerRootIdx e sb ∧ dirSlabOwnerRootIdx e sb < dirRootTailPosOff e ∧
    dirRootSlabOff e ≤ dirSlabOwnerOrdIdx e sb ∧ dirSlabOwnerOrdIdx e sb < dirRootTailPosOff e := by
  have hsbm : sb < maxPoolSlabs e := lt_div_max_succ (Nat.le_succ sb) hs hsb
  have hjm : j < maxRootSlabs e := lt_div_max_succ (Nat.le_succ j) hs hj
  wram_omega [slab_slot_lt (Nat.mul_le_mul_right (maxRootSlabs e) hu) hjm]

private theorem demote_hdr_dir_bounds {e : RootPoolEnv} {u : ℕ} (hu : u < e.numRoots) :
    dirSUsedIdx < dirRootSlabOff e ∧ dirTUsedIdx < dirRootSlabOff e ∧
      dirSlabCntIdx u < dirRootSlabOff e ∧ dirRootSlabOff e ≤ dirRootTailPosOff e := by
  wram_omega

private theorem demote_hdr_write_bounds {e : RootPoolEnv} {u₁ : ℕ} (qPrev sTop : ℕ)
    (hslab : 1 ≤ e.slabSize) (hu : u₁ < e.numRoots) (hptr : RootPoolPtrBounds e)
    (hq_bd : (qPrev + 1) * e.slabSize ≤ e.tableCap1) (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap) :
    dirSlabCntIdx u₁ < poolDirFields e ∧ dirSUsedIdx < poolDirFields e ∧
      qPrev < 2 ^ e.ptrBits ∧ sTop < 2 ^ e.ptrBits := by
  exact ⟨dir_slabCnt_lt_poolDirFields hu, by wram_omega,
    (lt_div_max_succ (Nat.le_succ qPrev) hslab hq_bd).trans_le hptr.maxRootSlabs_le,
    (lt_div_max_succ (Nat.le_succ sTop) hslab hsK).trans_le hptr.maxPoolSlabs_le⟩

private theorem demote_post_hdr_setup {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₂ mem₃ : ℕ → ℕ}
    (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hq_top : qPrev + 1 = readDirField e mem₀ (dirSlabCntIdx u₁))
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize)
    (hv_top : ∀ off < e.slabSize,
      readPoolSlot e mem₁ (sTop * e.slabSize + off) = vals u₁ (qPrev * e.slabSize + off))
    (hraw₁ : PoolRawTailRep V e ((sTop + 1) * e.slabSize)
      (fun u o => u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) *
        e.slabSize)
      (fun u o => vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₁)
    (hd₂_oth : ∀ f, f ≠ dirSlabCntIdx u₁ → readDirField e mem₂ f = readDirField e mem₁ f)
    (hd₃_oth : ∀ f, f ≠ dirSUsedIdx → readDirField e mem₃ f = readDirField e mem₂ f)
    (hp31 : ∀ p < e.poolCap, readPoolSlot e mem₃ p = readPoolSlot e mem₁ p) :
    PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1))
      (fun u o => if u = u₁ then False
        else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then vals u₁ (qPrev * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₃ ∧
    (∀ ord < e.slabSize - 1,
      readPoolSlot e mem₃ (sTop * e.slabSize + ord) = vals u₁ (qPrev * e.slabSize + ord) ∧
      vals u₁ (qPrev * e.slabSize + ord) < V) ∧
    readDirField e mem₃ dirTUsedIdx = readDirField e mem₁ dirTUsedIdx ∧
    (∀ f, f ≠ dirSUsedIdx → f ≠ dirSlabCntIdx u₁ →
      readDirField e mem₃ f = readDirField e mem₁ f) := by
  have hd31 f h1 h2 := (hd₃_oth f h1).trans (hd₂_oth f h2)
  have htu31 := hd31 dirTUsedIdx (by decide) (dir_slabCnt_lt_rtOff hu).1.symm
  obtain ⟨hsu_rs, _, hq_rs, hrs_rt⟩ := demote_hdr_dir_bounds hu
  have hraw3_pre := hraw₁.congr htu31
    (fun f hge _ => hd31 f (Nat.ne_of_gt (hsu_rs.trans_le (hrs_rt.trans hge)))
      (Nat.ne_of_gt (hq_rs.trans_le (hrs_rt.trans hge))))
    fun p _ hp => hp31 p hp
  refine ⟨hraw3_pre.relabel
      ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans (Nat.add_one_mul _ _).symm.le)
      (fun u o => by
        split_ifs with hu_eq
        · simp only [hu_eq, ← hq_top, hcnt0, Nat.sub_self, Nat.not_lt_zero, and_false]
        · rfl)
      (fun _ _ hao => if h : _ = u₁ then ((ite_eq_left h).mp hao).elim else (ite_eq_right h).symm),
    fun ord hord =>
      have hlt := hord.trans_le (Nat.sub_le _ 1)
      ⟨(hp31 _ (slab_slot_lt ((Nat.le_add_right _ _).trans hraw3_pre.low_le) hlt)).trans
        (hv_top ord hlt), (hrep.root_bounds u₁ hu).2.2.2 _ (slab_slot_lt hcnt0.symm.le hlt)⟩,
    htu31, hd31⟩

private theorem demote_raw4_of_feed {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₄ : ℕ → ℕ}
    (hslab : 1 ≤ e.slabSize) (hu : u₁ < e.numRoots) (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize)
    (hq4_u : readDirField e mem₄ (dirSlabCntIdx u₁) = qPrev)
    (hq4_other : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₄ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hraw4 : PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - (e.slabSize - 1)))
      (fun u o => if u = u₁ then e.slabSize - 1 - (e.slabSize - 1) ≤ o ∧ o < e.slabSize - 1
        else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then vals u₁ (qPrev * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₄) :
    let counts' := Function.update counts u₁ (counts u₁ - 1)
    PoolRawTailRep V e (sTop * e.slabSize)
      (fun u o =>
        u < e.numRoots ∧ o < counts' u - readDirField e mem₄ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => vals u (readDirField e mem₄ (dirSlabCntIdx u) * e.slabSize + o)) mem₄ := by
  exact hraw4.relabel (Nat.sub_self _ ▸ (Nat.add_zero _).symm.le)
    (fun u o => by
      rcases eq_or_ne u u₁ with rfl | hne
      · simp only [↓reduceIte, Function.update_self, Nat.sub_self, Nat.zero_le, true_and, hq4_u,
          hcnt0, Nat.add_one_mul, Nat.add_sub_assoc hslab, Nat.add_sub_cancel_left, hu]
      · simp only [hne, ↓reduceIte, Function.update_of_ne hne]
        exact and_congr_right fun hu' => by rw [hq4_other u hu' hne])
    fun u o hao => if h : u = u₁ then by rw [ite_eq_left h, h, hq4_u]
      else by rw [ite_eq_right h, hq4_other u hao.1 h]

private theorem demote_dir_eq_of_stages {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₃ mem₄ : ℕ → ℕ}
    (hslab : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize)
    (hsu0 : readDirField e mem₀ dirSUsedIdx = sTop + 1)
    (htu1 : readDirField e mem₁ dirTUsedIdx = readDirField e mem₀ dirTUsedIdx)
    (hq1_oth : ∀ u < e.numRoots,
      readDirField e mem₁ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hsu3 : readDirField e mem₃ dirSUsedIdx = sTop)
    (hq3_u : readDirField e mem₃ (dirSlabCntIdx u₁) = qPrev)
    (htu31 : readDirField e mem₃ dirTUsedIdx = readDirField e mem₁ dirTUsedIdx)
    (hd31 : ∀ f, f ≠ dirSUsedIdx → f ≠ dirSlabCntIdx u₁ →
      readDirField e mem₃ f = readDirField e mem₁ f)
    (htu4 : readDirField e mem₄ dirTUsedIdx = readDirField e mem₃ dirTUsedIdx + (e.slabSize - 1))
    (hd4_oth : ∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
      readDirField e mem₄ f = readDirField e mem₃ f) :
    readDirField e mem₄ dirSUsedIdx = sTop ∧
    readDirField e mem₄ (dirSlabCntIdx u₁) = qPrev ∧
    (∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₄ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) ∧
    (∀ f, dirRootSlabOff e ≤ f → f < dirRootTailPosOff e →
      readDirField e mem₄ f = readDirField e mem₁ f) ∧
    (∑ u ∈ range e.numRoots, Function.update counts u₁ (counts u₁ - 1) u) + 1 =
      ∑ u ∈ range e.numRoots, counts u ∧
    readDirField e mem₄ dirSUsedIdx * e.slabSize + readDirField e mem₄ dirTUsedIdx =
      ∑ u ∈ range e.numRoots, Function.update counts u₁ (counts u₁ - 1) u := by
  obtain ⟨hsu_rs, htu_rs, hq_rs, hrs_rt⟩ := demote_hdr_dir_bounds hu
  have hsu4 := (hd4_oth _ (by decide) (hsu_rs.trans_le hrs_rt)).trans hsu3
  have hpos : 1 ≤ counts u₁ :=
    hslab.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos qPrev)).trans hcnt0.symm.le)
  have hsum_upd : (∑ u ∈ range e.numRoots, Function.update counts u₁ (counts u₁ - 1) u) + 1 =
      ∑ u ∈ range e.numRoots, counts u :=
    Nat.add_right_cancel (m := counts u₁ - 1) <| (Nat.add_assoc _ 1 _).trans <|
      (congrArg (_ + ·) (Nat.add_comm 1 _ ▸ Nat.sub_add_cancel hpos)).trans <|
      Finset.sum_apply_update_add_of_mem (mem_range.mpr hu) (fun _ c => c) counts (counts u₁ - 1)
  refine ⟨hsu4, (hd4_oth _ (dir_slabCnt_lt_rtOff hu).1 (dir_slabCnt_lt_rtOff hu).2).trans hq3_u,
    fun u hu' hne => (hd4_oth _ (dir_slabCnt_lt_rtOff hu').1 (dir_slabCnt_lt_rtOff hu').2).trans
      ((hd31 _ (Nat.add_pos_left Nat.two_pos _).ne'
        (fun h => hne (Nat.add_left_cancel h))).trans (hq1_oth u hu')),
    fun f hlo hhi => (hd4_oth f (Nat.ne_of_gt (htu_rs.trans_le hlo)) hhi).trans
      (hd31 f (Nat.ne_of_gt (hsu_rs.trans_le hlo)) (Nat.ne_of_gt (hq_rs.trans_le hlo))),
    hsum_upd, Nat.add_right_cancel (m := 1) ?_⟩
  rw [hsu4, htu4, htu31, htu1, hsum_upd, ← hrep.st_eq, hsu0, Nat.add_one_mul, Nat.add_assoc,
    Nat.add_assoc, Nat.sub_add_cancel hslab, Nat.add_comm _ e.slabSize, ← Nat.add_assoc]

private theorem demote_slabs_of_stages {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₃ mem₄ : ℕ → ℕ}
    (hslab : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem₀)
    (hq_top : qPrev + 1 = readDirField e mem₀ (dirSlabCntIdx u₁))
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hsu4 : readDirField e mem₄ dirSUsedIdx = sTop)
    (hq4_u : readDirField e mem₄ (dirSlabCntIdx u₁) = qPrev)
    (hq4_oth : ∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₄ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hdir41 : ∀ f, dirRootSlabOff e ≤ f → f < dirRootTailPosOff e →
      readDirField e mem₄ f = readDirField e mem₁ f)
    (hslab_f1 : ∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      ¬(u = u₁ ∧ j = qPrev) →
      let sb := readDirField e mem₁ (dirRootSlabIdx e u j)
      sb < sTop ∧ readDirField e mem₁ (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e mem₁ (dirSlabOwnerOrdIdx e sb) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem₁ (sb * e.slabSize + off) = vals u (j * e.slabSize + off))
    (hslab_b1 : ∀ sb < sTop,
      let u := readDirField e mem₁ (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem₁ (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₀ (dirSlabCntIdx u) ∧
      ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e mem₁ (dirRootSlabIdx e u j) = sb)
    (hp31 : ∀ p < e.poolCap, readPoolSlot e mem₃ p = readPoolSlot e mem₁ p)
    (hp4_low : ∀ p < sTop * e.slabSize, readPoolSlot e mem₄ p = readPoolSlot e mem₃ p) :
    (∀ u < e.numRoots, ∀ j < readDirField e mem₄ (dirSlabCntIdx u),
      let sb := readDirField e mem₄ (dirRootSlabIdx e u j)
      sb < readDirField e mem₄ dirSUsedIdx ∧
      readDirField e mem₄ (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e mem₄ (dirSlabOwnerOrdIdx e sb) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem₄ (sb * e.slabSize + off) = vals u (j * e.slabSize + off)) ∧
    (∀ sb < readDirField e mem₄ dirSUsedIdx,
      let u := readDirField e mem₄ (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem₄ (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₄ (dirSlabCntIdx u) ∧
      readDirField e mem₄ (dirRootSlabIdx e u j) = sb) := by
  have hbd {u j sb} (hu' : u < e.numRoots) (hj : j < readDirField e mem₀ (dirSlabCntIdx u))
      (hsb : sb < sTop) :=
    demote_slab_dir_range hslab hu' j sb
      ((Nat.mul_le_mul_right _ hj).trans ((hrep.root_bounds u hu').2.1.trans
        (hrep.root_bounds u hu').1))
      ((Nat.mul_le_mul_right _ (Nat.lt_succ_of_lt hsb)).trans hsK)
  refine ⟨fun u hu' j hj => ?_, fun sb hsb => ?_⟩
  · have hj_old : j < readDirField e mem₀ (dirSlabCntIdx u) :=
      if hu_eq : u = u₁ then hu_eq.symm ▸ hq_top ▸ Nat.lt_succ_of_lt (hq4_u ▸ hu_eq ▸ hj)
      else hq4_oth u hu' hu_eq ▸ hj
    obtain ⟨hsb_lt, hsr1, hso1, hsl_v1⟩ := hslab_f1 u hu' j hj_old
      fun ⟨h1, h2⟩ => absurd (hq4_u ▸ h1 ▸ h2 ▸ hj) (lt_irrefl _)
    obtain ⟨a1, a2, b1, b2, c1, c2⟩ := hbd hu' hj_old hsb_lt
    simp only [hsu4, hdir41 _ a1 a2, hdir41 _ b1 b2, hdir41 _ c1 c2]
    exact ⟨hsb_lt, hsr1, hso1, fun off hoff =>
      (hp4_low _ (slab_slot_lt (Nat.mul_le_mul_right _ hsb_lt) hoff)).trans
        ((hp31 _ (slab_slot_lt ((Nat.mul_le_mul_right _ (Nat.lt_succ_of_lt hsb_lt)).trans hsK)
          hoff)).trans (hsl_v1 off hoff))⟩
  · obtain ⟨hu', hj', hne_rem, hrs1⟩ := hslab_b1 sb (hsu4 ▸ hsb)
    obtain ⟨a1, a2, b1, b2, c1, c2⟩ := hbd hu' hj' (hsu4 ▸ hsb)
    simp only [hdir41 _ b1 b2, hdir41 _ c1 c2, hdir41 _ a1 a2]
    exact ⟨hu', if hu_eq : readDirField e mem₁ (dirSlabOwnerRootIdx e sb) = u₁ then
        hu_eq.symm ▸ hq4_u.symm ▸ Nat.lt_of_le_of_ne
          (Nat.lt_add_one_iff.mp (hq_top.symm ▸ hu_eq ▸ hj')) fun h => hne_rem ⟨hu_eq, h⟩
      else hq4_oth _ hu' hu_eq ▸ hj', hrs1⟩

private theorem demote_rep_of_slab {V u₁ qPrev sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem₁ mem₃ mem₄ : ℕ → ℕ}
    (hslab : 1 ≤ e.slabSize) (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hq_top : qPrev + 1 = readDirField e mem₀ (dirSlabCntIdx u₁))
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize) (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hsu0 : readDirField e mem₀ dirSUsedIdx = sTop + 1)
    (htu1 : readDirField e mem₁ dirTUsedIdx = readDirField e mem₀ dirTUsedIdx)
    (hq1_oth : ∀ u < e.numRoots,
      readDirField e mem₁ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u))
    (hslab_f1 : ∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      ¬(u = u₁ ∧ j = qPrev) →
      let sb := readDirField e mem₁ (dirRootSlabIdx e u j)
      sb < sTop ∧ readDirField e mem₁ (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e mem₁ (dirSlabOwnerOrdIdx e sb) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem₁ (sb * e.slabSize + off) = vals u (j * e.slabSize + off))
    (hslab_b1 : ∀ sb < sTop,
      let u := readDirField e mem₁ (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem₁ (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₀ (dirSlabCntIdx u) ∧
      ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e mem₁ (dirRootSlabIdx e u j) = sb)
    (hsu3 : readDirField e mem₃ dirSUsedIdx = sTop)
    (hq3_u : readDirField e mem₃ (dirSlabCntIdx u₁) = qPrev)
    (hp31 : ∀ p < e.poolCap, readPoolSlot e mem₃ p = readPoolSlot e mem₁ p)
    (htu31 : readDirField e mem₃ dirTUsedIdx = readDirField e mem₁ dirTUsedIdx)
    (hd31 : ∀ f, f ≠ dirSUsedIdx → f ≠ dirSlabCntIdx u₁ →
      readDirField e mem₃ f = readDirField e mem₁ f)
    (htu4 : readDirField e mem₄ dirTUsedIdx = readDirField e mem₃ dirTUsedIdx + (e.slabSize - 1))
    (hd4_oth : ∀ f, f ≠ dirTUsedIdx → f < dirRootTailPosOff e →
      readDirField e mem₄ f = readDirField e mem₃ f)
    (hp4_low : ∀ p < sTop * e.slabSize, readPoolSlot e mem₄ p = readPoolSlot e mem₃ p)
    (hraw4 : PoolRawTailRep V e (sTop * e.slabSize + (e.slabSize - 1 - (e.slabSize - 1)))
      (fun u o => if u = u₁ then e.slabSize - 1 - (e.slabSize - 1) ≤ o ∧ o < e.slabSize - 1
        else u < e.numRoots ∧ o < counts u - readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize)
      (fun u o => if u = u₁ then vals u₁ (qPrev * e.slabSize + o)
        else vals u (readDirField e mem₀ (dirSlabCntIdx u) * e.slabSize + o)) mem₄) :
    let counts' := Function.update counts u₁ (counts u₁ - 1)
    RootPoolRep V e counts' vals mem₄ ∧
    readDirField e mem₄ (dirSlabCntIdx u₁) = qPrev ∧
    (∀ u < e.numRoots, u ≠ u₁ →
      readDirField e mem₄ (dirSlabCntIdx u) = readDirField e mem₀ (dirSlabCntIdx u)) := by
  obtain ⟨hsu4, hq4_u, hq4_oth, hdir41, hsum_upd, hst_eq4⟩ := demote_dir_eq_of_stages hslab hrep
    hu hcnt0 hsu0 htu1 hq1_oth hsu3 hq3_u htu31 hd31 htu4 hd4_oth
  obtain ⟨hslab_f4, hslab_b4⟩ := demote_slabs_of_stages hslab hrep hq_top hsK hsu4 hq4_u
    hq4_oth hdir41 hslab_f1 hslab_b1 hp31 hp4_low
  refine ⟨RootPoolRep.of_rawTail (lowBound := sTop * e.slabSize)
      ((Nat.le_add_right _ 1).trans (hsum_upd ▸ hrep.sum_le)) hst_eq4 (fun u hu' => ?_)
      hslab_f4 hslab_b4 (demote_raw4_of_feed hslab hu hcnt0 hq4_u hq4_oth hraw4), hq4_u, hq4_oth⟩
  rcases eq_or_ne u u₁ with rfl | hu_ne
  · obtain ⟨hc, _, _, hv_bd⟩ := hrep.root_bounds u hu'
    have hcnt1 : counts u - 1 = qPrev * e.slabSize + (e.slabSize - 1) :=
      hcnt0 ▸ Nat.add_one_mul qPrev e.slabSize ▸ Nat.add_sub_assoc hslab _
    rw [Function.update_self, hq4_u, hcnt1]
    exact ⟨(hcnt1 ▸ Nat.sub_le _ 1).trans hc, Nat.le_add_right _ _,
      (Nat.add_sub_cancel_left _ _).symm ▸
        (Nat.sub_lt hslab Nat.one_pos).trans_le (Nat.le_mul_of_pos_left _ Nat.two_pos),
      fun idx hidx => hv_bd idx (hidx.trans_le (hcnt1 ▸ Nat.sub_le _ 1))⟩
  · rw [Function.update_of_ne hu_ne, hq4_oth u hu' hu_ne]
    exact hrep.root_bounds u hu'

/-- `Memory.FramedTriple` specification for `demoteAndPopSlabGenProg`
(`cost ≤ 36 * e.slabSize + 6`), returning `vals u₁ (counts u₁ - 1)` and preserving `RootPoolRep`
for `Function.update counts u₁ (counts u₁ - 1)`. -/
theorem demoteAndPopSlab_framedTriple {w totalBits V u₁ qPrev : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_top : qPrev + 1 = readDirField e s.mem (dirSlabCntIdx u₁))
    (hcnt0 : counts u₁ = (qPrev + 1) * e.slabSize) :
    Memory.FramedTriple w s (demoteAndPopSlabGenProg (e, (u₁, qPrev))) (36 * e.slabSize + 6)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = vals u₁ (counts u₁ - 1) ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem (dirSlabCntIdx u₁) = qPrev ∧
      (∀ u < e.numRoots, u ≠ u₁ →
        readDirField e t.mem (dirSlabCntIdx u) = readDirField e s.mem (dirSlabCntIdx u)) ∧
      RootPoolRep V e (Function.update counts u₁ (counts u₁ - 1)) vals t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  have hslab := hv.hslab
  have hq_lt := Nat.lt_of_succ_le hq_top.le
  dsimp only [demoteAndPopSlabGenProg]
  rw [show 36 * e.slabSize + 6 =
    12 * e.slabSize + 20 + (2 + (4 + (4 + (24 * (e.slabSize - 1) + 0)))) from by omega]
  refine ((demoteSwapIfLt_framedTriple hv hwf hfr hptr hrep hu hq_lt).mono le_rfl
    fun _ t1 ⟨hr1, hfr1, hwf1, hsK, _, htu1, hq1, hv_top, hf1, hb1, hraw1, hd1⟩ => ?_).bind_same
  rw [hr1]
  refine ((readPoolSlot_framedTriple hv (hfr1 ▸ hfr)
    (slab_slot_lt hsK (Nat.sub_lt hslab Nat.one_pos))).mono le_rfl
    fun _ _ ⟨hvR, ht1'⟩ => ?_).bind.frame_mono (Set.empty_union _).subset
  rw [ht1', hvR]
  obtain ⟨hq_idx, hs_idx, hq_ptr, hsT_ptr⟩ := demote_hdr_write_bounds qPrev _ hslab hu hptr
    (hcnt0 ▸ (hrep.root_bounds u₁ hu).1) hsK
  refine ((writeDirField_framedTriple hv hwf1 (hfr1 ▸ hfr) hq_idx hq_ptr).wellFormed hwf1
    |>.mono le_rfl fun _ t2 ⟨⟨hfr2, hq2, hd2, hp2, hdis2⟩, hwf2⟩ => ?_).bind_same
  refine ((writeDirField_framedTriple hv hwf2 (hfr2 ▸ hfr1 ▸ hfr) hs_idx hsT_ptr).wellFormed hwf2
    |>.mono le_rfl fun _ t3 ⟨⟨hfr3, hsu3, hd3, hp3, hdis3⟩, hwf3⟩ => ?_).bind_same
  have hp31 p hp := (hp3 p hp).trans (hp2 p hp)
  obtain ⟨hraw3, hsl3, htu31, hd31⟩ :=
    demote_post_hdr_setup hrep hu hq_top hcnt0 hv_top hraw1 hd2 hd3 hp31
  refine ((demoteFeedLoop_framed hv hwf3 (hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr) hptr.tailDir_le hu hsK
    le_rfl hraw3 hsl3).2.mono le_rfl
    fun _ _ ⟨hfr4, hwf4, hraw4, htu4, hd4, hp4, hdis4⟩ => Memory.FramedTriple.pure ?_).bind_same
  have hsu0 := (Nat.sub_add_cancel (Nat.zero_lt_of_lt (hrep.slab_fwd u₁ hu qPrev hq_lt).1)).symm
  obtain ⟨hrep4, hq4_u, hq4_oth⟩ := demote_rep_of_slab hslab hrep hu hq_top hcnt0 hsK hsu0 htu1
    hq1 hf1 hb1 hsu3 ((hd3 _ (Nat.add_pos_left Nat.two_pos _).ne').trans hq2) hp31 htu31
    hd31 htu4 hd4 (fun p hp => hp4 p (Nat.sub_self _ ▸ Nat.add_zero _ ▸ hp)) hraw4
  refine ⟨(hv_top (e.slabSize - 1) (Nat.sub_lt hslab Nat.one_pos)).trans (congrArg (vals u₁)
      (by rw [hcnt0, Nat.add_one_mul, Nat.add_sub_assoc hslab])),
    hfr4.trans (hfr3.trans (hfr2.trans hfr1)), hwf4, hq4_u, hq4_oth, hrep4, fun off wd hd => ?_⟩
  have hdir := hd.elim Or.inl fun h => h.elim (fun ⟨h1, _⟩ => Or.inr h1) fun h2 =>
    Or.inr (hv.hdir_val.trans (le_trans (Nat.le_add_right _ _) h2))
  exact (hdis4 off wd hd).trans ((hdis3 off wd hdir).trans ((hdis2 off wd hdir).trans
    (hd1 off wd hd)))

/-- Uniform parameter-free `Realizes .exact` certificate for `demoteAndPopSlabGenProg`. -/
theorem realizes_demoteAndPopSlabGen :
    Realizes .exact demoteAndPopSlabGenProg WordEncoding.encode WordEncoding.encode
      DemoteAndPopSlabPre (fun _ _ => 0) := by
  let wE : Wire (fun p : ((((RootPoolEnv × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) => p.1.1.1.1) :=
    Wire.fst.liftFst.liftFst.liftFst
  let wU : Wire (fun p : ((((RootPoolEnv × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) => p.1.1.1.2.1) :=
    Wire.fst.liftSnd.liftFst.liftFst.liftFst
  let hWr1 := (Wire.addConst wU 2).bind₀_of_run
    ((wE.liftFst.prod (Wire.snd.prod Wire.snd.liftSnd.liftFst.liftFst.liftFst.liftFst)).realizes
      realizes_writeDirFieldGen) (fun p _ => p.1.1.1.2.1 + 2) (fun _ s => s)
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine (((Wire.id.realizes realizes_demoteSwapIfLtGen).bind₀
      (wireBindSubConst (wSlab.comp Wire.fst.liftFst) 1
        ((((Wire.fst.liftFst.liftFst.prod Wire.snd.liftFst).prod Wire.snd).realizes
            realizes_readSlabSlot).bind₀
          (hWr1.bind₀ (Wire.fst.realizes ((Wire.bindConst 0
            ((wE.liftFst.prod (Wire.snd.prod Wire.snd.liftFst.liftFst.liftFst)).realizes
              realizes_writeDirFieldGen)).bind₀ (Wire.fst.realizes
            ((((wE.prod (wU.prod Wire.snd.liftFst.liftFst)).prod Wire.snd.liftFst).realizes
              realizes_demoteFeedLoop).bind₀ Wire.snd.liftFst.pureWire)))))))).congr
      fun ⟨_, ⟨u₁, _⟩⟩ => by
        simp only [demoteAndPopSlabGenProg, Nat.add_comm u₁ 2]
        rfl).consequence
    (fun w ⟨e, ⟨u₁, qPrev⟩⟩ s hwords hmem h => ?_) fun _ _ => le_rfl
  obtain ⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, hq_top, hcnt0⟩ := h
  have hq_lt := Nat.lt_of_succ_le hq_top.le
  obtain ⟨hr1, hfr1, hwf1, hsK, _, _, _, hv_top, _, _, hraw1, _⟩ :=
    (demoteSwapIfLt_framedTriple hv hmem hfr hptr hrep hu hq_lt).post
  obtain ⟨hq_idx, hs_idx, hq_ptr, hsT_ptr⟩ := demote_hdr_write_bounds qPrev _ hv.hslab hu hptr
    (hcnt0 ▸ (hrep.root_bounds u₁ hu).1) hsK
  obtain ⟨⟨hfr2, _, hd2, hp2, _⟩, hwf2⟩ :=
    ((writeDirField_framedTriple hv hwf1 (hfr1 ▸ hfr) hq_idx hq_ptr).wellFormed hwf1).post
  obtain ⟨⟨hfr3, _, hd3, hp3, _⟩, hwf3⟩ :=
    ((writeDirField_framedTriple hv hwf2 (hfr2 ▸ hfr1 ▸ hfr) hs_idx hsT_ptr).wellFormed hwf2).post
  obtain ⟨hraw3, hsl3, _, _⟩ := demote_post_hdr_setup hrep hu hq_top hcnt0 hv_top hraw1
    hd2 hd3 fun p hp => (hp3 p hp).trans (hp2 p hp)
  have hfd := (demoteFeedLoop_framed hv hwf3 ((hfr3.trans (hfr2.trans hfr1)) ▸ hfr) hptr.tailDir_le
    hu hsK le_rfl hraw3 hsl3).1
  have hpc_w : e.poolCap < 2 ^ w :=
    (encRootPoolEnv_coord_6 e ▸ rootPool_coord_fit hwords 6 : wordWords e.poolCap 0 < 2 ^ w)
  have hK_w := ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hsK).trans_lt hpc_w
  have hp_pc := slab_slot_lt hsK (Nat.sub_lt hv.hslab Nat.one_pos)
  have hrp := (readPoolSlot_framedTriple hv (hfr1 ▸ hfr) hp_pc).post.2
  simp only [← clientState_width w, ← clientResult_width w, hr1, hrp, Nat.add_comm u₁ 2]
  exact ⟨⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, hq_lt⟩,
    Nat.one_lt_two.trans (rootPool_two_lt_pow hv), hv.hslab, hK_w,
    ⟨((Nat.lt_succ_self _).trans_le ((Nat.le_mul_of_pos_right _ hv.hslab).trans hsK)).trans hpc_w,
      hK_w, hp_pc.trans hpc_w, totalBits, V, hv, hfr1 ▸ hfr, hp_pc⟩,
    ⟨hq_idx.trans (rootPool_dirFields_lt_pow hv), totalBits, V, hv, hfr1 ▸ hfr, hq_idx, hq_ptr⟩,
    ⟨Nat.two_pow_pos w, totalBits, V, hv, (hfr2.trans hfr1) ▸ hfr, hs_idx, hsT_ptr⟩, hfd, trivial⟩

/-! ## Section 3: Inline Non-Vacuity Witness -/

private def sampleDemoteEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 140,
    numRoots := 1, tableCap1 := 4, poolCap := 4, slabSize := 2, ptrBits := 5, valBits := 4 }

private def sampleDemoteVals : ℕ → ℕ → ℕ
  | 0, 0 => 5
  | 0, 1 => 6
  | 0, 2 => 11
  | 0, 3 => 12
  | _, _ => 0

private def sampleDemoteMem (a : ℕ) : ℕ :=
  if a = 0 then 2 + (2 <<< 10) + (1 <<< 15) + (1 <<< 45)
  else if a = 2 then (11 <<< 12) + (12 <<< 16) + (5 <<< 20) + (6 <<< 24)
  else if a = 12 then 77
  else 0

private theorem sampleDemote_rep :
    RootPoolRep 16 sampleDemoteEnv (fun _ => 4) sampleDemoteVals sampleDemoteMem := by
  have hd0 : readDirField sampleDemoteEnv sampleDemoteMem dirSUsedIdx = 2 := by decide
  have hd1 : readDirField sampleDemoteEnv sampleDemoteMem dirTUsedIdx = 0 := by decide
  have hd2 : readDirField sampleDemoteEnv sampleDemoteMem (dirSlabCntIdx 0) = 2 := by decide
  refine ⟨by decide, hd0.symm ▸ hd1.symm ▸ (by decide : 2 * 2 + 0 = ∑ _ ∈ range 1, 4),
    fun u hu => ?_, fun u hu j hj => ?_, fun sb hsb => ?_,
    fun u hu _ ho => absurd (hd2 ▸ Nat.lt_one_iff.mp hu ▸ ho) (Nat.not_lt_zero _),
    fun _ ht => absurd (hd1 ▸ ht) (Nat.not_lt_zero _)⟩
  · obtain rfl := Nat.lt_one_iff.mp hu
    exact ⟨le_rfl, hd2.symm ▸ le_rfl, hd2.symm ▸ by decide, fun i hi => match i with
      | 0 | 1 | 2 | 3 => by decide
      | _ + 4 => absurd hi (Nat.not_lt.mpr (Nat.le_add_left 4 _))⟩
  · obtain rfl := Nat.lt_one_iff.mp hu
    exact match j with
    | 0 | 1 => ⟨by decide, by decide, by decide, fun off hoff => match off with
      | 0 | 1 => by decide
      | _ + 2 => absurd hoff (Nat.not_lt.mpr (Nat.le_add_left 2 _))⟩
    | _ + 2 => absurd (hd2 ▸ hj) (Nat.not_lt.mpr (Nat.le_add_left 2 _))
  · exact match sb with
    | 0 | 1 => ⟨by decide, by decide, by decide⟩
    | _ + 2 => absurd (hd0 ▸ hsb) (Nat.not_lt.mpr (Nat.le_add_left 2 _))

private example :
    ∃ (e : RootPoolEnv) (s1 : Memory.State),
      DemoteAndPopSlabPre 64 (e, (0, 1)) s1 ∧
      Memory.WellFormed 64 s1 ∧
      let r := (Memory.spec 64).clientResult s1 (demoteAndPopSlabGenProg (e, (0, 1)))
      let s2 := (Memory.spec 64).clientState s1 (demoteAndPopSlabGenProg (e, (0, 1)))
      r = 12 ∧ s2.mem ≠ s1.mem ∧ s2.mem 12 = 77 ∧
      readDirField e s2.mem (dirSlabCntIdx 0) = 1 ∧
      readDirField e s2.mem dirSUsedIdx = 1 ∧
      readDirField e s2.mem dirTUsedIdx = 1 ∧
      readPoolSlot e s2.mem 0 = 5 ∧ readPoolSlot e s2.mem 1 = 6 ∧
      readPoolSlot e s2.mem (poolSlotOf e s2.mem 0 2) = 11 := by
  let s1 : Memory.State := { mem := sampleDemoteMem, frontier := 10 }
  have hwf1 : Memory.WellFormed 64 s1 := ⟨by decide, fun a => by
    dsimp only [s1, sampleDemoteMem]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 156 16 sampleDemoteEnv :=
    ⟨rfl, Nat.le_succ 1, Nat.succ_le_succ (Nat.zero_le _), by decide, le_rfl, by decide,
      by decide, by decide, by decide, by decide⟩
  have hfr0 : sampleDemoteEnv.streamBase + packedWords 156 1 64 ≤ s1.frontier := by decide
  have hptr0 : RootPoolPtrBounds sampleDemoteEnv := ⟨by decide, by decide, by decide⟩
  have fDem := demoteAndPopSlab_framedTriple hv0 hwf1 hfr0 hptr0 sampleDemote_rep (u₁ := 0)
    (qPrev := 1) Nat.zero_lt_one (by decide) rfl
  obtain ⟨hr2, hfr2, _, hq2, _, hrep2, _⟩ := fDem.post
  let s2 := (Memory.spec 64).clientState s1 (demoteAndPopSlabGenProg (sampleDemoteEnv, (0, 1)))
  have hst2 := hrep2.st_eq
  rw [show sampleDemoteEnv.numRoots = 1 from rfl, range_one, sum_singleton, Function.update_self,
    show sampleDemoteEnv.slabSize = 2 from rfl] at hst2
  obtain ⟨hs_lt, _, _, hslab0⟩ := hrep2.slab_fwd 0 Nat.zero_lt_one 0 (hq2.symm ▸ Nat.zero_lt_one)
  have hsu2 : readDirField sampleDemoteEnv s2.mem dirSUsedIdx = 1 :=
    Nat.le_antisymm (Nat.lt_succ_iff.mp <| Nat.lt_of_not_ge fun h2 =>
      Nat.not_lt.mpr (Nat.le_trans (Nat.mul_le_mul_right 2 h2) (Nat.le_add_right _ _))
        (hst2.le.trans_lt (Nat.lt_succ_self 3))) (Nat.zero_lt_of_lt hs_lt)
  have htu2 : readDirField sampleDemoteEnv s2.mem dirTUsedIdx = 1 :=
    Nat.add_left_cancel (n := 2) ((congrArg (fun x => x * 2 + _) hsu2).symm.trans hst2)
  have hps0 : readDirField sampleDemoteEnv s2.mem (dirRootSlabIdx sampleDemoteEnv 0 0) = 0 :=
    Nat.lt_one_iff.mp (hsu2 ▸ hs_lt)
  rw [hps0] at hslab0
  obtain ⟨_, hslot2, _⟩ := poolSlotOf_spec hrep2 (u₁ := 0) (idx := 2) Nat.zero_lt_one
    ((Function.update_self 0 3 (fun _ : ℕ => 4)).symm ▸ Nat.lt_succ_self 2)
  refine ⟨sampleDemoteEnv, s1, ⟨156, 16, (fun _ => 4), sampleDemoteVals, hv0, hfr0, hptr0,
      sampleDemote_rep, Nat.zero_lt_one, by decide, rfl⟩, hwf1, hr2, fun hm => absurd
    ((congrArg (fun m => readDirField sampleDemoteEnv m (dirSlabCntIdx 0)) hm).symm.trans hq2)
    (by decide), (Memory.FramedTriple.mem_eq_of_frontier_eq fDem hfr2 12 (by decide)).trans rfl,
    hq2, hsu2, htu2, hslab0 0 Nat.zero_lt_two, hslab0 1 Nat.one_lt_two, hslot2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
