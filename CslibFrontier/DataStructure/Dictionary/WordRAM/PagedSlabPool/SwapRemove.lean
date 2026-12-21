/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.Basic
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.PagedSlabPool.View
import CslibFrontier.Tactic.StrideOmega

/-!
# Paged Slab Pool: Swap-Remove and Tail-Page Reclamation

This module defines `swapRemoveSlabProg`, its framed correctness-and-cost specification
(`framedTriple_swapRemoveSlabProg`, cost at most `6 * a.sc + 22`), and its uniform parameter-free
`Realizes .exact` certificate (`realizes_swapRemoveSlabProg`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.swapRemoveSlabProg`: removes slab `a.k`
  from class `a.cl` by relocating the last slab into slot `a.k` (when `a.k + 1 < cnt`) and
  reclaiming the tail page when `kLast % a.spp = 0`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.framedTriple_swapRemoveSlabProg`: framed
  correctness-and-cost specification preserving `SlabPoolRep`, `frontier`, and `WellFormed w` in
  cost at most `6 * a.sc + 22`.
* `Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool.realizes_swapRemoveSlabProg`: uniform
  parameter-free `Realizes .exact` certificate with zero local work.

## Implementation notes

The proof decomposes swap-removal into three phases linked by `SwapSlotUpdate` and `SwapCopyPost`:
1. Optional cell-by-cell relocation of the last slab (`framedTriple_copyCellLoop`,
   `framedTriple_swapRemoveSlabProg_copy`).
2. Decrementing `clsCount[a.cl]` and conditionally pushing an emptied tail page back to the
   freelist (`framedTriple_swapRemoveSlabProg_reclaim`, `framedTriple_swapRemoveSlabProg_tail`).
3. Reconstructing `SlabPoolRep` via `SlabPoolRep.congr_view` (`slabPoolRep_swapRemove_view`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-! ## `swapRemoveSlabProg` Definition -/

private def copyCellBody :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ → Memory.Prog Unit
  | (((((base, arenaOff), (cellBits, w)), srcBase), dstBase), j) => do
    let v ← readPackedGenProg (((base, arenaOff), (cellBits, w)), srcBase + j)
    writePackedGenProg ((((base, arenaOff), (cellBits, w)), dstBase + j), v)

/-- Remove slab `a.k` from class `a.cl` by copying the last slab into slot `a.k` (when
`a.k + 1 < cnt`) and reclaiming the tail page when it becomes empty. -/
def swapRemoveSlabProg (a : SlabRemoveArgs) : Memory.Prog (ℕ × ℕ) :=
  let c := a.cfg
  if a.cl < c.numClasses ∧ 0 < a.spp ∧ a.spp ≤ c.maxSlabsPerPage ∧
      a.sc ≤ c.pageCells / a.spp then do
    let cnt ← readPackedGenProg (((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl)
    if 0 < cnt ∧ a.k < cnt then do
      let kLast := cnt - 1
      let pLast := kLast / a.spp
      let sLast := kLast % a.spp
      if pLast < c.maxPages then do
        let pgLast ← readPackedGenProg
          (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + pLast)
        if pgLast < c.maxPages then do
          let ret ←
            if a.k < kLast then do
              let pDst := a.k / a.spp
              let sDst := a.k % a.spp
              if pDst < c.maxPages then do
                let pgDst ← readPackedGenProg
                  (((c.base, c.clsPageOff), (c.ptrBits, c.w)), a.cl * c.maxPages + pDst)
                if pgDst < c.maxPages then do
                  let lastOwn ← readPackedGenProg
                    (((c.base, c.ownerOff), (c.ownerBits, c.w)),
                      pgLast * c.maxSlabsPerPage + sLast)
                  writePackedGenProg
                    ((((c.base, c.ownerOff), (c.ownerBits, c.w)),
                      pgDst * c.maxSlabsPerPage + sDst), lastOwn)
                  Realization.forRangeProg copyCellBody
                    ((((c.base, c.arenaOff), (c.cellBits, c.w)),
                      pgLast * c.pageCells + sLast * a.sc),
                      pgDst * c.pageCells + sDst * a.sc) a.sc
                  pure (1, lastOwn)
                else pure (0, 0)
              else pure (0, 0)
            else pure (0, 0)
          writePackedGenProg ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), a.cl), kLast)
          if sLast = 0 then
            poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w, pgLast⟩
          else pure ()
          pure ret
        else pure (0, 0)
      else pure (0, 0)
    else pure (0, 0)
  else pure (0, 0)

/-! ## Cell-Copy Loop and Swap-Remove Invariant Helpers -/

section SwapRemoveHelpers

variable {w : ℕ} {c : SlabPoolConfig} {g : ℕ → ℕ × ℕ} {sl : ℕ → List SlabEntry}

/-- Expected return pair of `swapRemoveSlabProg`: `(1, lastOwner)` when relocating,
otherwise `(0, 0)`. -/
private def swapRemoveRet (sl : ℕ → List SlabEntry) (cl k : ℕ) : ℕ × ℕ :=
  if h : k + 1 < (sl cl).length then
    (1, ((sl cl)[(sl cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos)).owner)
  else (0, 0)

/-- View-level agreement of owner/arena maps `(ow', ar')` after relocating the last slab of class
`cl` into slot `k` (when `k + 1 < (sl cl).length`) while preserving all other surviving slots. -/
private structure SwapSlotUpdate (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ) (sl : ℕ → List SlabEntry)
    (v : SlabView) (cl k : ℕ) (ow' ar' : ℕ → ℕ) : Prop where
  reloc_owner : k + 1 < (sl cl).length →
    ow' (v.cp (cl * c.maxPages + k / (g cl).1) * c.maxSlabsPerPage + k % (g cl).1) =
      v.ow (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) * c.maxSlabsPerPage +
        ((sl cl).length - 1) % (g cl).1)
  reloc_cell : k + 1 < (sl cl).length → ∀ j < (g cl).2,
    ar' (v.cp (cl * c.maxPages + k / (g cl).1) * c.pageCells + k % (g cl).1 * (g cl).2 + j) =
      v.ar (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) * c.pageCells +
        ((sl cl).length - 1) % (g cl).1 * (g cl).2 + j)
  owner_keep : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length, (cl' ≠ cl ∨ k' ≠ k) →
    ow' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1) =
      v.ow (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.maxSlabsPerPage + k' % (g cl').1)
  cell_keep : ∀ cl' < c.numClasses, ∀ k' < (sl cl').length, (cl' ≠ cl ∨ k' ≠ k) →
    ∀ j < (g cl').2,
    ar' (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
        k' % (g cl').1 * (g cl').2 + j) =
      v.ar (v.cp (cl' * c.maxPages + k' / (g cl').1) * c.pageCells +
        k' % (g cl').1 * (g cl').2 + j)

/-- Intermediate state established after the optional relocation branch of `swapRemoveSlabProg`. -/
private structure SwapCopyPost (w : ℕ) (c : SlabPoolConfig) (g : ℕ → ℕ × ℕ)
    (sl : ℕ → List SlabEntry) (v : SlabView) (s : Memory.State) (cl k : ℕ)
    (ret : ℕ × ℕ) (s' : Memory.State) : Prop where
  ret_eq : ret = swapRemoveRet sl cl k
  frontier_eq : s'.frontier = s.frontier
  wf : Memory.WellFormed w s'
  ex_maps : ∃ ow' ar', SlabView.Matches c { v with ow := ow', ar := ar' } s'.mem ∧
    SwapSlotUpdate c g sl v cl k ow' ar'

private theorem framedTriple_copyCellBody {v : SlabView} {srcBase dstBase j : ℕ}
    {s : Memory.State} (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hv : SlabView.Matches c v s.mem) (hsrc : srcBase + j < c.maxPages * c.pageCells)
    (hdst : dstBase + j < c.maxPages * c.pageCells) :
    Memory.FramedTriple w s
      (copyCellBody (((((c.base, c.arenaOff), (c.cellBits, c.w)), srcBase), dstBase), j))
      6 c.footprint fun () s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        SlabView.Matches c { v with ar := Function.update v.ar (dstBase + j) (v.ar (srcBase + j)) }
          s'.mem := by
  dsimp only [copyCellBody]
  have hr := framedTriple_slabRead .arena henv hall hsrc
  obtain ⟨_, s', -, -, hwr, -, hfr, hwf', hv'⟩ := (framedTriple_slabWrite .arena henv hwf hall hv
    hdst (hv.ar_eq _ hsrc ▸ readPacked_lt _ _ _ _ _)).exists_eq
  dsimp only [SlabSlot.off, SlabSlot.bits] at hr hwr
  framed_triple [hv.ar_eq _ hsrc]

private theorem framedTriple_copyCellLoop {v : SlabView} {srcBase dstBase sc : ℕ}
    {s : Memory.State} (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s) (hall : c.Allocated s)
    (hv : SlabView.Matches c v s.mem)
    (hsrc_lt : ∀ j < sc, srcBase + j < c.maxPages * c.pageCells)
    (hdst_lt : ∀ j < sc, dstBase + j < c.maxPages * c.pageCells)
    (hdisj : ∀ j₁ < sc, ∀ j₂ < sc, srcBase + j₁ ≠ dstBase + j₂) :
    Memory.FramedTriple w s (Realization.forRangeProg copyCellBody
      ((((c.base, c.arenaOff), (c.cellBits, c.w)), srcBase), dstBase) sc)
      (6 * sc) c.footprint fun () s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ ∃ ar',
          SlabView.Matches c { v with ar := ar' } s'.mem ∧
          (∀ idx < c.maxPages * c.pageCells, (∀ j < sc, idx ≠ dstBase + j) → ar' idx = v.ar idx) ∧
          (∀ j < sc, ar' (dstBase + j) = v.ar (srcBase + j)) := by
  refine Realization.forRangeProg_framed_triple
    (fun i t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧ ∃ ar',
      SlabView.Matches c { v with ar := ar' } t.mem ∧
      (∀ idx < c.maxPages * c.pageCells, (∀ j' < i, idx ≠ dstBase + j') → ar' idx = v.ar idx) ∧
      (∀ j' < i, ar' (dstBase + j') = v.ar (srcBase + j')))
    ⟨rfl, hwf, v.ar, hv, fun _ _ _ => rfl, fun _ h => nomatch h⟩
    (fun j hj t ⟨hfr_t, hwf_t, ar', hvt, hkeep, hcopy⟩ _ =>
      (framedTriple_copyCellBody henv hwf_t (hall.mono (by rw [hfr_t])) hvt (hsrc_lt j hj)
        (hdst_lt j hj)).mono le_rfl fun () t' ⟨hfr', hwf', hv'⟩ =>
        ⟨hfr'.trans hfr_t, hwf', _, hv', fun idx hidx hne => ?_, fun j' hj' => ?_⟩)
    fun _ h _ => h
  · exact (Function.update_of_ne (hne j (Nat.lt_succ_self j)) _ _).trans
      (hkeep idx hidx fun j' hj' => hne j' (Nat.lt_succ_of_lt hj'))
  · by_cases hji : j' = j
    · subst hji
      rw [Function.update_self]
      exact hkeep _ (hsrc_lt j' hj) fun k hk => hdisj j' hj k (hk.trans hj)
    · rw [Function.update_of_ne (by omega)]
      exact hcopy j' (by omega)

private theorem slabPoolRep_swapRemove_act_zero {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hs0 : ((sl cl).length - 1) % (g cl).1 = 0)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p)) :
    activePagesView c
        (fun cl' => classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length (g cl').1)
        v.cp =
      (activePages c g sl m).erase (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)) := by
  have hpred := classPages_pred (hgeom.spp_pos cl hcl) (Nat.zero_lt_of_lt hk)
  have hpLast_eq := div_eq_classPages_of_mod_eq_zero (hgeom.spp_pos cl hcl) hs0
  have hp_iff {cl' p} : p < classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length
      (g cl').1 ↔ p < classPages (sl cl').length (g cl').1 ∧
      ¬(cl' = cl ∧ p = ((sl cl).length - 1) / (g cl).1) := by
    grind [Function.update_apply, swapRemove_length]
  ext pg
  simp only [activePages, activePagesView, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image]
  constructor
  · rintro ⟨cl', hcl', p, hp, rfl⟩
    obtain ⟨hp_old, hne⟩ := hp_iff.mp hp
    exact ⟨fun heq => hne (SlabView.cp_inj_of_rep hrep hcp_eq cl' hcl' cl hcl p hp_old _
        (div_lt_classPages (by omega)) heq),
      cl', hcl', p, hp_old, hcp_eq cl' hcl' p hp_old⟩
  · rintro ⟨hne, cl', hcl', p, hp, rfl⟩
    refine ⟨cl', hcl', p, hp_iff.mpr ⟨hp, fun ⟨hc, hp'⟩ => ?_⟩, (hcp_eq cl' hcl' p hp).symm⟩
    subst hc hp'
    exact hne (hcp_eq cl' hcl' _ hp)

private theorem slabPoolRep_swapRemove_pool {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g) (hv : SlabView.Matches c v m)
    (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    PoolInv c.maxPages
      (activePagesView c
        (fun cl' => classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length (g cl').1)
        v.cp)
      (if ((sl cl).length - 1) % (g cl).1 = 0 then
        v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) + 1 else v.fh)
      v.bp
      (if ((sl cl).length - 1) % (g cl).1 = 0 then
        Function.update v.fn (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)) v.fh
        else v.fn) := by
  have hcp_eq := SlabView.cp_eq_of_rep hrep hv
  have hpool_v := hrep.poolInv_view hv
  have hpred := classPages_pred (hgeom.spp_pos cl hcl) (Nat.zero_lt_of_lt hk)
  split_ifs with hs0
  · have hpg_mem : v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) ∈
        activePages c g sl m :=
      Finset.mem_biUnion.mpr ⟨cl, Finset.mem_range.mpr hcl,
        Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (div_lt_classPages (by omega)),
          hcp_eq cl hcl _ (div_lt_classPages (by omega))⟩⟩
    rw [slabPoolRep_swapRemove_act_zero hrep hgeom hcl hk hs0 hcp_eq]
    exact (hpool_v.free hpg_mem).2
  · rw [activePagesView_eq_activePages
      (fun cl' _ => by grind [Function.update_apply, swapRemove_length]) hcp_eq]
    exact hpool_v

private theorem slabPoolRep_swapRemove_slots {v : SlabView} {m : ℕ → ℕ} {cl k : ℕ}
    {ow' ar' : ℕ → ℕ} (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v m) (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hcp_eq : ∀ cl' < c.numClasses, ∀ p < classPages (sl cl').length (g cl').1,
      readPacked (c.base + c.clsPageOff) c.ptrBits c.w m (cl' * c.maxPages + p) =
      v.cp (cl' * c.maxPages + p))
    (hupd : SwapSlotUpdate c g sl v cl k ow' ar') :
    ∀ cl' < c.numClasses,
      ∀ (k' : ℕ) (hk' : k' < (Function.update sl cl (swapRemove (sl cl) k) cl').length),
        SlabSlotRep c ow' ar' (v.cp (cl' * c.maxPages + k' / (g cl').1)) (k' % (g cl').1) (g cl').2
          (Function.update sl cl (swapRemove (sl cl) k) cl')[k'] := by
  intro cl' hcl' k' hk'
  let sl' := Function.update sl cl (swapRemove (sl cl) k)
  let kSrc := if cl' = cl ∧ k' = k then (sl cl).length - 1 else k'
  have hk'_old : k' < (sl cl').length := by grind [Function.update_apply, swapRemove_length]
  have hkSrc : kSrc < (sl cl').length := by grind
  have hrel : cl' = cl ∧ k' = k → k' + 1 < (sl cl').length := by
    grind [Function.update_apply, swapRemove_length]
  have hslot := hrep.slot_rep cl' hcl' kSrc hkSrc
  have hcp := hcp_eq cl' hcl' _ (div_lt_classPages hkSrc)
  have hpg := hv.physPage_lt hrep hcl' hkSrc
  have hel : (sl' cl')[k'] = (sl cl')[kSrc] := by
    by_cases hc : cl' = cl
    · subst hc
      by_cases hkk : k' = k
      · subst hkk
        simpa [sl', kSrc] using swapRemove_getElem_self (hrel ⟨rfl, rfl⟩) (by simpa [sl'] using hk')
      · simpa [sl', kSrc, hkk] using swapRemove_getElem_ne (by simpa [sl'] using hk') hkk
    · simp [sl', kSrc, hc]
  rw [hel]
  refine ⟨hslot.owner_lt, hslot.cells_length, ?_, hslot.cell_lt, fun j hj => ?_⟩
  · rw [← hslot.owner_eq, hcp, hv.ow_eq _ (slab_owner_idx_lt hgeom hcl' hpg)]
    by_cases h : cl' = cl ∧ k' = k
    · rcases h with ⟨rfl, rfl⟩
      simpa [kSrc] using hupd.reloc_owner (hrel ⟨rfl, rfl⟩)
    · simpa [kSrc, h] using hupd.owner_keep cl' hcl' k' hk'_old (not_and_or.mp h)
  · rw [← hslot.cell_eq j hj, hcp,
      hv.ar_eq _ (slab_arena_idx_lt hgeom hcl' hpg (hslot.cells_length ▸ hj))]
    by_cases h : cl' = cl ∧ k' = k
    · rcases h with ⟨rfl, rfl⟩
      simpa [kSrc] using hupd.reloc_cell (hrel ⟨rfl, rfl⟩) j (hslot.cells_length ▸ hj)
    · simpa [kSrc, h] using hupd.cell_keep cl' hcl' k' hk'_old (not_and_or.mp h) j
        (hslot.cells_length ▸ hj)

private theorem slabPoolRep_swapRemove_view {v : SlabView} {m m' : ℕ → ℕ} {cl k : ℕ}
    {ow' ar' : ℕ → ℕ} (hrep : SlabPoolRep c g sl m) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v m) (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hupd : SwapSlotUpdate c g sl v cl k ow' ar')
    (hm' : SlabView.Matches c { v with
      fh := if ((sl cl).length - 1) % (g cl).1 = 0 then
        v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) + 1 else v.fh,
      fn := if ((sl cl).length - 1) % (g cl).1 = 0 then
        Function.update v.fn (v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)) v.fh
        else v.fn,
      cc := Function.update v.cc cl ((sl cl).length - 1),
      ow := ow',
      ar := ar' } m') :
    SlabPoolRep c g (Function.update sl cl (swapRemove (sl cl) k)) m' := by
  have hcp_eq := SlabView.cp_eq_of_rep hrep hv
  have hpred := classPages_pred (hgeom.spp_pos cl hcl) (Nat.zero_lt_of_lt hk)
  have hp_old {cl' p}
      (hp : p < classPages (Function.update sl cl (swapRemove (sl cl) k) cl').length (g cl').1) :
      p < classPages (sl cl').length (g cl').1 := by
    grind [Function.update_apply, swapRemove_length]
  exact SlabPoolRep.congr_view hgeom hm' (slabPoolRep_swapRemove_pool hrep hgeom hv hcl hk)
    (fun cl' hcl' => by grind [Function.update_apply, swapRemove_length, hv.cc_eq cl' hcl',
      hrep.clsCount_eq cl' hcl'])
    (fun c1 hc1 c2 hc2 p1 hp1 p2 hp2 =>
      SlabView.cp_inj_of_rep hrep hcp_eq c1 hc1 c2 hc2 p1 (hp_old hp1) p2 (hp_old hp2))
    (slabPoolRep_swapRemove_slots (v := v) hrep hgeom hv hcl hk hcp_eq hupd)

private theorem framedTriple_swapRemoveSlabProg_copy {v : SlabView} {cl k : ℕ}
    {s : Memory.State} (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s)
    (hall : c.Allocated s) (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v s.mem) (hcl : cl < c.numClasses) (hk : k < (sl cl).length) :
    Memory.FramedTriple w s (if k < (sl cl).length - 1 then do
        let pDst := k / (g cl).1
        let sDst := k % (g cl).1
        if pDst < c.maxPages then do
          let pgDst ← readPackedGenProg
            (((c.base, c.clsPageOff), (c.ptrBits, c.w)), cl * c.maxPages + pDst)
          if pgDst < c.maxPages then do
            let lastOwn ← readPackedGenProg
              (((c.base, c.ownerOff), (c.ownerBits, c.w)),
                v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) *
                  c.maxSlabsPerPage + ((sl cl).length - 1) % (g cl).1)
            writePackedGenProg
              ((((c.base, c.ownerOff), (c.ownerBits, c.w)),
                pgDst * c.maxSlabsPerPage + sDst), lastOwn)
            Realization.forRangeProg copyCellBody
              ((((c.base, c.arenaOff), (c.cellBits, c.w)),
                v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) * c.pageCells +
                  ((sl cl).length - 1) % (g cl).1 * (g cl).2),
                pgDst * c.pageCells + sDst * (g cl).2) (g cl).2
            pure (1, lastOwn)
          else pure (0, 0)
        else pure (0, 0)
      else pure (0, 0)) (6 * (g cl).2 + 8) c.footprint
      fun ret s' => SwapCopyPost w c g sl v s cl k ret s' := by
  let kLast := (sl cl).length - 1
  let pgLast := v.cp (cl * c.maxPages + kLast / (g cl).1)
  have hcp_inj := SlabView.cp_inj_of_rep hrep (SlabView.cp_eq_of_rep hrep hv)
  split_ifs with hlt
  · have hlt1 : k + 1 < (sl cl).length := by omega
    have hcp_dst := hrep.clsPage_idx_lt hcl hk
    have hpgDst_lt := hv.physPage_lt hrep hcl hk
    have hpgLast_lt : pgLast < c.maxPages := hv.physPage_lt hrep hcl (by omega)
    have hlast_ow_idx : pgLast * c.maxSlabsPerPage + kLast % (g cl).1 <
        c.maxPages * c.maxSlabsPerPage := slab_owner_idx_lt hgeom hcl hpgLast_lt
    have hr1 := framedTriple_slabRead .clsPage henv hall hcp_dst
    have hr2 := framedTriple_slabRead .owner henv hall hlast_ow_idx
    have hlast_own_eq : v.ow (pgLast * c.maxSlabsPerPage + kLast % (g cl).1) =
        (sl cl)[kLast].owner := by
      rw [← hv.ow_eq _ hlast_ow_idx]
      dsimp only [pgLast]
      rw [← hv.cp_eq _ (hrep.clsPage_idx_lt (k := kLast) hcl (by omega))]
      exact (hrep.slot_rep cl hcl kLast (by omega)).owner_eq
    obtain ⟨_, s₁, -, -, hw1, -, hfr₁, hwf₁, hv₁⟩ := (framedTriple_slabWrite .owner henv hwf hall
      hv (slab_owner_idx_lt (k := k) hgeom hcl hpgDst_lt)
      (hv.ow_eq _ hlast_ow_idx ▸ readPacked_lt _ _ _ _ _)).exists_eq
    dsimp only [SlabSlot.upd] at hv₁
    obtain ⟨_, s₂, -, -, hcp, -, hfr₂, hwf₂, ar', hv₂, hkeep, hcopy⟩ := (framedTriple_copyCellLoop
      henv hwf₁ (hall.mono (by rw [hfr₁])) hv₁
      (fun _ hj => slab_arena_idx_lt (k := kLast) hgeom hcl hpgLast_lt hj)
      (fun _ hj => slab_arena_idx_lt (k := k) hgeom hcl hpgDst_lt hj)
      fun j₁ hj₁ j₂ hj₂ => slab_arena_slot_ne hgeom hcp_inj hcl hcl (by omega) hk hj₁ hj₂
        (Or.inl (Or.inr (by omega)))).exists_eq
    dsimp only [SlabSlot.off, SlabSlot.bits] at hr1 hr2 hw1
    framed_triple [hrep.page_idx_lt hcl hk, hv.cp_eq _ hcp_dst, hpgDst_lt, hv.ow_eq _ hlast_ow_idx]
    exact ⟨by simp [swapRemoveRet, hlt1, kLast, hlast_own_eq], hfr₂.trans hfr₁, hwf₂, _, ar', hv₂,
      fun _ => Function.update_self _ _ _, fun _ j hj => hcopy j hj,
      fun cl' hcl' k' hk' hne =>
        Function.update_of_ne (slab_owner_slot_ne hgeom hcp_inj hcl' hcl hk' hk hne) _ _,
      fun cl' hcl' k' hk' hne j hj =>
        hkeep _ (slab_arena_idx_lt hgeom hcl' (hv.physPage_lt hrep hcl' hk') hj) fun j' hj' =>
          slab_arena_slot_ne hgeom hcp_inj hcl' hcl hk' hk hj hj' (Or.inl hne)⟩
  · have hlt1 : ¬(k + 1 < (sl cl).length) := by omega
    exact (FramedTriple.pure (c := 0) ⟨by simp [swapRemoveRet, hlt1], rfl, hwf, v.ow, v.ar, hv,
      fun h => absurd h hlt1, fun h => absurd h hlt1, fun _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl⟩).mono (Nat.zero_le _) fun _ _ => id

private theorem framedTriple_swapRemoveSlabProg_reclaim {v : SlabView} {sLast pgLast : ℕ}
    {s : Memory.State} (henv : SlabPoolEnv w c) (hwf : Memory.WellFormed w s)
    (hall : c.Allocated s) (hv : SlabView.Matches c v s.mem) (hpg_lt : pgLast < c.maxPages)
    (hfh_lt : v.fh < 2 ^ c.ptrBits) :
    Memory.FramedTriple w s (if sLast = 0 then
        poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w, pgLast⟩
      else pure ()) 6 c.footprint fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ SlabView.Matches c { v with
          fh := if sLast = 0 then pgLast + 1 else v.fh,
          fn := if sLast = 0 then Function.update v.fn pgLast v.fh else v.fn } s'.mem := by
  have hw_c : 0 < c.w := henv.w_eq ▸ henv.w_pos
  split_ifs with hs0
  · refine (framedTriple_poolPushProg (R := c.region) 0 2 (by decide) henv.w_eq henv.w_pos
      henv.ptrBits_le henv.maxPages_lt hwf hall henv.disjoint (base := c.base)
      (fhOff := c.freeHeadOff) (nextOff := c.freeNextOff) rfl rfl hpg_lt
      (hv.fh_eq ▸ hfh_lt)).mono le_rfl fun _ s' ⟨hfr', hwf', hfh', hfn', hother⟩ => ?_
    have hslot (s0 : SlabSlot) (h0 : s0.reg ≠ 0) (h2 : s0.reg ≠ 2) {x} (hx : x < s0.len c) :=
      region_readPacked_of_mem_eq hw_c (hother s0.reg h0 h2) (s0.reg_eq c) hx
    exact ⟨hfr', hwf', hfh',
      (hother 1 (by decide) (by decide) _ le_rfl (Nat.lt_succ_self _)).trans hv.bp_eq,
      fun x hx => (hfn' x hx).trans (by grind [Function.update_apply, hv.fh_eq, hv.fn_eq x hx]),
      fun _ h => (hslot .clsCount (by decide) (by decide) h).trans (hv.cc_eq _ h),
      fun _ h => (hslot .clsPage (by decide) (by decide) h).trans (hv.cp_eq _ h),
      fun _ h => (hslot .owner (by decide) (by decide) h).trans (hv.ow_eq _ h),
      fun _ h => (hslot .arena (by decide) (by decide) h).trans (hv.ar_eq _ h)⟩
  · exact FramedTriple.pure ⟨rfl, hwf, hv⟩

private theorem framedTriple_swapRemoveSlabProg_tail {v : SlabView}
    {s s₁ : Memory.State} {cl k : ℕ} {ret : ℕ × ℕ} (henv : SlabPoolEnv w c)
    (hall₁ : c.Allocated s₁) (hrep : SlabPoolRep c g sl s.mem) (hgeom : GeomValid c g)
    (hv : SlabView.Matches c v s.mem) (hcl : cl < c.numClasses) (hk : k < (sl cl).length)
    (hpLast_lt : ((sl cl).length - 1) / (g cl).1 < c.maxPages)
    (hpgLast_lt : v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1) < c.maxPages)
    (hcopy : SwapCopyPost w c g sl v s cl k ret s₁) :
    Memory.FramedTriple w s₁ (writePackedGenProg
        ((((c.base, c.clsCountOff), (c.ptrBits, c.w)), cl), (sl cl).length - 1) >>= fun _ =>
      (if ((sl cl).length - 1) % (g cl).1 = 0 then
          poolPushProg ⟨c.base, c.freeHeadOff, c.freeNextOff, c.ptrBits, c.w,
            v.cp (cl * c.maxPages + ((sl cl).length - 1) / (g cl).1)⟩
        else pure ()) >>= fun _ => pure ret) (4 + (6 + 0)) c.footprint fun res s' =>
      (if h : k + 1 < (sl cl).length then
        res = (1, ((sl cl)[(sl cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
          Nat.one_pos)).owner)
      else res = (0, 0)) ∧
      SlabPoolRep c g (Function.update sl cl (swapRemove (sl cl) k)) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  obtain ⟨ow', ar', hv₁, hupd⟩ := hcopy.ex_maps
  have hkLast_lt_pb : (sl cl).length - 1 < 2 ^ c.ptrBits :=
    (((Nat.div_lt_iff_lt_mul (hgeom.spp_pos cl hcl)).mp hpLast_lt).trans_le
      (Nat.mul_le_mul_left _ (hgeom.spp_le cl hcl))).trans henv.maxSlabs_lt
  obtain ⟨_, s₂, -, -, hw1, -, hfr₂, hwf₂, hv₂⟩ :=
    (framedTriple_slabWrite .clsCount henv hcopy.wf hall₁ hv₁ hcl hkLast_lt_pb).exists_eq
  have hfh_lt : v.fh < 2 ^ c.ptrBits :=
    lt_of_le_of_lt (hv.fh_eq ▸ (PoolInv.freeHead_le hrep.poolInv).trans
      hrep.poolInv.bp_le) henv.maxPages_lt
  obtain ⟨_, s₃, -, -, hrec, -, hfr₃, hwf₃, hv₃⟩ :=
    (framedTriple_swapRemoveSlabProg_reclaim henv hwf₂ (hall₁.mono (by rw [hfr₂])) hv₂
      hpgLast_lt hfh_lt).exists_eq
  dsimp only [SlabSlot.off, SlabSlot.bits] at hw1
  framed_triple
  exact ⟨by split_ifs <;> simpa [swapRemoveRet, *] using hcopy.ret_eq,
    slabPoolRep_swapRemove_view hrep hgeom hv hcl hk hupd
      (by simpa [SlabSlot.upd] using hv₃), hfr₃.trans (hfr₂.trans hcopy.frontier_eq), hwf₃⟩

end SwapRemoveHelpers

/-! ## `FramedTriple` Specification and `Realizes .exact` Certificate -/

/-- Framed specification for `swapRemoveSlabProg`: removes slab `a.k` from class `a.cl` by
copying the last slab into slot `a.k` (when `a.k + 1 < (sl a.cl).length`) and reclaiming the tail
page when it becomes empty, preserves the frontier and `WellFormed w`, and runs in cost at most
`6 * a.sc + 22`. -/
theorem framedTriple_swapRemoveSlabProg {w : ℕ} {a : SlabRemoveArgs} {g : ℕ → ℕ × ℕ}
    {sl : ℕ → List SlabEntry} {s : Memory.State} (henv : SlabPoolEnv w a.cfg)
    (hwf : Memory.WellFormed w s) (hall : a.cfg.Allocated s) (hrep : SlabPoolRep a.cfg g sl s.mem)
    (hgeom : GeomValid a.cfg g) (hcl : a.cl < a.cfg.numClasses) (hspp : a.spp = (g a.cl).1)
    (hsc : a.sc = (g a.cl).2) (hk : a.k < (sl a.cl).length) :
    Memory.FramedTriple w s (swapRemoveSlabProg a) (6 * a.sc + 22) a.cfg.footprint fun res s' =>
      (if h : a.k + 1 < (sl a.cl).length then
        res = (1, ((sl a.cl)[(sl a.cl).length - 1]'(Nat.sub_lt (Nat.zero_lt_of_lt h)
          Nat.one_pos)).owner)
      else res = (0, 0)) ∧
      SlabPoolRep a.cfg g (Function.update sl a.cl (swapRemove (sl a.cl) a.k)) s'.mem ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  rcases a with ⟨c, cl, spp, sc, k⟩
  dsimp only at *
  subst hspp hsc
  let v := SlabView.ofMem c s.mem
  have hv := SlabView.ofMem_matches c s.mem
  have hkLast_lt : (sl cl).length - 1 < (sl cl).length := by omega
  have hpLast_lt := hrep.page_idx_lt hcl hkLast_lt
  have hcp_last := hrep.clsPage_idx_lt hcl hkLast_lt
  have hpgLast_lt := hv.physPage_lt hrep hcl hkLast_lt
  have hr1 := framedTriple_slabRead .clsCount henv hall hcl
  have hr2 := framedTriple_slabRead .clsPage henv hall hcp_last
  dsimp only [SlabSlot.off, SlabSlot.bits] at hr1 hr2
  refine (?_ : Memory.FramedTriple w s _ (2 + (2 + ((6 * (g cl).2 + 8) + (4 + (6 + 0)))))
    _ _).mono (by omega) fun _ _ h => h
  dsimp only [swapRemoveSlabProg]
  rw [ite_eq_left ⟨hcl, hgeom.spp_pos cl hcl, hgeom.spp_le cl hcl, hgeom.sc_le_div hcl⟩]
  framed_triple_step
  rw [hrep.clsCount_eq cl hcl, ite_eq_left ⟨Nat.zero_lt_of_lt hk, hk⟩, ite_eq_left hpLast_lt]
  framed_triple_step
  rw [hv.cp_eq _ hcp_last, ite_eq_left hpgLast_lt]
  simpa only [ite_bind, bind_assoc, pure_bind] using
    FramedTriple.call (framedTriple_swapRemoveSlabProg_copy henv hwf hall hrep hgeom hv hcl hk)
      Set.Subset.rfl fun _ _ hcopy _ =>
        framedTriple_swapRemoveSlabProg_tail henv (hall.mono (by rw [hcopy.frontier_eq])) hrep
          hgeom hv hcl hk hpLast_lt hpgLast_lt hcopy

private def copyCellBodySafe (w : ℕ)
    (q : (((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ)) (_s : Memory.State) : Prop :=
  let (((((base, arenaOff), (cellBits, cw)), srcBase), dstBase), j) := q
  ∃ N : ℕ, cw = w ∧ 0 < w ∧ cellBits ≤ w ∧ srcBase + j < N ∧ dstBase + j < N ∧
    Fits w (srcBase + j) ∧ Fits w (dstBase + j) ∧
    Fits w (base + arenaOff + packedWords N cellBits w)

private theorem realizes_copyCellBody :
    Realizes .exact copyCellBody WordEncoding.encode WordEncoding.encode
      copyCellBodySafe (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals rcases h with ⟨N, rfl, hw, hcb, hsrc, hdst, hsj, hdj, hfit⟩
  all_goals first
    | exact ⟨N, rfl, hw, hcb, hsrc, hfit⟩ | exact ⟨N, rfl, hw, hcb, hdst, hfit⟩
    | exact hsj | exact hdj

private theorem realizes_copyCellLoop :
    Realizes .exact (fun (env, sc) => Realization.forRangeProg copyCellBody env sc)
      WordEncoding.encode WordEncoding.encode
      (fun w (((((base, arenaOff), (cellBits, cw)), srcBase), dstBase), sc) _ =>
        ∃ N : ℕ, cw = w ∧ 0 < w ∧ cellBits ≤ w ∧
          (∀ j < sc, srcBase + j < N) ∧ (∀ j < sc, dstBase + j < N) ∧
          Fits w N ∧ Fits w (base + arenaOff + packedWords N cellBits w))
      (fun _ _ => 0) :=
  Realization.realizes_forRangeProg_stateless realizes_copyCellBody
    (fun _ _ => by
      dsimp only [copyCellBody, memoryCost, StateTransitionSpec.totalCost,
        StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
        readPackedGenProg, readPackedProg]
      simp [Memory.spec, Memory.charge])
    fun _ _ _ _ _ ⟨N, hcw, hw, hcb, hsrc, hdst, hN, hfit⟩ k hk _ =>
      ⟨N, hcw, hw, hcb, hsrc k hk, hdst k hk, (hsrc k hk).trans hN, (hdst k hk).trans hN, hfit⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `swapRemoveSlabProg`. -/
theorem realizes_swapRemoveSlabProg :
    Realizes .exact swapRemoveSlabProg slabRemoveArgsWords WordEncoding.encode
      (fun w a _ => SlabPoolEnv w a.cfg) (fun _ _ => 0) := by
  realize [realizes_poolPushProg, realizes_readPackedGen, realizes_writePackedGen,
    realizes_copyCellLoop]
  all_goals first
    | exact h.w_eq | exact h.w_pos | exact h.ptrBits_le
    | exact ⟨d.cfg.maxPages, h.maxPages_lt, by omega, h.freeNextEnd_fits⟩
    | exact h.fits.wordFits 0 rfl
    | exact h.slotSafe .clsCount (by assumption)
    | exact h.slotSafe .clsPage (by dsimp only [SlabSlot.len]; stride_omega)
    | exact h.slotSafe .owner (by dsimp only [SlabSlot.len]; stride_omega)
    | exact ⟨d.cfg.maxPages * d.cfg.pageCells, h.w_eq, h.w_pos, h.cellBits_le,
        fun _ hj => slab_arena_idx_lt_total (by omega) (by omega) (by omega) hj,
        fun _ hj => slab_arena_idx_lt_total (by omega) (by omega) (by omega) hj,
        h.arenaCap_fits, by simpa only [← h.w_eq, SlabPoolConfig.region] using h.fits 6⟩
    | stride_omega [h.maxPages_fits, h.maxSlabs_fits, h.clsPageCap_fits, h.arenaCap_fits]
    | (rcases Nat.eq_zero_or_pos d.sc with hsc | hsc
       · simp only [hsc, Nat.mul_zero, Nat.add_zero]
         stride_omega [h.arenaCap_fits]
       · exact (slab_arena_idx_lt_total (j := 0) (by omega) (by omega) (by omega) hsc).trans
           h.arenaCap_fits)

end Cslib.DataStructure.Dictionary.WordRAM.PagedSlabPool

end
