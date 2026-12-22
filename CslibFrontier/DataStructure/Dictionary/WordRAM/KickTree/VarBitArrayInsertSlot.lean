/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveStep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayInsertBase
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayInsertStep
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Tactic.StrideOmega

/-!
# Swap-Compacted Dynamic `VarBitArray` Slot Preparation and Slab Commit Contracts

Establishes `Memory.FramedTriple` specifications (over frame `vbaOwnedWords vp`) and
non-interference preservation invariants (`VBAModifiesOnly`, `VBAOtherViewsEq`, `PoolInv`) for
the two remaining stage subroutines of swap-compacted `VarBitArray` insertion defined in
`VarBitArrayInsertBase`:
* `vbaPrepareInsertSlotGenProg`: computes `newSlot := cnt % cap`, either incrementing the tail-page
  slot counter in `Aux1` and reading `vbaPageGOff` from `Aux2` (`newSlot ≠ 0`, `cost ≤ 8`), or
  allocating and linking a fresh `(newLocP, newGOff)` page pair (`newSlot = 0`, `cost ≤ 26`).
* `vbaCommitSlabGenProg`: writes the packed `(delimNew, dataNew, locSc)` slab to `SlotMeta` and
  records `(c, targetLocP, newSlot)` in `vbaScDir` (`cost ≤ 8`).

## Main definitions

* `VBAPrepareInsertZeroPost`: named postcondition fields for the fresh-page allocation branch
  (`prep.newSlot = 0`) of `vbaPrepareInsertSlotGenProg`.
* `VBAPrepareInsertPost`: named postcondition structure for `vbaPrepareInsertSlotGenProg`.
* `VBACommitSlabPost`: named postcondition structure for `vbaCommitSlabGenProg`.

## Main results

* `vbaPrepareInsertSlotGenProg_framedTriple`: `Memory.FramedTriple` (`cost ≤ 26`) over
  `vbaOwnedWords vp` for `vbaPrepareInsertSlotGenProg`.
* `vbaCommitSlabGenProg_framedTriple`: `Memory.FramedTriple` (`cost ≤ 8`) over `vbaOwnedWords vp`
  for `vbaCommitSlabGenProg`.

## Implementation notes

* Reuses `VBADisjoint`, `vbaOwnedWords`, `VBAModifiesOnly`, `VBAWriteCtx`, `VBAOtherViewsEq`,
  `vbaEnv_arith`, `vbaSlabBits_le_pageBits`, `scDir_pack_decode`, `ft_readAux`, `ft_readAux1`,
  `ft_writeAuxBundle`, `ft_writeMetaSlice`, `ft_writeScDir`, `vba_aux1_write_frame`, and
  `vba_meta_scDir_write_post` from `VarBitArrayRemoveStep`, `vbaFc2_lt` from
  `VarBitArrayWriteBase`, and `vbaAllocLocalPageGenProg_framedTriple`,
  `vbaAllocGlobalPageGenProg_framedTriple`, `vbaLinkNewPageGenProg_framedTriple` from
  `VarBitArrayInsertStep`.
* An inline checked `private example` instantiates both `vbaPrepareInsertSlotGenProg_framedTriple`
  and `vbaCommitSlabGenProg_framedTriple` end-to-end on a zero-initialized state over
  `VBAPre.exists_witness` at `w = 266369`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Finset

/-! ## Section 1: `vbaPrepareInsertSlotGenProg_framedTriple` -/

/-- Named postcondition fields for the fresh-page allocation branch (`prep.newSlot = 0`) of
`vbaPrepareInsertSlotGenProg_framedTriple`. -/
structure VBAPrepareInsertZeroPost (vp : VBAParams) (s : Memory.State)
    (fc c : ℕ) (activeLoc activeGlob : Finset ℕ)
    (prep : VBAPreparedSlot) (t : Memory.State) : Prop where
  /-- Newly allocated local page index was not previously active. -/
  targetLocP_not_mem : prep.targetLocP ∉ activeLoc
  /-- Newly allocated global page index lies within `vp.maxPages`. -/
  targetGOff_lt : prep.targetGOff < vp.maxPages
  /-- Newly allocated global page index was not previously active. -/
  targetGOff_not_mem : prep.targetGOff ∉ activeGlob
  /-- New local page metadata stores the previous tail page pointer `oldTail`. -/
  meta_eq :
    vbaAux1 vp t.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + prep.targetLocP) =
      vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell)
  /-- Local page pool invariant holds with `prep.targetLocP` inserted. -/
  poolL :
    PoolInv (vbaPLocal vp.ell) (insert prep.targetLocP activeLoc)
      (vbaAux1 vp t.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp t.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp t.mem
        (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell)
  /-- Global page pool invariant holds with `prep.targetGOff` inserted. -/
  poolG :
    PoolInv vp.maxPages (insert prep.targetGOff activeGlob)
      (t.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (t.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
      (vbaGlobNext vp.toQuotaCtx t.mem)
  /-- Unmodified `Aux1` entries outside header, new local metadata, and class counter are preserved.
  -/
  aux1_other :
    ∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell),
      idx ≠ fc * (2 * vbaPLocal vp.ell) →
      idx ≠ fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + prep.targetLocP →
      idx ≠ fc * (2 * vbaPLocal vp.ell) + 1 + c →
      vbaAux1 vp t.mem idx = vbaAux1 vp s.mem idx
  /-- Unmodified `vbaPageGOff` entries outside `(fc, prep.targetLocP)` are preserved. -/
  pageGOff_other :
    ∀ fc' < vp.numCubbies, ∀ lp < vbaPLocal vp.ell, (fc', lp) ≠ (fc, prep.targetLocP) →
      vbaPageGOff vp t.mem fc' lp = vbaPageGOff vp s.mem fc' lp

/-- Named postcondition structure for `vbaPrepareInsertSlotGenProg_framedTriple`, covering both the
existing-tail reuse branch (`prep.newSlot ≠ 0`) and the fresh-page allocation branch
(`prep.newSlot = 0`). -/
structure VBAPrepareInsertPost (vp : VBAParams) (s : Memory.State)
    (fc c : ℕ) (activeLoc activeGlob : Finset ℕ)
    (prep : VBAPreparedSlot) (t : Memory.State) : Prop where
  /-- Frame containment inside `vbaOwnedWords vp` with preserved frontier. -/
  mod : VBAModifiesOnly vp s t
  /-- Output memory remains word-bounded. -/
  wf : Memory.WellFormed vp.frp.w t
  /-- Computed slot index equals `cnt % cap`. -/
  newSlot_eq :
    prep.newSlot =
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) %
        (vbaPageBits vp.ell / vbaSlabBits vp.ell c)
  /-- Target local page index lies below `vbaPLocal vp.ell`. -/
  targetLocP_lt : prep.targetLocP < vbaPLocal vp.ell
  /-- Class slot counter increments by `1` with updated tail page `prep.targetLocP`. -/
  cls_eq :
    vbaAux1 vp t.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) =
      vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell) + 1 +
        prep.targetLocP * 2 ^ (6 * vp.ell)
  /-- `vbaPageGOff` at `(fc, prep.targetLocP)` holds `prep.targetGOff`. -/
  pageGOff_eq : vbaPageGOff vp t.mem fc prep.targetLocP = prep.targetGOff
  /-- All `vbaScDir` entries are preserved. -/
  scDir_eq : ∀ sc < vbaNumSc vp, vbaScDir vp t.mem sc = vbaScDir vp s.mem sc
  /-- All `SlotMeta` page slices are preserved. -/
  pageSlice_eq :
    ∀ g < vp.maxPages, ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
      vbaReadPageSlice vp t.mem (vp.instIdx * vp.maxPages + g) bOff len =
        vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len
  /-- Non-zero branch reuses the existing tail page `oldTail`. -/
  nz_targetLocP_eq :
    prep.newSlot ≠ 0 →
      prep.targetLocP =
        vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell)
  /-- Non-zero branch preserves all views outside the incremented class counter `clsIdx`. -/
  nz_otherViews :
    prep.newSlot ≠ 0 →
      VBAOtherViewsEq vp t.mem s.mem (· ≠ fc * (2 * vbaPLocal vp.ell) + 1 + c)
        (fun _ => True) (fun _ _ _ => True)
  /-- Zero-slot branch allocates and links a fresh local+global page pair. -/
  zero : prep.newSlot = 0 → VBAPrepareInsertZeroPost vp s fc c activeLoc activeGlob prep t

private theorem vba_oldTail_lt {vp : VBAParams} {mem : ℕ → ℕ} {idx : ℕ} :
    vbaAux1 vp mem idx / 2 ^ (6 * vp.ell) < vbaPLocal vp.ell := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  exact (readPacked_lt _ _ _ _ _).trans_eq
    ((congrArg (2 ^ ·) (by omega)).trans (Nat.pow_add 2 (4 * vp.ell) (6 * vp.ell)))

private theorem vba_allocGlobal_preserve {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {m₁ m₂ : ℕ → ℕ}
    (h2_mem : ∀ a, a ≠ vp.frp.base + 16 + 2 * vp.instIdx →
      a ≠ vp.frp.base + 16 + 2 * vp.instIdx + 1 → m₂ a = m₁ a) :
    (∀ idx, vbaAux1 vp m₂ idx = vbaAux1 vp m₁ idx) ∧
      (∀ sc, vbaScDir vp m₂ sc = vbaScDir vp m₁ sc) ∧
      (∀ fc lp, vbaPageGOff vp m₂ fc lp = vbaPageGOff vp m₁ fc lp) ∧
      (∀ g bOff len, vbaReadPageSlice vp m₂ g bOff len =
        vbaReadPageSlice vp m₁ g bOff len) := by
  have hi := henv.instIdx_lt
  obtain ⟨hA, hM, _⟩ := hdisj
  have hge : ∀ a, vp.frp.base + 32 ≤ a → m₂ a = m₁ a :=
    fun a ha => h2_mem a (by omega) (by omega)
  exact ⟨fun _ => readBitSlice_congr (hge _ (by omega)) (hge _ (by omega)),
    fun _ => readBitSlice_congr (hge _ (by omega)) (hge _ (by omega)),
    fun _ _ => readBitSlice_congr (hge _ (by omega)) (hge _ (by omega)),
    fun _ _ _ => readBitSlice_congr (hge _ (by omega)) (hge _ (by omega))⟩

private theorem vbaPrepareInsertSlot_nz_step {vp : VBAParams} {s : Memory.State}
    {fc c : ℕ} {activeLoc activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies) (hcM : c ≤ vbaCMax vp.frp.b)
    (hcnt_lt : vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell) + 1 <
      2 ^ (6 * vp.ell))
    (hne : (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) %
      (vbaPageBits vp.ell / vbaSlabBits vp.ell c) ≠ 0) :
    let pL := vbaPLocal vp.ell
    let clsIdx := fc * (2 * pL) + 1 + c
    let raw := vbaAux1 vp s.mem clsIdx
    let cnt := raw % 2 ^ (6 * vp.ell)
    let oldTail := raw / 2 ^ (6 * vp.ell)
    let newSlot := cnt % (vbaPageBits vp.ell / vbaSlabBits vp.ell c)
    Memory.FramedTriple vp.frp.w s
      (do
        writePackedGenProg
          ((((vp.frp.base, vp.offAux + vp.regWords), (10 * vp.ell, vp.frp.w)), clsIdx),
            (cnt + 1) + (oldTail <<< (6 * vp.ell)))
        let gOff ← readPackedGenProg
          (((vp.frp.base, vp.offAux + 2 * vp.regWords), (vbaPtrBits vp, vp.frp.w)),
            fc * pL + oldTail)
        pure ⟨oldTail, gOff, newSlot⟩)
      6 (vbaOwnedWords vp) (VBAPrepareInsertPost vp s fc c activeLoc activeGlob) := by
  intro pL clsIdx raw cnt oldTail newSlot
  have hcls_lt := vbaAux1_cls_idx_lt hctx.env.ell_ge hctx.env.b_le_pow_div hfc hcM
  have hold_lt : oldTail < pL := vba_oldTail_lt
  have hval_lt : (cnt + 1) + oldTail <<< (6 * vp.ell) < 2 ^ (10 * vp.ell) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm oldTail, show 10 * vp.ell = 6 * vp.ell + 4 * vp.ell by omega]
    exact Nat.add_two_pow_mul_lt hcnt_lt hold_lt
  obtain ⟨hmod, hwf₁, hft_w⟩ := ft_writeAuxBundle hctx hwf (r := 1) (k := 10 * vp.ell)
    (val := (cnt + 1) + oldTail <<< (6 * vp.ell)) (by decide) (vbaEnv_arith hctx.env).1.le
    hcls_lt hctx.env.aux1_le_reg
  rw [Nat.one_mul] at hmod hwf₁ hft_w
  have hov := vba_aux1_write_frame hctx (mem := s.mem)
    (v := (cnt + 1) + oldTail <<< (6 * vp.ell)) hcls_lt
  refine hft_w.call subset_rfl (c₂ := 2) fun _ s₁ ⟨_, ht₁⟩ _ => ?_
  subst s₁
  refine (ft_readAux (hctx.of_mod hmod) (r := 2) (by decide) (by stride_omega)
    hctx.env.pgoff_le_reg).call (Set.empty_subset _) (c₂ := 0) fun gOff s₂ ⟨hg_eq, ht₂⟩ _ => ?_
  subst s₂
  framed_triple
  exact ⟨hmod, hwf₁, rfl, hold_lt, (readPacked_writePacked_self _ _ _ _ _ hval_lt).trans
      (congrArg (cnt + 1 + ·) (Nat.shiftLeft_eq _ _)), hg_eq.symm,
    fun sc hsc => hov.scDir sc hsc trivial, fun g hg bOff len hbE =>
      hov.pageSlice g hg bOff len hbE trivial, fun _ => rfl, fun _ => hov, fun hz => (hne hz).elim⟩

private theorem vbaPrepareInsertSlot_z_pools {vp : VBAParams} {s s₁ s₂ t : Memory.State}
    {fc c newLocP : ℕ} {activeLoc activeGlob : Finset ℕ}
    (henv : VBAEnv vp.frp.w vp) (hfc : fc < vp.numCubbies)
    (hcM : c ≤ vbaCMax vp.frp.b) (hnewL_lt : newLocP < vbaPLocal vp.ell)
    (hov₁ : VBAOtherViewsEq vp s₁.mem s.mem (fun idx => idx ≠ fc * (2 * vbaPLocal vp.ell))
      (fun _ => True) (fun _ _ _ => True))
    (hpoolL₁ : PoolInv (vbaPLocal vp.ell) (insert newLocP activeLoc)
      (vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) /
        vbaPLocal vp.ell))
    (h2_aux1 : ∀ idx, vbaAux1 vp s₂.mem idx = vbaAux1 vp s₁.mem idx)
    (hpoolG₂ : PoolInv vp.maxPages activeGlob
      (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s₂.mem))
    (ht_hdr : ∀ off < 2, t.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) =
      s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx + off))
    (ht_aux1 : ∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell),
      idx ≠ fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + newLocP →
      idx ≠ fc * (2 * vbaPLocal vp.ell) + 1 + c → vbaAux1 vp t.mem idx = vbaAux1 vp s₂.mem idx)
    (ht_sl : ∀ g < vp.maxPages, ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
      vbaReadPageSlice vp t.mem (vp.instIdx * vp.maxPages + g) bOff len =
        vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g) bOff len) :
    let pL := vbaPLocal vp.ell
    let hdrIdx := fc * (2 * pL)
    let clsIdx := hdrIdx + 1 + c
    let metaIdx := hdrIdx + pL + newLocP
    PoolInv pL (insert newLocP activeLoc)
      (vbaAux1 vp t.mem hdrIdx % 2 ^ (5 * vp.ell))
      (vbaAux1 vp t.mem hdrIdx / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp t.mem (hdrIdx + pL + lp) / pL) ∧
    PoolInv vp.maxPages activeGlob
      (t.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (t.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx t.mem) ∧
    (∀ idx < vp.numCubbies * (2 * pL), idx ≠ hdrIdx → idx ≠ metaIdx → idx ≠ clsIdx →
      vbaAux1 vp t.mem idx = vbaAux1 vp s.mem idx) := by
  intro pL hdrIdx clsIdx metaIdx
  dsimp only [pL, hdrIdx, clsIdx, metaIdx] at *
  have hell := henv.ell_ge
  have hk_lt : 2 ^ vp.ell < vbaPLocal vp.ell := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc_lt : 40 * c + 6 * vp.ell < 2 ^ vp.ell :=
    vbaSlabBits_lt_two_pow_ell hell henv.b_le_pow_div hcM
  have hfc2 := vbaFc2_lt (pLocal := vbaPLocal vp.ell) hfc
  have h0pL : 0 < vbaPLocal vp.ell := Nat.two_pow_pos _
  have hhdr_eq : vbaAux1 vp t.mem (fc * (2 * vbaPLocal vp.ell)) =
      vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell)) :=
    (ht_aux1 (fc * (2 * vbaPLocal vp.ell)) (by omega) (by omega) (by omega)).trans (h2_aux1 _)
  refine ⟨?_,
    (Nat.add_zero _ ▸ ht_hdr 0 (by decide)).symm ▸ (ht_hdr 1 (by decide)).symm ▸
      hpoolG₂.congr_next fun g hbp _ =>
        (ht_sl g (lt_of_lt_of_le hbp hpoolG₂.bp_le) 0 (vbaPtrBits vp)
          ((Nat.zero_add _).symm ▸ (vbaEnv_arith henv).2.2)).symm,
    fun idx hidx hnh hnm hnc =>
      (ht_aux1 idx hidx hnm hnc).trans ((h2_aux1 idx).trans (hov₁.aux1 idx hidx hnh))⟩
  rw [hhdr_eq]
  refine hpoolL₁.congr_next fun lp hbp hnin => ?_
  have hlp_lt : lp < vbaPLocal vp.ell := lt_of_lt_of_le hbp hpoolL₁.bp_le
  have hne_m : fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp ≠
      fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + newLocP :=
    fun h => hnin (Finset.mem_insert.mpr (Or.inl (by omega)))
  exact (congrArg (· / vbaPLocal vp.ell)
    ((ht_aux1 (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp)
      (by omega) hne_m (by omega)).trans (h2_aux1 _))).symm

private theorem vbaPrepareInsertSlot_z_step {vp : VBAParams} {s : Memory.State}
    {fc c : ℕ} {activeLoc activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies) (hcM : c ≤ vbaCMax vp.frp.b)
    (hcnt_lt : vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell) + 1 <
      2 ^ (6 * vp.ell))
    (hpoolL : PoolInv (vbaPLocal vp.ell) activeLoc
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s.mem
        (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell))
    (hcardL : #activeLoc < vbaPLocal vp.ell)
    (hpoolG : PoolInv vp.maxPages activeGlob
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
      (vbaGlobNext vp.toQuotaCtx s.mem))
    (hcardG : #activeGlob < vp.maxPages)
    (hz : (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) %
      (vbaPageBits vp.ell / vbaSlabBits vp.ell c) = 0) :
    let pL := vbaPLocal vp.ell
    let raw := vbaAux1 vp s.mem (fc * (2 * pL) + 1 + c)
    let cnt := raw % 2 ^ (6 * vp.ell)
    let oldTail := raw / 2 ^ (6 * vp.ell)
    Memory.FramedTriple vp.frp.w s
      (do
        let newLocP ← vbaAllocLocalPageGenProg
          ⟨vp.frp.base, vp.offAux + vp.regWords, vp.ell, vp.frp.w, vp.numCubbies, fc⟩
        let newGOff ← vbaAllocGlobalPageGenProg
          ⟨vp.frp.base + 16 + 2 * vp.instIdx, vp.frp.base + vp.offMeta, vp.frp.w,
            vbaPageBits vp.ell, vp.instIdx * vp.maxPages, vp.maxPages, vbaPtrBits vp⟩
        vbaLinkNewPageGenProg
          ⟨vp.frp.base, vp.offAux, vp.regWords, vp.frp.w, vp.frp.b, vp.ell,
            vp.numCubbies, vp.maxPages, fc, c, cnt, oldTail, newLocP, newGOff⟩
        pure ⟨newLocP, newGOff, 0⟩)
      24 (vbaOwnedWords vp) (VBAPrepareInsertPost vp s fc c activeLoc activeGlob) := by
  intro pL raw cnt oldTail
  refine (vbaAllocLocalPageGenProg_framedTriple hctx hwf hfc hpoolL hcardL).call subset_rfl
    (c₂ := 16) fun newLocP s₁ ⟨_, hnewL_lt, hnewL_not, hm₁, hwf₁, hov₁, hpoolL₁⟩ _ => ?_
  have hpoolG₁ : PoolInv vp.maxPages activeGlob
      (s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s₁.mem) :=
    (Nat.add_zero _ ▸ hov₁.hdr 0 (by decide)).symm ▸ (hov₁.hdr 1 (by decide)).symm ▸
      hpoolG.congr_next fun g hbp _ =>
        (hov₁.pageSlice g (lt_of_lt_of_le hbp hpoolG.bp_le) 0 (vbaPtrBits vp)
          ((Nat.zero_add _).symm ▸ (vbaEnv_arith hctx.env).2.2) trivial).symm
  refine (vbaAllocGlobalPageGenProg_framedTriple (hctx.of_mod hm₁) hwf₁ hpoolG₁ hcardG).call
    subset_rfl (c₂ := 12) fun newGOff s₂ ⟨_, hnewG_lt, hnewG_not, hm₂, hwf₂,
      h2_mem, hpoolG₂⟩ _ => ?_
  refine (vbaLinkNewPageGenProg_framedTriple ((hctx.of_mod hm₁).of_mod hm₂) hwf₂
    hfc hcM hcnt_lt vba_oldTail_lt hnewL_lt hnewG_lt).call subset_rfl (c₂ := 0) fun _ t
      ⟨hm₃, hwf₃, ht_meta, ht_cls, ht_pg, ht_hdr, ht_sc, ht_aux1, ht_pgoff, ht_sl⟩ _ => ?_
  framed_triple
  obtain ⟨h2_aux1, h2_sc, h2_pg, h2_sl⟩ := vba_allocGlobal_preserve hctx.env hctx.disj h2_mem
  obtain ⟨hpL_t, hpG_t, haux1_t⟩ := vbaPrepareInsertSlot_z_pools hctx.env hfc hcM
    hnewL_lt hov₁ hpoolL₁ h2_aux1 hpoolG₂ ht_hdr ht_aux1 ht_sl
  refine ⟨hm₁.trans (hm₂.trans hm₃), hwf₃, hz.symm, hnewL_lt, ht_cls, ht_pg,
    fun sc hsc => (ht_sc sc hsc).trans ((h2_sc sc).trans (hov₁.scDir sc hsc trivial)),
    fun g hg bOff len hb => (ht_sl g hg bOff len hb).trans
      ((h2_sl _ _ _).trans (hov₁.pageSlice g hg bOff len hb trivial)),
    fun hne => (hne rfl).elim, fun hne => (hne rfl).elim,
    fun _ => ⟨hnewL_not, hnewG_lt, hnewG_not, ht_meta, hpL_t, hpG_t, haux1_t,
      fun fc' hfc' lp hlp hne => (ht_pgoff fc' hfc' lp hlp hne).trans
        ((h2_pg fc' lp).trans (hov₁.pageGOff fc' hfc' lp hlp))⟩⟩

/-- `Memory.FramedTriple` specification for `vbaPrepareInsertSlotGenProg` (`cost ≤ 26` over
`vbaOwnedWords vp`). -/
theorem vbaPrepareInsertSlotGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {fc c : ℕ} {activeLoc activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies) (hc1 : 1 ≤ c) (hcM : c ≤ vbaCMax vp.frp.b)
    (hcnt_lt : vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell) + 1 <
      2 ^ (6 * vp.ell))
    (hzero : let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) % cap = 0 →
        PoolInv (vbaPLocal vp.ell) activeLoc
          (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
          (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
          (fun lp => vbaAux1 vp s.mem
            (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell) ∧
        #activeLoc < vbaPLocal vp.ell ∧
        PoolInv vp.maxPages activeGlob
          (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
          (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
          (vbaGlobNext vp.toQuotaCtx s.mem) ∧
        #activeGlob < vp.maxPages) :
    Memory.FramedTriple vp.frp.w s
      (vbaPrepareInsertSlotGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, fc, c⟩)
      26 (vbaOwnedWords vp) (VBAPrepareInsertPost vp s fc c activeLoc activeGlob) := by
  obtain ⟨h10w, _, _⟩ := vbaEnv_arith hctx.env
  obtain ⟨_, _, hcap_pos⟩ := vbaSlabBits_le_pageBits hctx.env hcM
  rw [vbaPrepareInsertSlotGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, h10w, hfc, hc1, show c ≤ vp.frp.b / 16 + 1 from hcM,
    show 0 < 2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell) from hcap_pos, and_self, ite_true]
  refine (ft_readAux1 hctx (vbaAux1_cls_idx_lt hctx.env.ell_ge hctx.env.b_le_pow_div hfc hcM)
    hctx.env.aux1_le_reg).call (Set.empty_subset _) (c₂ := 24) fun raw s' ⟨hraw_eq, ht₀⟩ _ => ?_
  subst s'
  rw [hraw_eq]
  have hold_lt : vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell) <
      2 ^ (4 * vp.ell) := vba_oldTail_lt
  simp only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hold_lt, hcnt_lt, ite_true]
  by_cases hnz : (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) %
      (2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell)) = 0
  · simp only [hnz, ne_eq, not_true_eq_false, ite_false]
    obtain ⟨hpoolL, hcardL, hpoolG, hcardG⟩ := hzero hnz
    exact vbaPrepareInsertSlot_z_step hctx hwf hfc hcM hcnt_lt hpoolL hcardL hpoolG hcardG hnz
  · simp only [hnz, ne_eq, not_false_eq_true, ite_true]
    exact (vbaPrepareInsertSlot_nz_step hctx hwf hfc hcM hcnt_lt hnz).mono (by decide : 6 ≤ 24)
      fun _ _ => id

/-! ## Section 2: `vbaCommitSlabGenProg_framedTriple` -/

/-- Named postcondition structure for `vbaCommitSlabGenProg_framedTriple`. -/
structure VBACommitSlabPost (vp : VBAParams) (s : Memory.State)
    (sc c targetLocP targetGOff newSlot delimNew dataNew : ℕ)
    (_ : Unit) (t : Memory.State) : Prop where
  /-- Frame containment inside `vbaOwnedWords vp` with preserved frontier. -/
  mod : VBAModifiesOnly vp s t
  /-- Output memory remains word-bounded. -/
  wf : Memory.WellFormed vp.frp.w t
  /-- Low `8 * c` bits of the committed slab hold `delimNew % 2 ^ (8 * c)`. -/
  delim_eq :
    vbaReadPageSlice vp t.mem (vp.instIdx * vp.maxPages + targetGOff)
      (newSlot * vbaSlabBits vp.ell c) (vbaSlabBits vp.ell c) % 2 ^ (8 * c) =
      delimNew % 2 ^ (8 * c)
  /-- Middle `32 * c` bits of the committed slab hold `dataNew % 2 ^ (32 * c)`. -/
  data_eq :
    (vbaReadPageSlice vp t.mem (vp.instIdx * vp.maxPages + targetGOff)
      (newSlot * vbaSlabBits vp.ell c) (vbaSlabBits vp.ell c) / 2 ^ (8 * c)) % 2 ^ (32 * c) =
      dataNew % 2 ^ (32 * c)
  /-- High `6 * vp.ell` owner bits of the committed slab hold `sc % vbaScPerCubby vp`. -/
  locSc_eq :
    vbaReadPageSlice vp t.mem (vp.instIdx * vp.maxPages + targetGOff)
      (newSlot * vbaSlabBits vp.ell c) (vbaSlabBits vp.ell c) / 2 ^ (40 * c) =
      sc % vbaScPerCubby vp
  /-- `vbaScDir` at `sc` records `(c, targetLocP, newSlot)`. -/
  scDir_eq :
    vbaScDir vp t.mem sc = c + targetLocP * 2 ^ vp.ell + newSlot * 2 ^ (5 * vp.ell)
  /-- All other views outside directory slot `sc` and the committed slab slice are preserved. -/
  otherViews :
    VBAOtherViewsEq vp t.mem s.mem (fun _ => True) (· ≠ sc)
      (fun g' bOff len => g' ≠ targetGOff ∨
        bOff + len ≤ newSlot * vbaSlabBits vp.ell c ∨
        newSlot * vbaSlabBits vp.ell c + vbaSlabBits vp.ell c ≤ bOff)

private theorem vbaCommit_bounds {w : ℕ} {vp : VBAParams} (henv : VBAEnv w vp)
    {sc c targetLocP newSlot : ℕ} (hcM : c ≤ vbaCMax vp.frp.b)
    (htlp : targetLocP < vbaPLocal vp.ell)
    (hbitEnd : newSlot * vbaSlabBits vp.ell c + vbaSlabBits vp.ell c ≤ vbaPageBits vp.ell) :
    8 * vp.ell < vp.frp.w ∧ sc % vbaScPerCubby vp < 2 ^ (6 * vp.ell) ∧
      newSlot < 2 ^ (3 * vp.ell) ∧ vbaSlabBits vp.ell c ≤ vp.frp.w ∧
      c + (targetLocP <<< vp.ell + newSlot <<< (5 * vp.ell)) < 2 ^ (8 * vp.ell) := by
  obtain ⟨h10w, _, _⟩ := vbaEnv_arith henv
  have hloc : sc % vbaScPerCubby vp < 2 ^ (6 * vp.ell) :=
    (Nat.mod_lt sc henv.scPerCubby_pos).trans_le (Nat.div_le_self _ _)
  have hns : newSlot < 2 ^ (3 * vp.ell) := by
    have : 1 ≤ vbaSlabBits vp.ell c := by
      have := henv.ell_ge
      unfold vbaSlabBits
      omega
    have := Nat.le_mul_of_pos_right newSlot this
    exact (by omega : newSlot < newSlot * vbaSlabBits vp.ell c + vbaSlabBits vp.ell c).trans_le
      hbitEnd
  have hc_lt : c < 2 ^ vp.ell := by
    have := vbaSlabBits_lt_two_pow_ell henv.ell_ge henv.b_le_pow_div hcM
    unfold vbaSlabBits at this
    omega
  have hhdr_lt : c + (targetLocP <<< vp.ell + newSlot <<< (5 * vp.ell)) < 2 ^ (8 * vp.ell) := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← Nat.add_assoc]
    exact (scDir_pack_decode hc_lt htlp hns).1
  exact ⟨by omega, hloc, hns, (vbaSlabBits_le_pageBits henv hcM).2.1, hhdr_lt⟩

private theorem vbaCommitSlab_decode {c ell locSc delimNew dataNew : ℕ}
    (hloc : locSc < 2 ^ (6 * ell)) :
    let slabW := vbaSlabBits ell c
    let newSlab := (delimNew &&& (2 ^ (8 * c) - 1)) +
      (((dataNew &&& (2 ^ (32 * c) - 1)) <<< (8 * c)) + (locSc <<< (40 * c)))
    newSlab < 2 ^ slabW ∧
      newSlab % 2 ^ (8 * c) = delimNew % 2 ^ (8 * c) ∧
      (newSlab / 2 ^ (8 * c)) % 2 ^ (32 * c) = dataNew % 2 ^ (32 * c) ∧
      newSlab / 2 ^ (40 * c) = locSc := by
  intro slabW newSlab
  have hdl_lt : delimNew % 2 ^ (8 * c) < 2 ^ (8 * c) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hdt_lt : dataNew % 2 ^ (32 * c) < 2 ^ (32 * c) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlow_lt : delimNew % 2 ^ (8 * c) + dataNew % 2 ^ (32 * c) * 2 ^ (8 * c) < 2 ^ (40 * c) := by
    rw [Nat.mul_comm _ (2 ^ (8 * c)), show 40 * c = 8 * c + 32 * c by omega]
    exact Nat.add_two_pow_mul_lt hdl_lt hdt_lt
  have hnew_eq : newSlab =
      delimNew % 2 ^ (8 * c) + dataNew % 2 ^ (32 * c) * 2 ^ (8 * c) + locSc * 2 ^ (40 * c) := by
    dsimp only [newSlab]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_assoc]
  have hnew_8 : newSlab = delimNew % 2 ^ (8 * c) +
      (dataNew % 2 ^ (32 * c) + locSc * 2 ^ (32 * c)) * 2 ^ (8 * c) := by
    rw [hnew_eq, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, show 32 * c + 8 * c = 40 * c by omega,
      Nat.add_assoc]
  exact ⟨(Nat.add_two_pow_mul_lt hlow_lt hloc).trans_eq' (by rw [hnew_eq, Nat.mul_comm locSc]),
    by rw [hnew_8, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdl_lt],
    by rw [hnew_8, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hdl_lt,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdt_lt],
    by rw [hnew_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow_lt,
      Nat.zero_add]⟩

/-- `Memory.FramedTriple` specification for `vbaCommitSlabGenProg` (`cost ≤ 8` over
`vbaOwnedWords vp`). -/
theorem vbaCommitSlabGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {sc c targetLocP targetGOff newSlot delimNew dataNew : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hsc : sc < vbaNumSc vp) (hc1 : 1 ≤ c) (hcM : c ≤ vbaCMax vp.frp.b)
    (htlp : targetLocP < vbaPLocal vp.ell) (htg : targetGOff < vp.maxPages)
    (hbitEnd : newSlot * vbaSlabBits vp.ell c + vbaSlabBits vp.ell c ≤ vbaPageBits vp.ell) :
    Memory.FramedTriple vp.frp.w s
      (vbaCommitSlabGenProg
        ⟨vp.frp.base, vp.offAux, vp.frp.base + vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.instIdx * vp.maxPages, vp.maxPages, sc, sc % vbaScPerCubby vp, c, newSlot,
          delimNew, dataNew, targetLocP, targetGOff⟩)
      8 (vbaOwnedWords vp)
      (VBACommitSlabPost vp s sc c targetLocP targetGOff newSlot delimNew dataNew) := by
  obtain ⟨he8_w, hloc, hns, hslab_w, hhdr_lt⟩ :=
    vbaCommit_bounds hctx.env (sc := sc) hcM htlp hbitEnd
  rw [vbaCommitSlabGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, he8_w, hc1, show c ≤ vp.frp.b / 16 + 1 from hcM,
    hloc, show targetLocP < 2 ^ (4 * vp.ell) from htlp, htg,
    show newSlot < 2 ^ (3 * vp.ell) from hns,
    show newSlot * (40 * c + 6 * vp.ell) + (40 * c + 6 * vp.ell) ≤ 2 ^ (3 * vp.ell) from hbitEnd,
    and_self, ite_true]
  set slabVal := (delimNew &&& (2 ^ (8 * c) - 1)) +
    (((dataNew &&& (2 ^ (32 * c) - 1)) <<< (8 * c)) + ((sc % vbaScPerCubby vp) <<< (40 * c)))
  set dirVal := c + (targetLocP <<< vp.ell + newSlot <<< (5 * vp.ell))
  obtain ⟨hm₁, hwf₁, hft₁⟩ := ft_writeMetaSlice hctx hwf (val := slabVal) htg hslab_w hbitEnd
  unfold vbaPageBits vbaSlabBits at hft₁
  obtain ⟨hm₂, hwf₂, hft₂⟩ := ft_writeScDir (hctx.of_mod hm₁) hwf₁ hsc (val := dirVal)
  refine hft₁.call subset_rfl (c₂ := 4) fun _ s₁ ⟨_, ht₁⟩ _ => ?_
  subst s₁
  refine hft₂.mono le_rfl fun _ s₂ ⟨_, ht₂⟩ => ?_
  obtain ⟨hslab_lt, hd_eq, hdt_eq, hl_eq⟩ := vbaCommitSlab_decode (c := c)
    (delimNew := delimNew) (dataNew := dataNew) hloc
  obtain ⟨hsl_m2, hsc_m2, hov⟩ := vba_meta_scDir_write_post hctx.env hctx.disj htg hbitEnd
    hslab_lt hsc hhdr_lt
  have hdir_eq : dirVal = c + targetLocP * 2 ^ vp.ell + newSlot * 2 ^ (5 * vp.ell) := by
    dsimp only [dirVal]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← Nat.add_assoc]
  subst s₂
  exact ⟨hm₁.trans hm₂, hwf₂, hsl_m2.symm ▸ hd_eq, hsl_m2.symm ▸ hdt_eq, hsl_m2.symm ▸ hl_eq,
    hsc_m2.trans hdir_eq, hov⟩

/-! ## Section 3: Non-Vacuous Concrete Witness -/

private theorem vba_slot_zero_ctx {w : ℕ} {vp : VBAParams} {s : Memory.State}
    (hpre : VBAPre w vp s) (hwf : Memory.WellFormed w s)
    (h32_aux : vp.frp.base + 32 ≤ vp.frp.base + vp.offAux)
    (hmeta_eq : vp.offMeta = vp.offAux + 3 * vp.regWords) :
    let sZ : Memory.State := ⟨fun _ => 0, s.frontier⟩
    VBAWriteCtx vp.frp.w vp sZ.frontier ∧ Memory.WellFormed vp.frp.w sZ ∧
      (∀ idx, vbaAux1 vp sZ.mem idx = 0) ∧
      PoolInv (vbaPLocal vp.ell) ∅ (vbaAux1 vp sZ.mem 0 % 2 ^ (5 * vp.ell))
        (vbaAux1 vp sZ.mem 0 / 2 ^ (5 * vp.ell))
        (fun lp => vbaAux1 vp sZ.mem (vbaPLocal vp.ell + lp) / vbaPLocal vp.ell) ∧
      PoolInv vp.maxPages ∅
        (sZ.mem (vp.frp.base + 16 + 2 * vp.instIdx))
        (sZ.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
        (vbaGlobNext vp.toQuotaCtx sZ.mem) := by
  intro sZ
  obtain ⟨henv, _, hfrA, hfrM⟩ := hpre
  have hw_eq := henv.w_eq
  subst hw_eq
  have hdisj : VBADisjoint vp.frp.w vp := ⟨by omega, by omega, Or.inl (by omega)⟩
  have hctx : VBAWriteCtx vp.frp.w vp sZ.frontier := ⟨henv, hdisj, hfrA, hfrM⟩
  have hwfZ : Memory.WellFormed vp.frp.w sZ := ⟨hwf.frontier_fits, fun _ => Nat.two_pow_pos _⟩
  have haux0 : ∀ idx, vbaAux1 vp sZ.mem idx = 0 := fun _ => readPacked_zero rfl rfl
  refine ⟨hctx, hwfZ, haux0, ?_, ?_⟩
  · simp only [haux0, Nat.zero_mod, Nat.zero_div]
    exact PoolInv.empty _ _
  · exact PoolInv.empty _ _

private example : ∃ (vp : VBAParams) (s : Memory.State),
    let p : Memory.Prog Unit := do
      let prep ← vbaPrepareInsertSlotGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, 0, 1⟩
      vbaCommitSlabGenProg
        ⟨vp.frp.base, vp.offAux, vp.frp.base + vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.instIdx * vp.maxPages, vp.maxPages, 0, 0 % vbaScPerCubby vp, 1, prep.newSlot,
          1, 3, prep.targetLocP, prep.targetGOff⟩
    Memory.FramedTriple 266369 s p 34 (vbaOwnedWords vp) fun _ t =>
      VBAModifiesOnly vp s t ∧ Memory.WellFormed 266369 t ∧
      vbaScDir vp t.mem 0 % 2 ^ vp.ell = 1 := by
  obtain ⟨vp, s, hpre, hwf, h32_aux, hmeta_eq, hmp_pos, hcub_pos⟩ := VBAPre.exists_witness
  obtain ⟨hctx, hwfZ, haux0, hpL, hpG⟩ := vba_slot_zero_ctx hpre hwf h32_aux hmeta_eq
  have hw_eq : vp.frp.w = 266369 := hpre.1.w_eq
  have hcnt : vbaAux1 vp (fun _ => 0) (0 * (2 * vbaPLocal vp.ell) + 1 + 1) % 2 ^ (6 * vp.ell) +
      1 < 2 ^ (6 * vp.ell) := by
    rw [haux0, Nat.zero_mod, Nat.zero_add]
    have := hctx.env.ell_ge
    exact Nat.one_lt_two_pow (by omega)
  have hcM : 1 ≤ vbaCMax vp.frp.b := Nat.le_add_left 1 _
  have hprep := vbaPrepareInsertSlotGenProg_framedTriple hctx hwfZ hcub_pos le_rfl hcM hcnt
    (activeLoc := ∅) (activeGlob := ∅) (fun _ => by
      simp only [Nat.zero_mul, Nat.zero_add, Finset.card_empty]
      exact ⟨hpL, Nat.two_pow_pos _, hpG, hmp_pos⟩)
  refine ⟨vp, ⟨fun _ => 0, s.frontier⟩, ?_⟩
  rw [← hw_eq]
  refine hprep.call subset_rfl (c₂ := 8) fun prep s₁ hpost₁ _ => ?_
  have hns0 : prep.newSlot = 0 := hpost₁.newSlot_eq.trans (by
    dsimp only
    rw [haux0, Nat.zero_mod, Nat.zero_mod])
  have hsc_pos : 0 < vbaNumSc vp := Nat.mul_pos hcub_pos hctx.env.scPerCubby_pos
  obtain ⟨hsl_pg, _, _⟩ := vbaSlabBits_le_pageBits hctx.env hcM
  have hbitEnd :
      prep.newSlot * vbaSlabBits vp.ell 1 + vbaSlabBits vp.ell 1 ≤ vbaPageBits vp.ell := by
    rwa [hns0, Nat.zero_mul, Nat.zero_add]
  have hcom := vbaCommitSlabGenProg_framedTriple (hctx.of_mod hpost₁.mod) hpost₁.wf hsc_pos
    le_rfl hcM hpost₁.targetLocP_lt (hpost₁.zero hns0).targetGOff_lt hbitEnd
    (delimNew := 1) (dataNew := 3)
  refine hcom.mono le_rfl fun _ t hpost₂ => ⟨hpost₁.mod.trans hpost₂.mod, hpost₂.wf, ?_⟩
  rw [hpost₂.scDir_eq, hns0, Nat.zero_mul, Nat.add_zero, Nat.mul_comm prep.targetLocP,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have := hctx.env.ell_ge
  exact Nat.one_lt_two_pow (by omega)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
