/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveStep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayInsertBase
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Tactic.UpdateSimp

/-!
# Swap-Compacted Dynamic `VarBitArray` Insertion Stage Contracts

Establishes exact `Memory.FramedTriple` specifications (over frame `vbaOwnedWords vp`) and
non-interference preservation invariants (`VBAModifiesOnly`, `VBAOtherViewsEq`, `PoolInv`) for
the three page-allocation and linking subroutines of swap-compacted `VarBitArray` insertion defined
in `VarBitArrayInsertBase`:
* `vbaAllocLocalPageGenProg`: cubby-local free-page allocation (`cost ≤ 8`).
* `vbaAllocGlobalPageGenProg`: per-instance global free-page allocation (`cost ≤ 4`).
* `vbaLinkNewPageGenProg`: linking a newly allocated `(newLocP, newGOff)` page pair as the new
  tail page of class `(fc, c)` (`cost = 12`).

## Main results

* `vbaAllocLocalPageGenProg_framedTriple`: framed `PoolInv (vbaPLocal vp.ell)` allocation and
  `VBAOtherViewsEq` preservation for `vbaAllocLocalPageGenProg`.
* `vbaAllocGlobalPageGenProg_framedTriple`: framed `PoolInv vp.maxPages` allocation and
  non-header memory preservation for `vbaAllocGlobalPageGenProg`.
* `vbaLinkNewPageGenProg_framedTriple`: framed page-chain, `vbaPageGOff`, and class-descriptor
  update with `vbaScDir`, header, `SlotMeta`, and disjoint entry preservation for
  `vbaLinkNewPageGenProg`.

## Implementation notes

* Reuses `VBADisjoint`, `vbaOwnedWords`, `VBAModifiesOnly`, `VBAWriteCtx`, `VBAOtherViewsEq`,
  framing/access helpers (`vbaEnv_arith`, `vba_hdr_mem_owned`, `VBAModifiesOnly.of_write_hdr`,
  `ft_readAux1`, `ft_writeAuxBundle`, `vba_aux1_write_frame`), and region non-interference lemmas
  from `VarBitArrayRemoveStep` directly, plus `vbaFc2_lt` from `VarBitArrayWriteBase`.
* `vbaLinkNewPageGenProg_framedTriple` states all five view-preservation guarantees explicitly
  rather than via `VBAOtherViewsEq`, because `VBAOtherViewsEq.pageGOff` requires every
  `vbaPageGOff` entry to remain unchanged while `vbaLinkNewPageGenProg` updates `(fc, newLocP)`.
* An inline checked `private example` chains all three framed triples on a zero-initialized
  state over `VBAPre.exists_witness` at `w = 266369`.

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

/-! ## Section 1: `vbaAllocLocalPageGenProg_framedTriple` -/

private theorem vba_pgoff_idx_lt {vp : VBAParams} {fc lp : ℕ}
    (hfc : fc < vp.numCubbies) (hlp : lp < vbaPLocal vp.ell) :
    fc * vbaPLocal vp.ell + lp < vp.numCubbies * vbaPLocal vp.ell := by
  rw [Nat.mul_comm fc]
  exact Nat.mul_add_lt_mul_of_lt_of_lt hfc hlp

private theorem ft_allocLocal_writeHdr {vp : VBAParams} {s : Memory.State} {fc : ℕ}
    {activeLoc : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies) {z hd' bp' : ℕ}
    (hz_lt : z < vbaPLocal vp.ell) (hz_not : z ∉ activeLoc)
    (hhd : hd' < 2 ^ (5 * vp.ell)) (hbp : bp' < 2 ^ (5 * vp.ell))
    (hpool' : PoolInv (vbaPLocal vp.ell) (insert z activeLoc) hd' bp'
      (fun lp => vbaAux1 vp s.mem
        (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell)) :
    let hdrIdx := fc * (2 * vbaPLocal vp.ell)
    let newHdr := hd' + bp' <<< (5 * vp.ell)
    Memory.FramedTriple vp.frp.w s
      (do
        writePackedGenProg
          ((((vp.frp.base, vp.offAux + vp.regWords), (10 * vp.ell, vp.frp.w)), hdrIdx),
            newHdr)
        pure z)
      4 (vbaOwnedWords vp) fun newLocP t =>
        newLocP = z ∧ newLocP < vbaPLocal vp.ell ∧ newLocP ∉ activeLoc ∧
        VBAModifiesOnly vp s t ∧ Memory.WellFormed vp.frp.w t ∧
        VBAOtherViewsEq vp t.mem s.mem (fun idx => idx ≠ hdrIdx)
          (fun _ => True) (fun _ _ _ => True) ∧
        PoolInv (vbaPLocal vp.ell) (insert newLocP activeLoc)
          (vbaAux1 vp t.mem hdrIdx % 2 ^ (5 * vp.ell))
          (vbaAux1 vp t.mem hdrIdx / 2 ^ (5 * vp.ell))
          (fun lp => vbaAux1 vp t.mem (hdrIdx + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell) := by
  intro hdrIdx newHdr
  obtain ⟨h10w, _, _⟩ := vbaEnv_arith hctx.env
  have h4 : 0 < vbaPLocal vp.ell := Nat.two_pow_pos _
  have hfc2 := vbaFc2_lt (pLocal := vbaPLocal vp.ell) hfc
  have hhdr_lt : hdrIdx < vp.numCubbies * (2 * vbaPLocal vp.ell) := by omega
  obtain ⟨hmod, hwf', hft⟩ := ft_writeAuxBundle hctx hwf (r := 1)
    (N := vp.numCubbies * (2 * vbaPLocal vp.ell)) (k := 10 * vp.ell)
    (idx := hdrIdx) (val := newHdr) (by decide) h10w.le hhdr_lt hctx.env.aux1_le_reg
  rw [Nat.one_mul] at hmod hwf' hft
  have hov := vba_aux1_write_frame hctx (mem := s.mem) (v := newHdr) hhdr_lt
  have hnh_lt : newHdr < 2 ^ (10 * vp.ell) := by
    dsimp only [newHdr]
    rw [Nat.shiftLeft_eq, show 10 * vp.ell = 5 * vp.ell + 5 * vp.ell by omega, Nat.mul_comm bp']
    exact Nat.add_two_pow_mul_lt hhd hbp
  have hself : vbaAux1 vp
      (writePacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w
        s.mem hdrIdx newHdr) hdrIdx = newHdr :=
    readPacked_writePacked_self _ _ _ _ _ hnh_lt
  have hmod_nh : newHdr % 2 ^ (5 * vp.ell) = hd' := by
    dsimp only [newHdr]
    rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hhd]
  have hdiv_nh : newHdr / 2 ^ (5 * vp.ell) = bp' := by
    dsimp only [newHdr]
    rw [Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hhd, Nat.zero_add]
  refine Memory.FramedTriple.call_eq (k := fun _ => pure z) hft le_rfl
    (Memory.FramedTriple.pure (c := 0) ?_)
  refine ⟨rfl, hz_lt, hz_not, hmod, hwf', hov, ?_⟩
  rw [hself, hmod_nh, hdiv_nh]
  refine hpool'.congr_next (fun lp hlp _ => ?_)
  have hlp_lt : lp < vbaPLocal vp.ell := hlp.trans_le hpool'.bp_le
  have hidx_lt : hdrIdx + vbaPLocal vp.ell + lp < vp.numCubbies * (2 * vbaPLocal vp.ell) := by
    dsimp only [hdrIdx]
    omega
  have hne : hdrIdx + vbaPLocal vp.ell + lp ≠ hdrIdx := by omega
  exact (congrArg (· / vbaPLocal vp.ell) (hov.aux1 _ hidx_lt hne)).symm

private theorem pool_next_lt_five_ell {vp : VBAParams} {activeLoc : Finset ℕ}
    {locHead locBump newLocP : ℕ} {nextFreeLoc : ℕ → ℕ} (hell_pos : 0 < vp.ell)
    (hpool : PoolInv (vbaPLocal vp.ell) activeLoc locHead locBump nextFreeLoc)
    (hhd : locHead ≠ 0) (hne : newLocP = locHead - 1) :
    nextFreeLoc newLocP < 2 ^ (5 * vp.ell) := by
  have hell := Nat.two_pow_pos (4 * vp.ell)
  obtain ⟨L, _, hL, _, hbp, _, hch⟩ := hpool
  cases L with
  | nil => exact absurd hch hhd
  | cons x xs =>
    rcases hch with ⟨rfl, hrest⟩
    have hx : x = newLocP := by omega
    subst hx
    have hnext_le : nextFreeLoc x ≤ locBump := by
      cases xs with
      | nil =>
        rw [hrest]
        exact Nat.zero_le _
      | cons y ys =>
        rw [hrest.1]
        exact (hL y (List.mem_cons_of_mem _ List.mem_cons_self)).1
    exact (hnext_le.trans hbp).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- `Memory.FramedTriple` (`cost ≤ 8`, frame `vbaOwnedWords vp`) for `vbaAllocLocalPageGenProg`:
allocates a cubby-local page ID `newLocP < vbaPLocal vp.ell` not in `activeLoc`, updates
`vbaAux1` at `fc * (2 * vbaPLocal vp.ell)`, preserves `PoolInv (vbaPLocal vp.ell)`, and preserves
all headers, `vbaScDir`, `vbaPageGOff`, `vbaReadPageSlice`, and other `vbaAux1` entries. -/
theorem vbaAllocLocalPageGenProg_framedTriple {vp : VBAParams} {s : Memory.State} {fc : ℕ}
    {activeLoc : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies)
    (hpool : PoolInv (vbaPLocal vp.ell) activeLoc
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s.mem
        (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell))
    (hcard : #activeLoc < vbaPLocal vp.ell) :
    Memory.FramedTriple vp.frp.w s
      (vbaAllocLocalPageGenProg
        ⟨vp.frp.base, vp.offAux + vp.regWords, vp.ell, vp.frp.w, vp.numCubbies, fc⟩)
      8 (vbaOwnedWords vp) fun newLocP t =>
        let hdrIdx := fc * (2 * vbaPLocal vp.ell)
        let hdr := vbaAux1 vp s.mem hdrIdx
        let locHead := hdr % 2 ^ (5 * vp.ell)
        let locBump := hdr / 2 ^ (5 * vp.ell)
        newLocP = (if locHead = 0 then locBump else locHead - 1) ∧
        newLocP < vbaPLocal vp.ell ∧ newLocP ∉ activeLoc ∧
        VBAModifiesOnly vp s t ∧ Memory.WellFormed vp.frp.w t ∧
        VBAOtherViewsEq vp t.mem s.mem (fun idx => idx ≠ hdrIdx)
          (fun _ => True) (fun _ _ _ => True) ∧
        PoolInv (vbaPLocal vp.ell) (insert newLocP activeLoc)
          (vbaAux1 vp t.mem hdrIdx % 2 ^ (5 * vp.ell))
          (vbaAux1 vp t.mem hdrIdx / 2 ^ (5 * vp.ell))
          (fun lp => vbaAux1 vp t.mem (hdrIdx + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell) := by
  obtain ⟨h10w, _, _⟩ := vbaEnv_arith hctx.env
  have hell_pos : 0 < vp.ell := Nat.lt_of_lt_of_le (by decide) hctx.env.ell_ge
  have h4_pos : 0 < vbaPLocal vp.ell := Nat.two_pow_pos _
  have hfc2_le := vbaFc2_lt (pLocal := vbaPLocal vp.ell) hfc
  have hfc2 : fc * (2 * vbaPLocal vp.ell) < vp.numCubbies * (2 * vbaPLocal vp.ell) := by omega
  have hft_hdr := ft_readAux1 hctx hfc2 hctx.env.aux1_le_reg
  have h4_5 : vbaPLocal vp.ell < 2 ^ (5 * vp.ell) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hhdr_lt := readPacked_lt (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell)
    vp.frp.w s.mem (fc * (2 * vbaPLocal vp.ell))
  set hdr := vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell))
  have hlocHead : hdr &&& (2 ^ (5 * vp.ell) - 1) = hdr % 2 ^ (5 * vp.ell) :=
    Nat.and_two_pow_sub_one_eq_mod hdr (5 * vp.ell)
  have hlocBump : (hdr >>> (5 * vp.ell)) &&& (2 ^ (5 * vp.ell) - 1) = hdr / 2 ^ (5 * vp.ell) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    refine Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_)
    rwa [← Nat.pow_add, show 5 * vp.ell + 5 * vp.ell = 10 * vp.ell by omega]
  obtain ⟨hz_bp, hbp_le, hz_not, hpool'⟩ := hpool.alloc hcard
  have hpl_eq : 2 ^ (4 * vp.ell) = vbaPLocal vp.ell := rfl
  rw [vbaAllocLocalPageGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, h10w, hfc, and_self, ite_true, hpl_eq]
  refine (Memory.FramedTriple.call_eq (c₂ := 6) hft_hdr (Set.empty_subset _) ?_).mono
    (by decide) fun _ _ h => h
  rw [hlocHead, hlocBump]
  by_cases hhd : hdr % 2 ^ (5 * vp.ell) = 0
  · simp only [hhd, ite_true] at hz_bp hbp_le hz_not hpool' ⊢
    have hbp1 : hdr / 2 ^ (5 * vp.ell) + 1 < 2 ^ (5 * vp.ell) := hbp_le.trans_lt h4_5
    have hbp_pl : hdr / 2 ^ (5 * vp.ell) < vbaPLocal vp.ell := hz_bp.trans_le hbp_le
    simp only [hbp_pl, ite_true]
    rw [← Nat.zero_add ((hdr / 2 ^ (5 * vp.ell) + 1) <<< (5 * vp.ell))]
    refine (ft_allocLocal_writeHdr hctx hwf hfc hbp_pl hz_not (Nat.two_pow_pos _)
      hbp1 hpool').mono (by decide : 4 ≤ 6) ?_
    rintro _ _ ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨by simp only [show vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) = hdr from rfl,
      hhd, ite_true], h1, h2, h3, h4, h5, h6⟩
  · simp only [hhd, ite_false] at hz_bp hbp_le hz_not hpool' ⊢
    have hnew_pl : hdr % 2 ^ (5 * vp.ell) - 1 < vbaPLocal vp.ell := hz_bp.trans_le hbp_le
    have hmeta_lt : fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell +
        (hdr % 2 ^ (5 * vp.ell) - 1) < vp.numCubbies * (2 * vbaPLocal vp.ell) := by omega
    simp only [hnew_pl, ite_true]
    refine (Memory.FramedTriple.call_eq (c₂ := 4) (ft_readAux1 hctx hmeta_lt hctx.env.aux1_le_reg)
      (Set.empty_subset _) ?_).mono (by decide : 2 + 4 ≤ 6) fun _ _ h => h
    have hnext_lt : (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell +
        (hdr % 2 ^ (5 * vp.ell) - 1)) >>> (4 * vp.ell)) &&& (2 ^ (5 * vp.ell) - 1) =
        vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell +
          (hdr % 2 ^ (5 * vp.ell) - 1)) / vbaPLocal vp.ell := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, ← vbaPLocal]
      exact Nat.mod_eq_of_lt (pool_next_lt_five_ell hell_pos hpool hhd
        (newLocP := hdr % 2 ^ (5 * vp.ell) - 1) rfl)
    rw [hnext_lt]
    refine (ft_allocLocal_writeHdr hctx hwf hfc hnew_pl hz_not
      (pool_next_lt_five_ell hell_pos hpool hhd (newLocP := hdr % 2 ^ (5 * vp.ell) - 1) rfl)
      (hpool.bp_le.trans_lt h4_5) hpool').mono le_rfl ?_
    rintro _ _ ⟨rfl, h1, h2, h3, h4, h5, h6⟩
    exact ⟨by simp only [show vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) = hdr from rfl,
      hhd, ite_false], h1, h2, h3, h4, h5, h6⟩

/-! ## Section 2: `vbaAllocGlobalPageGenProg_framedTriple` -/

private theorem ft_allocGlobal_writeHdr {vp : VBAParams} {s : Memory.State}
    {activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    {newGOff off val : ℕ} (hoff : off < 2)
    (hnew_lt : newGOff < vp.maxPages) (hnew_not : newGOff ∉ activeGlob)
    (hval_lt : val < 2 ^ vbaPtrBits vp)
    (hpool' : PoolInv vp.maxPages (insert newGOff activeGlob)
      (if off = 0 then val else s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (if off = 1 then val else s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
      (vbaGlobNext vp.toQuotaCtx s.mem)) :
    Memory.FramedTriple vp.frp.w s
      (do
        Memory.write (vp.frp.base + 16 + 2 * vp.instIdx + off) val
        pure newGOff)
      1 (vbaOwnedWords vp) fun res t =>
        res = newGOff ∧ res < vp.maxPages ∧ res ∉ activeGlob ∧
        VBAModifiesOnly vp s t ∧ Memory.WellFormed vp.frp.w t ∧
        (∀ a, a ≠ vp.frp.base + 16 + 2 * vp.instIdx →
          a ≠ vp.frp.base + 16 + 2 * vp.instIdx + 1 → t.mem a = s.mem a) ∧
        PoolInv vp.maxPages (insert res activeGlob)
          (t.mem (vp.frp.base + 16 + 2 * vp.instIdx))
          (t.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
          (vbaGlobNext vp.toQuotaCtx t.mem) := by
  have hiI := hctx.env.instIdx_lt
  have h32 := hctx.disj.1
  obtain ⟨_, hptr_w, hptr_pg⟩ := vbaEnv_arith hctx.env
  have hfr_hdr : vp.frp.base + 16 + 2 * vp.instIdx + off < s.frontier := by
    have := hctx.haA
    omega
  have hval_fit : Fits vp.frp.w val :=
    hval_lt.trans (Nat.pow_lt_pow_right (by decide) hptr_w)
  have hwf' : Memory.WellFormed vp.frp.w
      ⟨Function.update s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) val, s.frontier⟩ :=
    ⟨hwf.frontier_fits, fun a => by
      rcases eq_or_ne a (vp.frp.base + 16 + 2 * vp.instIdx + off) with rfl | hne
      · update_simp
        exact hval_fit
      · update_simp
        exact hwf.mem_fits a⟩
  have hmod := VBAModifiesOnly.of_write_hdr (s := s) hctx.disj hctx.env.instIdx_lt (val := val) hoff
  refine Memory.FramedTriple.write_bind_of_mem hfr_hdr hval_fit (vba_hdr_mem_owned hoff)
    (Memory.FramedTriple.pure ⟨rfl, hnew_lt, hnew_not, hmod, hwf', fun a ha0 ha1 => ?_, ?_⟩)
  · update_simp
  · dsimp only
    have h_up : (Function.update s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) val)
        (vp.frp.base + 16 + 2 * vp.instIdx) =
        (if off = 0 then val else s.mem (vp.frp.base + 16 + 2 * vp.instIdx)) ∧
      (Function.update s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) val)
        (vp.frp.base + 16 + 2 * vp.instIdx + 1) =
        (if off = 1 then val else s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) := by
      rcases (by omega : off = 0 ∨ off = 1) with rfl | rfl
      · simp only [↓reduceIte]
        exact ⟨by update_simp, by update_simp⟩
      · simp only [↓reduceIte]
        exact ⟨by update_simp, by update_simp⟩
    rw [h_up.1, h_up.2]
    refine hpool'.congr_next (fun g hg _ => ?_)
    exact (vba_readSlice_of_write_hdr hctx.env hctx.disj hoff s.mem).symm

/-- `Memory.FramedTriple` (`cost ≤ 4`, frame `vbaOwnedWords vp`) for `vbaAllocGlobalPageGenProg`:
allocates a global page offset `newGOff < vp.maxPages` not in `activeGlob`, updates the global
free-list header at `[vp.frp.base + 16 + 2 * vp.instIdx, +2)`, preserves
`PoolInv vp.maxPages`, and leaves every non-header memory cell unchanged. -/
theorem vbaAllocGlobalPageGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hpool : PoolInv vp.maxPages activeGlob
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
      (vbaGlobNext vp.toQuotaCtx s.mem))
    (hcard : #activeGlob < vp.maxPages) :
    Memory.FramedTriple vp.frp.w s
      (vbaAllocGlobalPageGenProg
        ⟨vp.frp.base + 16 + 2 * vp.instIdx, vp.frp.base + vp.offMeta, vp.frp.w,
          vbaPageBits vp.ell, vp.instIdx * vp.maxPages, vp.maxPages, vbaPtrBits vp⟩)
      4 (vbaOwnedWords vp) fun newGOff t =>
        let hd := s.mem (vp.frp.base + 16 + 2 * vp.instIdx)
        let bp := s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)
        newGOff = (if hd = 0 then bp else hd - 1) ∧
        newGOff < vp.maxPages ∧ newGOff ∉ activeGlob ∧
        VBAModifiesOnly vp s t ∧ Memory.WellFormed vp.frp.w t ∧
        (∀ a, a ≠ vp.frp.base + 16 + 2 * vp.instIdx →
          a ≠ vp.frp.base + 16 + 2 * vp.instIdx + 1 → t.mem a = s.mem a) ∧
        PoolInv vp.maxPages (insert newGOff activeGlob)
          (t.mem (vp.frp.base + 16 + 2 * vp.instIdx))
          (t.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
          (vbaGlobNext vp.toQuotaCtx t.mem) := by
  have hiI := hctx.env.instIdx_lt
  have h32 := hctx.disj.1
  have hfr0 : vp.frp.base + 16 + 2 * vp.instIdx < s.frontier := by
    have := hctx.haA
    omega
  have hfr1 : vp.frp.base + 16 + 2 * vp.instIdx + 1 < s.frontier := by
    have := hctx.haA
    omega
  have ⟨_, hptr_w, hptr_pg⟩ := vbaEnv_arith hctx.env
  obtain ⟨hz_bp, hbp_le, hz_not, hpool'⟩ := hpool.alloc hcard
  rw [vbaAllocGlobalPageGenProg_eq]
  refine Memory.FramedTriple.mono (c := 3 + 1) ?_ (by decide) fun _ _ => id
  framed_triple_step
  by_cases hhd : s.mem (vp.frp.base + 16 + 2 * vp.instIdx) = 0
  · simp only [hhd, ite_true, pure_bind] at hz_bp hbp_le hz_not hpool' ⊢
    refine (Memory.FramedTriple.read_bind (c := 1) hfr1 ?_).mono (by decide) fun _ _ h => h
    have hlt : s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1) < vp.maxPages :=
      hz_bp.trans_le hbp_le
    simp only [hlt, ite_true]
    have hval_lt : s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1) + 1 < 2 ^ vbaPtrBits vp :=
      (Nat.add_lt_add_right hlt 1).trans hctx.env.maxPages_succ_lt
    exact (ft_allocGlobal_writeHdr hctx hwf (off := 1) (by decide) hlt hz_not hval_lt
      (by simpa only [hhd, one_ne_zero, ↓reduceIte] using hpool')).mono
      le_rfl fun _ _ h => h
  · simp only [hhd, ite_false, pure_bind] at hz_bp hbp_le hz_not hpool' ⊢
    have hlt : s.mem (vp.frp.base + 16 + 2 * vp.instIdx) - 1 < vp.maxPages :=
      hz_bp.trans_le hbp_le
    simp only [hlt, hptr_w.le, hptr_pg, and_self, ite_true]
    have hfr_meta : vp.frp.base + vp.offMeta + pageSliceWordOff vp.frp.w (vbaPageBits vp.ell)
        (vp.instIdx * vp.maxPages + (s.mem (vp.frp.base + 16 + 2 * vp.instIdx) - 1)) 0 + 1 <
        s.frontier := by
      have hdiv := pageSliceWordOff_page_le hctx.env.w_pos (pageBits := vbaPageBits vp.ell)
        (instIdx := vp.instIdx) hlt (Nat.zero_le _)
      have := hctx.haM
      omega
    have hft_rd := framedTriple_readPageSliceGen (s := s)
      (d := ⟨vp.frp.base + vp.offMeta, vp.frp.w, vbaPageBits vp.ell,
        vp.instIdx * vp.maxPages + (s.mem (vp.frp.base + 16 + 2 * vp.instIdx) - 1), 0,
        vbaPtrBits vp⟩) rfl hfr_meta
    refine (Memory.FramedTriple.call_eq (c₂ := 1) (hft_rd.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
      (Set.empty_subset _) ?_).mono le_rfl fun _ _ h => h
    have hval_lt : vbaGlobNext vp.toQuotaCtx s.mem
        (s.mem (vp.frp.base + 16 + 2 * vp.instIdx) - 1) < 2 ^ vbaPtrBits vp :=
      readBitSlice_lt _ _ _ _ _ _
    exact (ft_allocGlobal_writeHdr hctx hwf (off := 0) (by decide) hlt hz_not hval_lt
      (by simpa only [↓reduceIte, zero_ne_one] using hpool')).mono
      le_rfl (by
        rintro _ _ ⟨ha, hb, hc, hd, he, hf, hg⟩
        exact ⟨ha, hb, hc, hd, he, hf, by simpa only [Nat.add_zero] using hg⟩)

/-! ## Section 3: `vbaLinkNewPageGenProg_framedTriple` -/

private theorem vba_link_c_lt_pLocal {w : ℕ} {vp : VBAParams} (henv : VBAEnv w vp)
    {c : ℕ} (hc : c ≤ vbaCMax vp.frp.b) :
    1 + c < vbaPLocal vp.ell := by
  have h1 := henv.ell_ge
  have h2 := henv.sixtyFour_mul_b_le_two_pow_ell
  have h4 : 4 ≤ 2 ^ vp.ell := (by decide : 4 ≤ 2 ^ 2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hc_ell : 1 + c < 2 ^ vp.ell := by
    unfold vbaCMax at hc
    omega
  exact hc_ell.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem vba_pgoff_idx_ne {pL fc₁ lp₁ fc₂ lp₂ : ℕ}
    (hlp₁ : lp₁ < pL) (hlp₂ : lp₂ < pL) (hne : (fc₁, lp₁) ≠ (fc₂, lp₂)) :
    fc₁ * pL + lp₁ ≠ fc₂ * pL + lp₂ := by
  by_cases hfc : fc₁ = fc₂
  · subst hfc
    have hlp : lp₁ ≠ lp₂ := fun h => hne (by rw [h])
    omega
  · rcases lt_or_gt_of_ne hfc with hlt | hlt
    · have hle : fc₂ * pL ≤ fc₂ * pL + lp₂ := Nat.le_add_right _ _
      exact Nat.ne_of_lt ((Nat.mul_comm fc₁ pL ▸
        Nat.mul_add_lt_mul_of_lt_of_lt hlt hlp₁).trans_le hle)
    · have hle : fc₁ * pL ≤ fc₁ * pL + lp₁ := Nat.le_add_right _ _
      exact Nat.ne_of_gt ((Nat.mul_comm fc₂ pL ▸
        Nat.mul_add_lt_mul_of_lt_of_lt hlt hlp₂).trans_le hle)

private theorem vba_aux2_preserve {vp : VBAParams} {frontier : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp frontier) {fc newLocP : ℕ} (val : ℕ)
    (hfc : fc < vp.numCubbies) (hnewL : newLocP < vbaPLocal vp.ell) (mem : ℕ → ℕ) :
    let m' := writePacked (vp.frp.base + vp.offAux + 2 * vp.regWords) (vbaPtrBits vp) vp.frp.w
      mem (fc * vbaPLocal vp.ell + newLocP) val
    (∀ off < 2, m' (vp.frp.base + 16 + 2 * vp.instIdx + off) =
      mem (vp.frp.base + 16 + 2 * vp.instIdx + off)) ∧
    (∀ sc < vbaNumSc vp, vbaScDir vp m' sc = vbaScDir vp mem sc) ∧
    (∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell), vbaAux1 vp m' idx = vbaAux1 vp mem idx) ∧
    (∀ fc' < vp.numCubbies, ∀ lp < vbaPLocal vp.ell, (fc', lp) ≠ (fc, newLocP) →
      vbaPageGOff vp m' fc' lp = vbaPageGOff vp mem fc' lp) ∧
    (∀ g < vp.maxPages, ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
      vbaReadPageSlice vp m' (vp.instIdx * vp.maxPages + g) bOff len =
        vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + g) bOff len) := by
  have hgIdx : fc * vbaPLocal vp.ell + newLocP < vp.numCubbies * vbaPLocal vp.ell :=
    vba_pgoff_idx_lt hfc hnewL
  refine ⟨fun off hoff => vba_hdr_of_write_aux hctx.env hctx.disj hoff mem,
    fun sc hsc => ?_, fun idx hidx => ?_,
    fun fc' _ lp hlp hne => readPacked_writePacked_of_ne hctx.env.w_pos mem
      (vba_pgoff_idx_ne hlp hnewL hne) _,
    fun g hg bOff len hb => vba_readSlice_of_write_aux hctx.env.w_pos hctx.disj (r := 2)
      (by decide) hgIdx hctx.env.pgoff_le_reg hg (Nat.le_trans (Nat.le_add_right _ _) hb) mem⟩
  · have h := vba_readPacked_diff_aux hctx.env.w_pos (r₁ := 2) (r₂ := 0) (val := val)
      (by decide) hgIdx hctx.env.pgoff_le_reg hsc hctx.env.dir_le_reg mem
    rwa [Nat.zero_mul, Nat.add_zero] at h
  · have h := vba_readPacked_diff_aux hctx.env.w_pos (r₁ := 2) (r₂ := 1) (val := val)
      (by decide) hgIdx hctx.env.pgoff_le_reg hidx hctx.env.aux1_le_reg mem
    rwa [Nat.one_mul] at h

private theorem vba_link_aux_lt {w : ℕ} {vp : VBAParams} (henv : VBAEnv w vp)
    {fc c cnt oldTail newLocP : ℕ} (hfc : fc < vp.numCubbies) (hc : c ≤ vbaCMax vp.frp.b)
    (hcnt : cnt + 1 < 2 ^ (6 * vp.ell)) (hold : oldTail < vbaPLocal vp.ell)
    (hnewL : newLocP < vbaPLocal vp.ell) :
    1 + c < vbaPLocal vp.ell ∧
      fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + newLocP <
        vp.numCubbies * (2 * vbaPLocal vp.ell) ∧
      fc * (2 * vbaPLocal vp.ell) + 1 + c < vp.numCubbies * (2 * vbaPLocal vp.ell) ∧
      fc * (2 * vbaPLocal vp.ell) + 1 + c ≠
        fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + newLocP ∧
      oldTail < 2 ^ (10 * vp.ell) ∧
      cnt + 1 + newLocP * 2 ^ (6 * vp.ell) < 2 ^ (10 * vp.ell) := by
  have hell := henv.ell_ge
  have h1c := vba_link_c_lt_pLocal henv hc
  have hfc2 := vbaFc2_lt (pLocal := vbaPLocal vp.ell) hfc
  have hcls_val : cnt + 1 + newLocP * 2 ^ (6 * vp.ell) < 2 ^ (10 * vp.ell) := by
    rw [show 10 * vp.ell = 6 * vp.ell + 4 * vp.ell by omega, Nat.mul_comm newLocP]
    exact Nat.add_two_pow_mul_lt hcnt hnewL
  exact ⟨h1c, by omega, vbaAux1_cls_idx_lt henv.ell_ge henv.b_le_pow_div hfc hc, by omega,
    hold.trans (Nat.pow_lt_pow_right (by decide) (by omega)), hcls_val⟩

/-- `Memory.FramedTriple` (`cost = 12`, frame `vbaOwnedWords vp`) for `vbaLinkNewPageGenProg`:
links newly allocated `(newLocP, newGOff)` into `Aux1`/`Aux2` for class `(fc, c)`, updating
`metaIdx`, `vbaPageGOff vp _ fc newLocP`, and `clsIdx`, while preserving headers, `vbaScDir`,
`SlotMeta` slices, and all disjoint `vbaAux1` and `vbaPageGOff` entries. -/
theorem vbaLinkNewPageGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {fc c cnt oldTail newLocP newGOff : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies) (hc : c ≤ vbaCMax vp.frp.b)
    (hcnt : cnt + 1 < 2 ^ (6 * vp.ell)) (hold : oldTail < vbaPLocal vp.ell)
    (hnewL : newLocP < vbaPLocal vp.ell) (hnewG : newGOff < vp.maxPages) :
    Memory.FramedTriple vp.frp.w s
      (vbaLinkNewPageGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.maxPages, fc, c, cnt, oldTail, newLocP, newGOff⟩)
      12 (vbaOwnedWords vp) fun _ t =>
        let hdrIdx := fc * (2 * vbaPLocal vp.ell)
        let metaIdx := hdrIdx + vbaPLocal vp.ell + newLocP
        let clsIdx := hdrIdx + 1 + c
        VBAModifiesOnly vp s t ∧ Memory.WellFormed vp.frp.w t ∧
        vbaAux1 vp t.mem metaIdx = oldTail ∧
        vbaAux1 vp t.mem clsIdx = cnt + 1 + newLocP * 2 ^ (6 * vp.ell) ∧
        vbaPageGOff vp t.mem fc newLocP = newGOff ∧
        (∀ off < 2, t.mem (vp.frp.base + 16 + 2 * vp.instIdx + off) =
          s.mem (vp.frp.base + 16 + 2 * vp.instIdx + off)) ∧
        (∀ sc < vbaNumSc vp, vbaScDir vp t.mem sc = vbaScDir vp s.mem sc) ∧
        (∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell), idx ≠ metaIdx → idx ≠ clsIdx →
          vbaAux1 vp t.mem idx = vbaAux1 vp s.mem idx) ∧
        (∀ fc' < vp.numCubbies, ∀ lp < vbaPLocal vp.ell, (fc', lp) ≠ (fc, newLocP) →
          vbaPageGOff vp t.mem fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
        (∀ g < vp.maxPages, ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
          vbaReadPageSlice vp t.mem (vp.instIdx * vp.maxPages + g) bOff len =
            vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len) := by
  obtain ⟨h10w, hptr_w, _⟩ := vbaEnv_arith hctx.env
  obtain ⟨h1c_pl, hmeta_lt, hcls_lt, hcls_ne, hold10, hcls_val⟩ :=
    vba_link_aux_lt hctx.env hfc hc hcnt hold hnewL
  have hgIdx_lt := vba_pgoff_idx_lt hfc hnewL
  obtain ⟨hm1, hwf1, hft1⟩ := ft_writeAuxBundle hctx hwf (r := 1)
    (N := vp.numCubbies * (2 * vbaPLocal vp.ell)) (k := 10 * vp.ell)
    (idx := fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + newLocP) (val := oldTail)
    (by decide) h10w.le hmeta_lt hctx.env.aux1_le_reg
  rw [Nat.one_mul] at hm1 hwf1 hft1
  set m1 := writePacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w s.mem
    (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + newLocP) oldTail
  have hov1 := vba_aux1_write_frame hctx (mem := s.mem) (v := oldTail) hmeta_lt
  have hctx1 := hctx.of_mod hm1
  obtain ⟨hm2, hwf2, hft2⟩ := ft_writeAuxBundle hctx1 hwf1 (r := 2)
    (N := vp.numCubbies * vbaPLocal vp.ell) (k := vbaPtrBits vp)
    (idx := fc * vbaPLocal vp.ell + newLocP) (val := newGOff)
    (by decide) hptr_w.le hgIdx_lt hctx.env.pgoff_le_reg
  set m2 := writePacked (vp.frp.base + vp.offAux + 2 * vp.regWords) (vbaPtrBits vp) vp.frp.w m1
    (fc * vbaPLocal vp.ell + newLocP) newGOff
  obtain ⟨h2_hdr, h2_sc, h2_aux1, h2_pg, h2_sl⟩ := vba_aux2_preserve hctx1 newGOff hfc hnewL m1
  have hctx2 := hctx1.of_mod hm2
  obtain ⟨hm3, hwf3, hft3⟩ := ft_writeAuxBundle hctx2 hwf2 (r := 1)
    (N := vp.numCubbies * (2 * vbaPLocal vp.ell)) (k := 10 * vp.ell)
    (idx := fc * (2 * vbaPLocal vp.ell) + 1 + c)
    (val := cnt + 1 + newLocP * 2 ^ (6 * vp.ell))
    (by decide) h10w.le hcls_lt hctx.env.aux1_le_reg
  rw [Nat.one_mul] at hm3 hwf3 hft3
  have hov3 := vba_aux1_write_frame hctx2 (mem := m2)
    (v := cnt + 1 + newLocP * 2 ^ (6 * vp.ell)) hcls_lt
  have hc_lt : c < vbaPLocal vp.ell := by omega
  have hpl_eq : 2 ^ (4 * vp.ell) = vbaPLocal vp.ell := rfl
  have hptr_eq : 64 * vp.frp.b = vbaPtrBits vp := rfl
  rw [vbaLinkNewPageGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, Nat.shiftLeft_eq newLocP, h10w, hfc, hc_lt,
    h1c_pl, show cnt < 2 ^ (6 * vp.ell) by omega, hcnt,
    hold, hnewL, hnewG, and_self, ite_true, hpl_eq, hptr_eq, ← Nat.add_assoc]
  refine Memory.FramedTriple.call_eq (c₂ := 8) hft1 le_rfl
    (Memory.FramedTriple.call_eq (c₂ := 4) hft2 le_rfl (hft3.mono le_rfl ?_))
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨(hm1.trans hm2).trans hm3, hwf3, ?_, ?_, ?_, fun off hoff => ?_, fun sc hsc => ?_,
    fun idx hidx hnm hnc => ?_, fun fc' hfc' lp hlp hne => ?_, fun g hg bOff len hb => ?_⟩
  · exact (hov3.aux1 _ hmeta_lt hcls_ne.symm).trans
      ((h2_aux1 _ hmeta_lt).trans (readPacked_writePacked_self _ _ _ _ _ hold10))
  · exact readPacked_writePacked_self _ _ _ _ _ hcls_val
  · exact (hov3.pageGOff fc hfc newLocP hnewL).trans
      (readPacked_writePacked_self _ _ _ _ _
        (hnewG.trans ((Nat.lt_succ_self _).trans hctx.env.maxPages_succ_lt)))
  · exact (hov3.hdr off hoff).trans ((h2_hdr off hoff).trans (hov1.hdr off hoff))
  · exact (hov3.scDir sc hsc trivial).trans ((h2_sc sc hsc).trans (hov1.scDir sc hsc trivial))
  · exact (hov3.aux1 idx hidx hnc).trans ((h2_aux1 idx hidx).trans (hov1.aux1 idx hidx hnm))
  · exact (hov3.pageGOff fc' hfc' lp hlp).trans
      ((h2_pg fc' hfc' lp hlp hne).trans (hov1.pageGOff fc' hfc' lp hlp))
  · exact (hov3.pageSlice g hg bOff len hb trivial).trans
      ((h2_sl g hg bOff len hb).trans (hov1.pageSlice g hg bOff len hb trivial))

/-! ## Section 4: Non-Vacuous Concrete Witness -/

private theorem vba_zero_witness_setup :
    ∃ (vp : VBAParams) (s : Memory.State),
      VBAWriteCtx 266369 vp s.frontier ∧ Memory.WellFormed 266369 s ∧
      0 < vp.maxPages ∧ 0 < vp.numCubbies ∧ (∀ a, s.mem a = 0) ∧
      (∀ idx, vbaAux1 vp s.mem idx = 0) := by
  obtain ⟨vp, sw, ⟨henv, _, hfrA, hfrM⟩, hwf0, h32_aux, hmeta_eq, hmax_pos, hcub_pos⟩ :=
    VBAPre.exists_witness
  have hwfZ : ∀ {w : ℕ}, Memory.WellFormed w sw → Memory.WellFormed w ⟨fun _ => 0, sw.frontier⟩ :=
    fun h => ⟨h.frontier_fits, fun _ => Nat.two_pow_pos _⟩
  exact ⟨vp, ⟨fun _ => 0, sw.frontier⟩, ⟨henv, ⟨by omega, by omega, Or.inl (by omega)⟩, hfrA, hfrM⟩,
    hwfZ hwf0, hmax_pos, hcub_pos, fun _ => rfl,
    fun idx =>
      readPacked_eq_zero_of_zero_range henv.w_pos (Nat.lt_succ_self idx) (fun _ _ _ => rfl)⟩

private example : ∃ (vp : VBAParams) (s : Memory.State),
    VBAWriteCtx 266369 vp s.frontier ∧ Memory.WellFormed 266369 s ∧
    Memory.FramedTriple 266369 s
      (do
        let newLocP ← vbaAllocLocalPageGenProg
          ⟨vp.frp.base, vp.offAux + vp.regWords, vp.ell, vp.frp.w, vp.numCubbies, 0⟩
        let newGOff ← vbaAllocGlobalPageGenProg
          ⟨vp.frp.base + 16 + 2 * vp.instIdx, vp.frp.base + vp.offMeta, vp.frp.w,
            vbaPageBits vp.ell, vp.instIdx * vp.maxPages, vp.maxPages, vbaPtrBits vp⟩
        vbaLinkNewPageGenProg
          ⟨vp.frp.base, vp.offAux, vp.regWords, vp.frp.w, vp.frp.b, vp.ell,
            vp.numCubbies, vp.maxPages, 0, 1, 0, 0, newLocP, newGOff⟩)
      24 (vbaOwnedWords vp) fun _ t =>
        VBAModifiesOnly vp s t ∧ Memory.WellFormed 266369 t ∧
        vbaAux1 vp t.mem (vbaPLocal vp.ell) = 0 ∧
        vbaAux1 vp t.mem 2 = 1 ∧
        vbaPageGOff vp t.mem 0 0 = 0 := by
  obtain ⟨vp, s, hctx, hwf, hmax_pos, hcub_pos, hs0, h0_aux1⟩ := vba_zero_witness_setup
  have henv := hctx.env
  have hpoolL : PoolInv (vbaPLocal vp.ell) ∅
      (vbaAux1 vp s.mem (0 * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s.mem (0 * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s.mem
        (0 * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell) := by
    simp only [h0_aux1, Nat.zero_mod, Nat.zero_div]
    exact PoolInv.empty (vbaPLocal vp.ell) _
  have hpoolG : PoolInv vp.maxPages ∅ (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem) := by
    simp only [hs0]
    exact PoolInv.empty vp.maxPages _
  have h1c : 1 ≤ vbaCMax vp.frp.b := by
    unfold vbaCMax
    omega
  have hctxW : VBAWriteCtx vp.frp.w vp s.frontier := henv.w_eq ▸ hctx
  have hwfW : Memory.WellFormed vp.frp.w s := henv.w_eq ▸ hwf
  have hft1 := vbaAllocLocalPageGenProg_framedTriple hctxW hwfW hcub_pos hpoolL (Nat.two_pow_pos _)
  refine ⟨vp, s, hctx, hwf, ?_⟩
  rw [← henv.w_eq]
  refine Memory.FramedTriple.call (c₂ := 16) hft1 le_rfl fun newLocP s1 h1 _ => ?_
  obtain ⟨hnewL_eq, hnewL, _, hm1_mod, hwf1, hov1, _⟩ := h1
  have hctx1 : VBAWriteCtx vp.frp.w vp s1.frontier := hctxW.of_mod hm1_mod
  obtain ⟨_, _, hptr_pg⟩ := vbaEnv_arith henv
  have hhdr0 : s1.mem (vp.frp.base + 16 + 2 * vp.instIdx) =
      s.mem (vp.frp.base + 16 + 2 * vp.instIdx) := by
    simpa only [Nat.add_zero] using hov1.hdr 0 (by decide)
  have hpoolG1 : PoolInv vp.maxPages ∅ (s1.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s1.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s1.mem) := by
    rw [hhdr0, hov1.hdr 1 (by decide)]
    exact hpoolG.congr_next (fun g hg _ => (hov1.pageSlice g (hg.trans_le hpoolG.bp_le) 0
      (vbaPtrBits vp) ((Nat.zero_add _).le.trans hptr_pg) trivial).symm)
  have hft2 := vbaAllocGlobalPageGenProg_framedTriple hctx1 hwf1 hpoolG1 hmax_pos
  refine Memory.FramedTriple.call (c₂ := 12) hft2 le_rfl fun newGOff s2 h2 _ => ?_
  obtain ⟨hnewG_eq, hnewG, _, hm2_mod, hwf2, _, _⟩ := h2
  have hcnt1 : 0 + 1 < 2 ^ (6 * vp.ell) := by
    have := henv.ell_ge
    exact Nat.one_lt_two_pow (by omega)
  have hft3 := vbaLinkNewPageGenProg_framedTriple (hctx1.of_mod hm2_mod) hwf2 hcub_pos h1c hcnt1
    (Nat.two_pow_pos _) hnewL hnewG
  refine hft3.mono le_rfl ?_
  rintro _ t ⟨hm3_mod, hwf3, hmeta_eq', hcls_eq', hpg_eq', _⟩
  have hnl0 : newLocP = 0 := by
    simpa only [h0_aux1, Nat.zero_mod, Nat.zero_div, ite_true] using hnewL_eq
  have hng0 : newGOff = 0 := by
    have hh0 := hhdr0.trans (hs0 _)
    have hh1 := (hov1.hdr 1 (by decide)).trans (hs0 _)
    simpa only [hh0, hh1, ite_self] using hnewG_eq
  refine ⟨(hm1_mod.trans hm2_mod).trans hm3_mod, hwf3, ?_, ?_, ?_⟩
  · simpa only [Nat.zero_mul, Nat.zero_add, hnl0, Nat.add_zero] using hmeta_eq'
  · simpa only [Nat.zero_mul, Nat.zero_add, hnl0] using hcls_eq'
  · simpa only [hnl0, hng0] using hpg_eq'

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
