/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveStep
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega

/-!
# Swap-Compacted Dynamic `VarBitArray` Core Remove Specification

Composes the stage contracts from `VarBitArrayRemoveStep` into full `Memory.FramedTriple`
specifications for `vbaFinishRemoveClassGenProg` and `vbaRemoveCoreGenProg`, establishing
full `VarBitArrayRep` preservation across swap-compaction removal of a logical sub-chunk `sc` and
monotonicity of `vbaActivePageCount`.

## Main results
* `vba_slot_page_mem`, `vba_tail_page_mem`, `vba_pageGOff_inj_cls`: shared `VBACubbySpec`
  slot-page membership, tail-page membership, and cross-cubby/cross-class `vbaPageGOff`
  injectivity lemmas reused across removal and insertion.
* `vbaFinishRemoveClassGenProg_framedTriple`: `Memory.FramedTriple` specification for
  `vbaFinishRemoveClassGenProg` with `memoryCost ≤ 22` over `vbaOwnedWords vp`, preserving
  `Memory.WellFormed` and `PoolInv` on both the cubby-local and global free-page pools.
* `vbaRemoveCoreGenProg_framedTriple`: `Memory.FramedTriple` specification for
  `vbaRemoveCoreGenProg` with `memoryCost ≤ 44` over `vbaOwnedWords vp`, preserving
  `Memory.WellFormed`, `VBAModifiesOnly vp`,
  `VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0))`, and monotonicity of
  `vbaActivePageCount vp`.

## Implementation notes
* Closed `private example` witnesses at the bottom exercise both
  `vbaFinishRemoveClassGenProg_framedTriple` (non-empty keep branch) and
  `vbaRemoveCoreGenProg_framedTriple` at `w = 266369`. -/

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory Finset
open Cslib.DataStructure.Dictionary.KickTree BitPackedArray FourRussians IntrusiveDListPool
  MiniArraySlice

/-! ## Section 1: List, Division, `ClassPageChain`, and Arithmetic Helpers -/

private theorem mem_dropLast_iff_of_nodup {L : List ℕ} {x : ℕ} (hnd : L.Nodup) (hne : L ≠ []) :
    x ∈ L.dropLast ↔ x ∈ L ∧ x ≠ L.getD (L.length - 1) 0 := by
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos),
    Option.getD_some, ← List.getLast_eq_getElem hne]
  exact ⟨fun hx => ⟨List.dropLast_subset L hx, List.Pairwise.rel_dropLast_getLast hnd hx⟩,
    fun ⟨hx, hnx⟩ => List.mem_dropLast_of_mem_of_ne_getLast hx hnx⟩

private theorem ClassPageChain.dropLast {prevOf : ℕ → ℕ} :
    ∀ {L : List ℕ} {tailLoc : ℕ}, 2 ≤ L.length → ClassPageChain prevOf L tailLoc →
      ClassPageChain prevOf L.dropLast (prevOf (L.getD (L.length - 1) 0))
  | [], _, h, _ => (Nat.not_le_of_gt (by decide : 0 < 2) h).elim
  | [_], _, h, _ => (Nat.not_le_of_gt (by decide : 1 < 2) h).elim
  | [_, _], _, _, ⟨_, hprev⟩ => hprev
  | _ :: p₁ :: p₂ :: ps, _tailLoc, _, ⟨hch, hprev⟩ =>
    ⟨ClassPageChain.dropLast (L := p₁ :: p₂ :: ps) (by
        simp only [List.length_cons]
        omega) hch, hprev⟩

private theorem pred_div_eq_ceil_div_sub_one {cnt cap : ℕ} (hcnt : 0 < cnt) (hcap : 0 < cap) :
    1 ≤ (cnt + cap - 1) / cap ∧ (cnt - 1) / cap = (cnt + cap - 1) / cap - 1 := by
  have heq : cnt + cap - 1 = (cnt - 1) + cap := by omega
  rw [heq, Nat.add_div_right _ hcap]
  exact ⟨Nat.le_add_left 1 _, (Nat.add_sub_cancel _ 1).symm⟩

private theorem ceil_div_pred_of_mod_eq_zero {cnt cap : ℕ} (hcnt : 0 < cnt) (hcap : 0 < cap)
    (heq : (cnt - 1) % cap = 0) :
    ((cnt - 1) + cap - 1) / cap + 1 = (cnt + cap - 1) / cap := by
  have ⟨hge, hpd⟩ := pred_div_eq_ceil_div_sub_one hcnt hcap
  have h1 := Nat.add_sub_one_div_eq_ite (a := cnt - 1) hcap
  simp only [heq, Nat.lt_irrefl, ↓reduceIte] at h1
  omega

/-- Active-slot page membership, global-pool membership, and slab bit-end bound extracted from
`VBACubbySpec` for any slot `k` below class `(fc, c)`'s active count. -/
public theorem vba_slot_page_mem {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ} {fc c k : ℕ}
    (hcub : VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) :
    let slabW := vbaSlabBits vp.ell c
    let cap := vbaPageBits vp.ell / slabW
    let lp := (locPagesOf fc c).getD (k / cap) 0
    k / cap < (locPagesOf fc c).length ∧ lp ∈ locPagesOf fc c ∧
      lp ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset) ∧
      vbaPageGOff vp mem fc lp ∈ activeGlob ∧
      (k % cap) * slabW + slabW ≤ vbaPageBits vp.ell := by
  intro slabW cap lp
  obtain ⟨_, _, _, _, hact_inG, _, hcls⟩ := hcub
  obtain ⟨hcap, _, _, _, _, hlen, _, _, _⟩ := hcls c hc_in
  have hdiv : k / cap < (locPagesOf fc c).length :=
    hlen.symm ▸ Nat.div_lt_add_sub_one_div hk hcap
  have hmem : lp ∈ locPagesOf fc c := List.getD_mem 0 hdiv
  have hact : lp ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
      (fun c' => (locPagesOf fc c').toFinset) :=
    Finset.mem_biUnion.mpr ⟨c, hc_in, List.mem_toFinset.mpr hmem⟩
  exact ⟨hdiv, hmem, hact, hact_inG _ hact, vbaSlabBit_le_pageBits (Nat.mod_lt k hcap)⟩

/-- Non-empty class tail-page lookup, local-pool membership, and global-pool membership extracted
from `VBACubbySpec`. -/
public theorem vba_tail_page_mem {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ} {fc c : ℕ}
    (hcub : VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hcnt_pos : 0 < vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) :
    let tail := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell)
    0 < (locPagesOf fc c).length ∧
      (locPagesOf fc c).getD ((locPagesOf fc c).length - 1) 0 = tail ∧
      tail ∈ locPagesOf fc c ∧
      tail ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset) ∧
      vbaPageGOff vp mem fc tail ∈ activeGlob := by
  intro tail
  obtain ⟨_, _, _, _, hact_inG, _, hcls⟩ := hcub
  obtain ⟨hcap, _, _, _, _, hlen, _, hch, _⟩ := hcls c hc_in
  have hlen_pos : 0 < (locPagesOf fc c).length :=
    hlen.symm ▸ (pred_div_eq_ceil_div_sub_one hcnt_pos hcap).1
  have hlast : (locPagesOf fc c).getD ((locPagesOf fc c).length - 1) 0 = tail :=
    ClassPageChain.getD_last (List.ne_nil_of_length_pos hlen_pos) hch
  have hmem : tail ∈ locPagesOf fc c := hlast ▸ List.getD_mem 0 (Nat.sub_lt hlen_pos Nat.one_pos)
  have hact : tail ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
      (fun c' => (locPagesOf fc c').toFinset) :=
    Finset.mem_biUnion.mpr ⟨c, hc_in, List.mem_toFinset.mpr hmem⟩
  exact ⟨hlen_pos, hlast, hmem, hact, hact_inG _ hact⟩

/-- Injectivity of `vbaPageGOff` across all active `(fc, c, lp)` triples under `VBACubbySpec` and
cross-cubby global-page disjointness. -/
public theorem vba_pageGOff_inj_cls {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ}
    (hcub : ∀ fc < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
      ∀ lp₁ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
        (fun c' => (locPagesOf fc₁ c').toFinset),
      ∀ lp₂ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
        (fun c' => (locPagesOf fc₂ c').toFinset),
        vbaPageGOff vp mem fc₁ lp₁ ≠ vbaPageGOff vp mem fc₂ lp₂)
    {fc₁ fc₂ c₁ c₂ lp₁ lp₂ : ℕ} (hfc₁ : fc₁ < vp.numCubbies) (hfc₂ : fc₂ < vp.numCubbies)
    (hc₁ : c₁ ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hc₂ : c₂ ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hlp₁ : lp₁ ∈ locPagesOf fc₁ c₁) (hlp₂ : lp₂ ∈ locPagesOf fc₂ c₂)
    (heq : vbaPageGOff vp mem fc₁ lp₁ = vbaPageGOff vp mem fc₂ lp₂) :
    fc₁ = fc₂ ∧ c₁ = c₂ ∧ lp₁ = lp₂ := by
  have hact : ∀ {fc c lp}, c ∈ Finset.Icc 1 (vbaCMax vp.frp.b) → lp ∈ locPagesOf fc c →
      lp ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset) :=
    fun hc hlp => Finset.mem_biUnion.mpr ⟨_, hc, List.mem_toFinset.mpr hlp⟩
  have hfc_eq : fc₁ = fc₂ := by_contra fun hne =>
    hdisjG fc₁ hfc₁ fc₂ hfc₂ hne lp₁ (hact hc₁ hlp₁) lp₂ (hact hc₂ hlp₂) heq
  subst hfc_eq
  obtain ⟨_, _, _, hdisjL, _, hinjG, _⟩ := hcub fc₁ hfc₁
  have hlp_eq := hinjG lp₁ (hact hc₁ hlp₁) lp₂ (hact hc₂ hlp₂) heq
  have hc_eq : c₁ = c₂ := by_contra fun hne =>
    Finset.disjoint_left.mp (hdisjL c₁ hc₁ c₂ hc₂ hne)
      (List.mem_toFinset.mpr hlp₁) (List.mem_toFinset.mpr (hlp_eq ▸ hlp₂))
  exact ⟨rfl, hc_eq, hlp_eq⟩

/-! ## Section 2: `vbaFinishRemoveClassGenProg` Contract -/

private theorem vba_freeGlobalPage_views {vp : VBAParams} {s₁ s₂ : Memory.State} {tailGOff : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s₁.frontier) (htg_lt : tailGOff < vp.maxPages)
    (hs₂ : s₂.mem = Function.update
      (writeBitSlice (vp.frp.base + vp.offMeta)
        (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff) 0)
        (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff) 0)
        (vbaPtrBits vp) vp.frp.w s₁.mem (s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx)))
      (vp.frp.base + 16 + 2 * vp.instIdx) (tailGOff + 1)) :
    (∀ r ≤ 2, ∀ N k idx, idx < N → packedWords N k vp.frp.w ≤ vp.regWords →
      readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w s₂.mem idx =
        readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w s₁.mem idx) ∧
    (∀ g < vp.maxPages, g ≠ tailGOff → ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
      vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g) bOff len =
        vbaReadPageSlice vp s₁.mem (vp.instIdx * vp.maxPages + g) bOff len) := by
  have hptr_pg := (vbaEnv_arith hctx.env).2.2
  refine ⟨fun r hr N k idx hidx hpw => ?_, fun g hg hne bOff len hb => ?_⟩
  · rw [hs₂]
    exact (Nat.add_zero (vp.frp.base + 16 + 2 * vp.instIdx) ▸
      vba_readPacked_of_write_hdr hctx.env hctx.disj (off := 0) (r := r) (k := k)
        (idx := idx) (val := tailGOff + 1) (by decide) _).trans
      (vba_readPacked_of_write_slice hctx.env.w_pos hctx.disj htg_lt (Nat.zero_le _)
        hr hidx hpw s₁.mem)
  · rw [hs₂]
    exact (Nat.add_zero (vp.frp.base + 16 + 2 * vp.instIdx) ▸
      vba_readSlice_of_write_hdr hctx.env hctx.disj (off := 0) (gOff := g) (bitOff := bOff)
        (len := len) (val := tailGOff + 1) (by decide) _).trans
      (vba_readSlice_of_write_slice_disjoint hctx.env.w_pos (Or.inl hne) hb
        (Nat.zero_add (vbaPtrBits vp) ▸ hptr_pg) s₁.mem)

private theorem vbaFinishRemove_free_post {vp : VBAParams} {s s₁ s₂ : Memory.State}
    {fc c cntNew tailLoc tailGOff : ℕ} {activeLoc activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hfc : fc < vp.numCubbies)
    (hcM : c ≤ vbaCMax vp.frp.b) (htg_act : tailGOff ∈ activeGlob)
    (hpoolG : PoolInv vp.maxPages activeGlob
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem))
    (hmod₁ : VBAModifiesOnly vp s s₁)
    (hpoolL₁ : PoolInv (vbaPLocal vp.ell) (activeLoc.erase tailLoc)
      (vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) /
        vbaPLocal vp.ell))
    (hprev₁ : ∀ lp < vbaPLocal vp.ell,
      vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell =
        vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell)
    (hcls₁ : vbaAux1 vp s₁.mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) =
      if cntNew = 0 then 0 else cntNew +
        (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + tailLoc) %
          vbaPLocal vp.ell) * 2 ^ (6 * vp.ell))
    (hv₁ : VBAOtherViewsEq vp s₁.mem s.mem
      (fun idx => idx ≠ fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + tailLoc ∧
        idx ≠ fc * (2 * vbaPLocal vp.ell) ∧ idx ≠ fc * (2 * vbaPLocal vp.ell) + 1 + c)
      (fun _ => True) (fun _ _ _ => True))
    (hmod₂ : VBAModifiesOnly vp s₁ s₂)
    (hs₂ : s₂.mem = Function.update
      (writeBitSlice (vp.frp.base + vp.offMeta)
        (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff) 0)
        (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + tailGOff) 0)
        (vbaPtrBits vp) vp.frp.w s₁.mem (s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx)))
      (vp.frp.base + 16 + 2 * vp.instIdx) (tailGOff + 1)) :
    let pL := vbaPLocal vp.ell
    let hdrIdx := fc * (2 * pL)
    let clsIdx := hdrIdx + 1 + c
    let metaIdx := hdrIdx + pL + tailLoc
    let prevTail := vbaAux1 vp s.mem metaIdx % pL
    VBAModifiesOnly vp s s₂ ∧
      (∀ lp < pL, vbaAux1 vp s₂.mem (hdrIdx + pL + lp) % pL =
        vbaAux1 vp s.mem (hdrIdx + pL + lp) % pL) ∧
      vbaAux1 vp s₂.mem clsIdx = (if cntNew = 0 then 0 else cntNew + prevTail * 2 ^ (6 * vp.ell)) ∧
      PoolInv pL (activeLoc.erase tailLoc) (vbaAux1 vp s₂.mem hdrIdx % 2 ^ (5 * vp.ell))
        (vbaAux1 vp s₂.mem hdrIdx / 2 ^ (5 * vp.ell))
        (fun lp => vbaAux1 vp s₂.mem (hdrIdx + pL + lp) / pL) ∧
      PoolInv vp.maxPages (activeGlob.erase tailGOff)
        (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx))
        (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s₂.mem) ∧
      (∀ idx < vp.numCubbies * (2 * pL), idx ≠ metaIdx → idx ≠ hdrIdx → idx ≠ clsIdx →
        vbaAux1 vp s₂.mem idx = vbaAux1 vp s.mem idx) ∧
      (∀ sc < vbaNumSc vp, vbaScDir vp s₂.mem sc = vbaScDir vp s.mem sc) ∧
      (∀ fc' < vp.numCubbies, ∀ lp < pL,
        vbaPageGOff vp s₂.mem fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
      (∀ g < vp.maxPages, g ≠ tailGOff → ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
        vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g) bOff len =
          vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len) := by
  intro pL hdrIdx clsIdx metaIdx prevTail
  obtain ⟨_, _, hptr_pg⟩ := vbaEnv_arith hctx.env
  obtain ⟨hr_aux, hsl_free⟩ :=
    vba_freeGlobalPage_views (hctx.of_mod hmod₁) (hpoolG.mem_lt htg_act) hs₂
  have haux1_2 : ∀ idx < vp.numCubbies * (2 * pL), vbaAux1 vp s₂.mem idx = vbaAux1 vp s₁.mem idx :=
    fun idx hidx => by
      simpa only [vbaAux1, Nat.one_mul] using hr_aux 1 (by decide) _ _ idx hidx hctx.env.aux1_le_reg
  have hsc_2 : ∀ sc < vbaNumSc vp, vbaScDir vp s₂.mem sc = vbaScDir vp s₁.mem sc := fun sc hsc => by
    simpa only [vbaScDir, Nat.zero_mul, Nat.add_zero] using
      hr_aux 0 (by decide) _ _ sc hsc hctx.env.dir_le_reg
  have hh0_1 : s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx) =
      s.mem (vp.frp.base + 16 + 2 * vp.instIdx) := Nat.add_zero _ ▸ hv₁.hdr 0 (by decide)
  have hh1_2 : s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1) =
      s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1) := by
    rw [hs₂, Function.update_of_ne (by omega),
      vba_hdr_of_write_slice hctx.env hctx.disj (off := 1) (by decide) s₁.mem]
    exact hv₁.hdr 1 (by decide)
  refine ⟨hmod₁.trans hmod₂,
    fun lp hlp => (haux1_2 _ (vbaAux1_meta_idx_lt hfc hlp)).symm ▸ hprev₁ lp hlp,
    (haux1_2 _ (vbaAux1_cls_idx_lt hctx.env.ell_ge hctx.env.b_le_pow_div hfc hcM)).trans hcls₁,
    ?_, ?_,
    fun idx hidx h1 h2 h3 => (haux1_2 idx hidx).trans (hv₁.aux1 idx hidx ⟨h1, h2, h3⟩),
    fun sc hsc => (hsc_2 sc hsc).trans (hv₁.scDir sc hsc trivial),
    fun fc' hfc' lp hlp =>
      (hr_aux 2 (by decide) _ _ _ (by stride_omega) hctx.env.pgoff_le_reg).trans
        (hv₁.pageGOff fc' hfc' lp hlp),
    fun g hg hne bOff len hb => (hsl_free g hg hne bOff len hb).trans
      (hv₁.pageSlice g hg bOff len hb trivial)⟩
  · rw [haux1_2 _ (Nat.mul_lt_mul_of_pos_right hfc (Nat.mul_pos Nat.two_pos (Nat.two_pow_pos _)))]
    exact hpoolL₁.congr_next fun lp hlp _ => by
      rw [haux1_2 _ (vbaAux1_meta_idx_lt hfc (hlp.trans_le hpoolL₁.bp_le))]
  · rw [hh1_2, hs₂, Function.update_self]
    refine (hpoolG.free htg_act).2.congr_next fun g hg _ => ?_
    by_cases hgg : g = tailGOff
    · subst hgg
      have hhd_lt : s₁.mem (vp.frp.base + 16 + 2 * vp.instIdx) < 2 ^ vbaPtrBits vp :=
        hh0_1 ▸ (hpoolG.freeHead_le.trans_lt (Nat.lt_succ_of_le hpoolG.bp_le)).trans
          hctx.env.maxPages_succ_lt
      rw [Function.update_self, ← hh0_1]
      exact Eq.symm ((Nat.add_zero (vp.frp.base + 16 + 2 * vp.instIdx) ▸
        vba_readSlice_of_write_hdr hctx.env hctx.disj (off := 0) (gOff := g)
          (bitOff := 0) (len := vbaPtrBits vp) (val := g + 1) (by decide) _).trans
        (readBitSlice_writeBitSlice_self _ _ _ _ _ _ hhd_lt))
    · rw [← hs₂, Function.update_of_ne hgg]
      exact ((hsl_free g (hg.trans_le hpoolG.bp_le) hgg 0 (vbaPtrBits vp) (by omega)).trans
        (hv₁.pageSlice g (hg.trans_le hpoolG.bp_le) 0 (vbaPtrBits vp) (by omega) trivial)).symm

/-- `Memory.FramedTriple` specification for `vbaFinishRemoveClassGenProg`: updates class `c`'s
counter/tail descriptor when a slab remains on the current tail page, or recycles `tailLoc` locally
and `tailGOff` globally when the tail page becomes empty, with `memoryCost ≤ 22` over
`vbaOwnedWords vp`. -/
public theorem vbaFinishRemoveClassGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {fc c cntNew tailLoc tailGOff : ℕ} {activeLoc activeGlob : Finset ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hfc : fc < vp.numCubbies) (hc1 : 1 ≤ c) (hcM : c ≤ vbaCMax vp.frp.b)
    (hcntNew : cntNew < 2 ^ (6 * vp.ell)) (htl_act : tailLoc ∈ activeLoc)
    (htg_act : tailGOff ∈ activeGlob)
    (hpoolL : PoolInv (vbaPLocal vp.ell) activeLoc
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s.mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) /
        vbaPLocal vp.ell))
    (hpoolG : PoolInv vp.maxPages activeGlob
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem)) :
    let pL := vbaPLocal vp.ell
    let hdrIdx := fc * (2 * pL)
    let clsIdx := hdrIdx + 1 + c
    let metaIdx := hdrIdx + pL + tailLoc
    let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
    let prevTail := vbaAux1 vp s.mem metaIdx % pL
    Memory.FramedTriple vp.frp.w s
      (vbaFinishRemoveClassGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, fc, c, cntNew, tailLoc, tailGOff⟩)
      22 (vbaOwnedWords vp)
      fun _ s' =>
        Memory.WellFormed vp.frp.w s' ∧
        VBAModifiesOnly vp s s' ∧
        (∀ lp < pL, vbaAux1 vp s'.mem (hdrIdx + pL + lp) % pL =
          vbaAux1 vp s.mem (hdrIdx + pL + lp) % pL) ∧
        (cntNew % cap ≠ 0 →
          vbaAux1 vp s'.mem clsIdx = cntNew + tailLoc * 2 ^ (6 * vp.ell) ∧
          VBAOtherViewsEq vp s'.mem s.mem (· ≠ clsIdx) (fun _ => True) (fun _ _ _ => True)) ∧
        (cntNew % cap = 0 →
          vbaAux1 vp s'.mem clsIdx =
            (if cntNew = 0 then 0 else cntNew + prevTail * 2 ^ (6 * vp.ell)) ∧
          PoolInv pL (activeLoc.erase tailLoc) (vbaAux1 vp s'.mem hdrIdx % 2 ^ (5 * vp.ell))
            (vbaAux1 vp s'.mem hdrIdx / 2 ^ (5 * vp.ell))
            (fun lp => vbaAux1 vp s'.mem (hdrIdx + pL + lp) / pL) ∧
          PoolInv vp.maxPages (activeGlob.erase tailGOff)
            (s'.mem (vp.frp.base + 16 + 2 * vp.instIdx))
            (s'.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1))
            (vbaGlobNext vp.toQuotaCtx s'.mem) ∧
          (∀ idx < vp.numCubbies * (2 * pL), idx ≠ metaIdx → idx ≠ hdrIdx → idx ≠ clsIdx →
            vbaAux1 vp s'.mem idx = vbaAux1 vp s.mem idx) ∧
          (∀ sc < vbaNumSc vp, vbaScDir vp s'.mem sc = vbaScDir vp s.mem sc) ∧
          (∀ fc' < vp.numCubbies, ∀ lp < pL,
            vbaPageGOff vp s'.mem fc' lp = vbaPageGOff vp s.mem fc' lp) ∧
          (∀ g < vp.maxPages, g ≠ tailGOff → ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
            vbaReadPageSlice vp s'.mem (vp.instIdx * vp.maxPages + g) bOff len =
              vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g) bOff len)) := by
  intro pL hdrIdx clsIdx metaIdx cap prevTail
  obtain ⟨h10e, _, _⟩ := vbaEnv_arith hctx.env
  have hcap_pos := (vbaSlabBits_le_pageBits hctx.env hcM).2.2
  have htl_lt := hpoolL.mem_lt htl_act
  have htg_lt := hpoolG.mem_lt htg_act
  rw [vbaFinishRemoveClassGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, h10e, hfc, hc1,
    show c ≤ vp.frp.b / 16 + 1 from hcM,
    show 0 < 2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell) from hcap_pos,
    hcntNew, show tailLoc < 2 ^ (4 * vp.ell) from htl_lt, and_self, ↓reduceIte]
  by_cases hmod0 : cntNew % cap = 0
  · simp only [show cntNew % (2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell)) = 0 from hmod0,
      htg_lt, ↓reduceIte]
    have hrec := (vbaRecycleTailLocalGenProg_framedTriple hctx hwf hfc hcM hcntNew htl_act
      hpoolL).wellFormed hwf
    refine hrec.call subset_rfl (c₂ := 6) fun _ s₁ ⟨⟨hmod₁, hpoolL₁, hprev₁, hcls₁, hv₁⟩, hwf₁⟩
        _ => ?_
    have hfree := (vbaFreeGlobalPageGenProg_framedTriple (hctx.of_mod hmod₁) hwf₁ htg_lt).wellFormed
      hwf₁
    refine hfree.mono le_rfl fun _ s₂ ⟨⟨hmod₂, hs₂⟩, hwf₂⟩ => ?_
    obtain ⟨hmod, hp, hcl, hpl, hpg, ho, hs, hpf, hsl⟩ := vbaFinishRemove_free_post hctx hfc hcM
      htg_act hpoolG hmod₁ hpoolL₁ hprev₁ hcls₁ hv₁ hmod₂ hs₂
    exact ⟨hwf₂, hmod, hp, fun hne => (hne hmod0).elim, fun _ => ⟨hcl, hpl, hpg, ho, hs, hpf, hsl⟩⟩
  · simp only [show ¬(cntNew % (2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell)) = 0) from hmod0,
      ↓reduceIte, Nat.shiftLeft_eq]
    have hcls_lt := vbaAux1_cls_idx_lt hctx.env.ell_ge hctx.env.b_le_pow_div hfc hcM
    have hc_lt_pL : 1 + c < pL := vbaOneAddC_lt_pL hctx.env hcM
    obtain ⟨hmod, hwf', hft⟩ :=
      ft_writeAux1 hctx hwf (idx := clsIdx) hcls_lt (val := cntNew + tailLoc * 2 ^ (6 * vp.ell))
    refine hft.mono (by decide) fun _ s' ⟨_, hs'⟩ => ?_
    subst hs'
    exact ⟨hwf', hmod,
      fun lp _ => congrArg (· % pL) (readPacked_writePacked_of_ne hctx.env.w_pos s.mem
        (show hdrIdx + pL + lp ≠ hdrIdx + 1 + c by omega) _),
      fun _ => ⟨readPacked_writePacked_self _ _ _ _ _ (vbaCls_pack_lt hcntNew htl_lt),
        vba_aux1_write_frame hctx hcls_lt⟩,
      fun h0 => (hmod0 h0).elim⟩

/-! ## Section 3: `VarBitArrayRep` Preservation Helpers -/

private abbrev rmFc (vp : VBAParams) (sc : ℕ) : ℕ := sc / vbaScPerCubby vp
private abbrev rmLocSc (vp : VBAParams) (sc : ℕ) : ℕ := sc % vbaScPerCubby vp
private abbrev rmC (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ := vbaScDir vp mem sc % 2 ^ vp.ell
private abbrev rmLocP0 (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  (vbaScDir vp mem sc / 2 ^ vp.ell) % vbaPLocal vp.ell
private abbrev rmSl0 (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  (vbaScDir vp mem sc / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
private abbrev rmCap (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaPageBits vp.ell / vbaSlabBits vp.ell (rmC vp mem sc)
private abbrev rmCnt (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaAux1 vp mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + rmC vp mem sc) % 2 ^ (6 * vp.ell)
private abbrev rmTailLoc (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaAux1 vp mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + rmC vp mem sc) / 2 ^ (6 * vp.ell)
private abbrev rmTailGOff (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaPageGOff vp mem (rmFc vp sc) (rmTailLoc vp mem sc)
private abbrev rmTailSlab (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + rmTailGOff vp mem sc)
    (((rmCnt vp mem sc - 1) % rmCap vp mem sc) * vbaSlabBits vp.ell (rmC vp mem sc))
    (vbaSlabBits vp.ell (rmC vp mem sc))
private abbrev rmTailOwn (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  rmTailSlab vp mem sc / 2 ^ (40 * rmC vp mem sc)
private abbrev rmPoolL (vp : VBAParams) (locPagesOf : ℕ → ℕ → List ℕ) (fc : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset)
private abbrev rmLocPagesOf' (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ)
    (locPagesOf : ℕ → ℕ → List ℕ) (fc' c' : ℕ) : List ℕ :=
  if (rmCnt vp mem sc - 1) % rmCap vp mem sc = 0 ∧ fc' = rmFc vp sc ∧ c' = rmC vp mem sc then
    (locPagesOf (rmFc vp sc) (rmC vp mem sc)).dropLast
  else locPagesOf fc' c'
private theorem rmLocPagesOf'_sub (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ)
    (locPagesOf : ℕ → ℕ → List ℕ) (fc' c' : ℕ) :
    (rmLocPagesOf' vp mem sc locPagesOf fc' c').toFinset ⊆ (locPagesOf fc' c').toFinset := by
  intro x hx
  dsimp only [rmLocPagesOf'] at hx
  split_ifs at hx with hcond
  · obtain ⟨_, rfl, rfl⟩ := hcond
    exact List.mem_toFinset.mpr ((List.dropLast_sublist _).subset (List.mem_toFinset.mp hx))
  · exact hx
private theorem rmPoolL_sub (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ)
    (locPagesOf : ℕ → ℕ → List ℕ) (fc' : ℕ) :
    rmPoolL vp (rmLocPagesOf' vp mem sc locPagesOf) fc' ⊆ rmPoolL vp locPagesOf fc' :=
  fun _ hx => let ⟨c', hc', hx'⟩ := Finset.mem_biUnion.mp hx
    Finset.mem_biUnion.mpr ⟨c', hc', rmLocPagesOf'_sub vp mem sc locPagesOf fc' c' hx'⟩
private abbrev rmActiveGlob' (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ)
    (activeGlob : Finset ℕ) : Finset ℕ :=
  if (rmCnt vp mem sc - 1) % rmCap vp mem sc = 0 then
    activeGlob.erase (rmTailGOff vp mem sc)
  else activeGlob

private structure RemoveStep (vp : VBAParams) (arr : ℕ → MiniArray ℕ vp.G)
    (s s₂ s₃ : Memory.State) (locPagesOf : ℕ → ℕ → List ℕ) (activeGlob : Finset ℕ)
    (sc k₀ : ℕ) : Prop where
  env : VBAEnv vp.frp.w vp
  hsc : sc < vbaNumSc vp
  hsz : ∀ sc' < vbaNumSc vp, vp.G + nibblePref (arr sc') vp.G ≤ vp.frp.b / 2
  hfwd : VBAFwdSpec vp arr locPagesOf s.mem
  hpoolG : PoolInv vp.maxPages activeGlob
    (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
    (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem)
  hcub : ∀ fc' < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob s.mem fc'
  hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
    ∀ lp₁ ∈ rmPoolL vp locPagesOf fc₁, ∀ lp₂ ∈ rmPoolL vp locPagesOf fc₂,
      vbaPageGOff vp s.mem fc₁ lp₁ ≠ vbaPageGOff vp s.mem fc₂ lp₂
  hcardG : #activeGlob = ∑ fc' ∈ Finset.range vp.numCubbies,
    ∑ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b), (locPagesOf fc' c').length
  hhOld_lt : vbaScDir vp s.mem sc < 2 ^ (8 * vp.ell)
  hc1 : 1 ≤ rmC vp s.mem sc
  hcM : rmC vp s.mem sc ≤ vbaCMax vp.frp.b
  hk0_lt : k₀ < rmCnt vp s.mem sc
  hlp0_eq : rmLocP0 vp s.mem sc =
    (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).getD (k₀ / rmCap vp s.mem sc) 0
  hsl0_eq : rmSl0 vp s.mem sc = k₀ % rmCap vp s.mem sc
  hhOld_pack : vbaScDir vp s.mem sc = rmC vp s.mem sc +
    rmLocP0 vp s.mem sc * 2 ^ vp.ell + rmSl0 vp s.mem sc * 2 ^ (5 * vp.ell)
  hown_k0 : vbaReadPageSlice vp s.mem
      (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc))
      (rmSl0 vp s.mem sc * vbaSlabBits vp.ell (rmC vp s.mem sc))
      (vbaSlabBits vp.ell (rmC vp s.mem sc)) / 2 ^ (40 * rmC vp s.mem sc) = rmLocSc vp sc
  hsw_clr : vbaScDir vp s₂.mem sc = 0
  hsw_swap :
    let slabW := vbaSlabBits vp.ell (rmC vp s.mem sc)
    rmTailOwn vp s.mem sc ≠ rmLocSc vp sc →
      vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages +
          vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc))
        (rmSl0 vp s.mem sc * slabW) slabW = rmTailSlab vp s.mem sc ∧
      vbaScDir vp s₂.mem (rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc) =
        vbaScDir vp s.mem sc
  hsw_views :
    let slabW := vbaSlabBits vp.ell (rmC vp s.mem sc)
    VBAOtherViewsEq vp s₂.mem s.mem (fun _ => True)
      (fun sc' => sc' ≠ sc ∧ (rmTailOwn vp s.mem sc ≠ rmLocSc vp sc →
        sc' ≠ rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc))
      (fun g' bOff len => rmTailOwn vp s.mem sc ≠ rmLocSc vp sc →
        g' ≠ vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc) ∨
        bOff + len ≤ rmSl0 vp s.mem sc * slabW ∨ rmSl0 vp s.mem sc * slabW + slabW ≤ bOff)
  hfin_prev : ∀ lp < vbaPLocal vp.ell,
    vbaAux1 vp s₃.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell =
      vbaAux1 vp s₂.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell
  hfin_keep :
    let clsIdx := rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + rmC vp s.mem sc
    (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc ≠ 0 →
      vbaAux1 vp s₃.mem clsIdx =
        (rmCnt vp s.mem sc - 1) + rmTailLoc vp s.mem sc * 2 ^ (6 * vp.ell) ∧
      VBAOtherViewsEq vp s₃.mem s₂.mem (· ≠ clsIdx) (fun _ => True) (fun _ _ _ => True)
  hfin_free :
    let pL := vbaPLocal vp.ell
    let hdrIdx := rmFc vp sc * (2 * pL)
    let clsIdx := hdrIdx + 1 + rmC vp s.mem sc
    let cntNew := rmCnt vp s.mem sc - 1
    cntNew % rmCap vp s.mem sc = 0 →
      vbaAux1 vp s₃.mem clsIdx =
        (if cntNew = 0 then 0 else cntNew + (vbaAux1 vp s₂.mem
          (hdrIdx + pL + rmTailLoc vp s.mem sc) % pL) * 2 ^ (6 * vp.ell)) ∧
      PoolInv pL (rmPoolL vp locPagesOf (rmFc vp sc) |>.erase (rmTailLoc vp s.mem sc))
        (vbaAux1 vp s₃.mem hdrIdx % 2 ^ (5 * vp.ell))
        (vbaAux1 vp s₃.mem hdrIdx / 2 ^ (5 * vp.ell))
        (fun lp => vbaAux1 vp s₃.mem (hdrIdx + pL + lp) / pL) ∧
      PoolInv vp.maxPages (activeGlob.erase (rmTailGOff vp s.mem sc))
        (s₃.mem (vp.frp.base + 16 + 2 * vp.instIdx))
        (s₃.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s₃.mem) ∧
      (∀ idx < vp.numCubbies * (2 * pL), idx ≠ hdrIdx + pL + rmTailLoc vp s.mem sc →
        idx ≠ hdrIdx → idx ≠ clsIdx → vbaAux1 vp s₃.mem idx = vbaAux1 vp s₂.mem idx) ∧
      (∀ sc' < vbaNumSc vp, vbaScDir vp s₃.mem sc' = vbaScDir vp s₂.mem sc') ∧
      (∀ fc' < vp.numCubbies, ∀ lp < pL,
        vbaPageGOff vp s₃.mem fc' lp = vbaPageGOff vp s₂.mem fc' lp) ∧
      (∀ g < vp.maxPages, g ≠ rmTailGOff vp s.mem sc → ∀ bOff len, bOff + len ≤ vbaPageBits vp.ell →
        vbaReadPageSlice vp s₃.mem (vp.instIdx * vp.maxPages + g) bOff len =
          vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g) bOff len)

namespace RemoveStep

section
variable {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G}
  {s s₂ s₃ : Memory.State} {locPagesOf : ℕ → ℕ → List ℕ} {activeGlob : Finset ℕ}
  {sc k₀ : ℕ} (R : RemoveStep vp arr s s₂ s₃ locPagesOf activeGlob sc k₀)
include R

private theorem fc_lt : rmFc vp sc < vp.numCubbies :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ R.hsc)

private theorem c_in : rmC vp s.mem sc ∈ Finset.Icc 1 (vbaCMax vp.frp.b) :=
  Finset.mem_Icc.mpr ⟨R.hc1, R.hcM⟩

private theorem loc_lt {fc' c' lp : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hlp : lp ∈ locPagesOf fc' c') :
    lp < vbaPLocal vp.ell :=
  (R.hcub fc' hfc').2.2.1.mem_lt (Finset.mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr hlp⟩)

private theorem cls_bounds :
    0 < rmCnt vp s.mem sc ∧ (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).length ≥ 1 ∧
      (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)) ≠ [] ∧
      (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).getD
        ((locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).length - 1) 0 = rmTailLoc vp s.mem sc ∧
      (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).getD
        ((rmCnt vp s.mem sc - 1) / rmCap vp s.mem sc) 0 = rmTailLoc vp s.mem sc := by
  have hcnt_pos : 0 < rmCnt vp s.mem sc := (Nat.zero_le k₀).trans_lt R.hk0_lt
  obtain ⟨hlen_pos, hlast, _, _, _⟩ := vba_tail_page_mem (R.hcub _ R.fc_lt) R.c_in hcnt_pos
  obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub _ R.fc_lt
  obtain ⟨hcap_pos, _, _, _, _, hlen_c, _, _, _⟩ := hcls (rmC vp s.mem sc) R.c_in
  have hpred := (pred_div_eq_ceil_div_sub_one hcnt_pos hcap_pos).2
  exact ⟨hcnt_pos, hlen_pos, List.ne_nil_of_length_pos hlen_pos, hlast, by rwa [hpred, ← hlen_c]⟩

private theorem tail_mem :
    rmTailLoc vp s.mem sc ∈ locPagesOf (rmFc vp sc) (rmC vp s.mem sc) ∧
      rmTailGOff vp s.mem sc ∈ activeGlob ∧ rmTailGOff vp s.mem sc < vp.maxPages ∧
      rmTailOwn vp s.mem sc < vbaScPerCubby vp ∧
      vbaScDir vp s.mem (rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc) =
        rmC vp s.mem sc + rmTailLoc vp s.mem sc * 2 ^ vp.ell +
          ((rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc) * 2 ^ (5 * vp.ell) := by
  obtain ⟨hcnt_pos, _, _, _, hpred⟩ := R.cls_bounds
  obtain ⟨_, _, hmem, _, htg_act⟩ := vba_tail_page_mem (R.hcub _ R.fc_lt) R.c_in hcnt_pos
  obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub _ R.fc_lt
  obtain ⟨_, _, _, _, _, _, _, _, hown_c⟩ := hcls _ R.c_in
  have hown := hown_c (rmCnt vp s.mem sc - 1) (Nat.sub_lt hcnt_pos Nat.one_pos)
  dsimp only at hown
  rw [hpred] at hown
  exact ⟨hmem, htg_act, R.hpoolG.mem_lt htg_act, hown.1, hown.2⟩

private theorem lp0_mem :
    let locP0 := rmLocP0 vp s.mem sc
    locP0 ∈ locPagesOf (rmFc vp sc) (rmC vp s.mem sc) ∧
      locP0 ∈ rmPoolL vp locPagesOf (rmFc vp sc) ∧
      vbaPageGOff vp s.mem (rmFc vp sc) locP0 ∈ activeGlob ∧
      vbaPageGOff vp s.mem (rmFc vp sc) locP0 < vp.maxPages := by
  obtain ⟨_, hmem, hactL, hg_act, _⟩ := vba_slot_page_mem (R.hcub _ R.fc_lt) R.c_in R.hk0_lt
  rw [← R.hlp0_eq] at hmem hactL hg_act
  exact ⟨hmem, hactL, hg_act, R.hpoolG.mem_lt hg_act⟩

private theorem owner_k0_eq :
    vbaOwnerOf vp s.mem locPagesOf (rmFc vp sc) ⟨rmC vp s.mem sc, k₀⟩ = rmLocSc vp sc := by
  unfold vbaOwnerOf
  dsimp only
  rw [← R.hlp0_eq, ← R.hsl0_eq]
  exact R.hown_k0

private theorem owner_tail_eq :
    vbaOwnerOf vp s.mem locPagesOf (rmFc vp sc) ⟨rmC vp s.mem sc, rmCnt vp s.mem sc - 1⟩ =
      rmTailOwn vp s.mem sc := by
  unfold vbaOwnerOf
  dsimp only
  rw [R.cls_bounds.2.2.2.2]

private theorem pageGOff_eq {fc' lp : ℕ}
    (hfc' : fc' < vp.numCubbies) (hlp : lp < vbaPLocal vp.ell) :
    vbaPageGOff vp s₃.mem fc' lp = vbaPageGOff vp s.mem fc' lp := by
  refine Eq.trans ?_ (R.hsw_views.pageGOff fc' hfc' lp hlp)
  by_cases hmod0 : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · exact (R.hfin_free hmod0).2.2.2.2.2.1 fc' hfc' lp hlp
  · exact (R.hfin_keep hmod0).2.pageGOff fc' hfc' lp hlp

private theorem scDir_s3 {sc' : ℕ}
    (hsc' : sc' < vbaNumSc vp) :
    vbaScDir vp s₃.mem sc' = vbaScDir vp s₂.mem sc' := by
  by_cases hmod0 : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · exact (R.hfin_free hmod0).2.2.2.2.1 sc' hsc'
  · exact (R.hfin_keep hmod0).2.scDir sc' hsc' trivial

private theorem aux1_eq {fc' r : ℕ} (hfc' : fc' < vp.numCubbies) (hr : r < 2 * vbaPLocal vp.ell)
    (hne_c : ¬(fc' = rmFc vp sc ∧ r = 1 + rmC vp s.mem sc))
    (hne_free : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0 → fc' = rmFc vp sc →
      r ≠ 0 ∧ r ≠ vbaPLocal vp.ell + rmTailLoc vp s.mem sc) :
    vbaAux1 vp s₃.mem (fc' * (2 * vbaPLocal vp.ell) + r) =
      vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + r) := by
  have hc_lt := vbaOneAddC_lt_pL R.env R.hcM
  have hidx : fc' * (2 * vbaPLocal vp.ell) + r < vp.numCubbies * (2 * vbaPLocal vp.ell) := by
    stride_omega
  have hnc : fc' * (2 * vbaPLocal vp.ell) + r ≠
      rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + rmC vp s.mem sc :=
    fun he => hne_c (Nat.mul_add_inj_right hr (by omega) (he.trans (Nat.add_assoc _ _ _)))
  refine Eq.trans ?_ (R.hsw_views.aux1 _ hidx trivial)
  by_cases hmod0 : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · obtain ⟨_, _, _, haux, _, _, _⟩ := R.hfin_free hmod0
    have htl_lt := R.loc_lt R.fc_lt R.c_in R.tail_mem.1
    refine haux _ hidx (fun he => ?_) (fun he => ?_) hnc
    · obtain ⟨hf, hrm⟩ := Nat.mul_add_inj_right hr (by omega) (he.trans (Nat.add_assoc _ _ _))
      exact (hne_free hmod0 hf).2 hrm
    · obtain ⟨hf, hr0⟩ := Nat.mul_add_inj_right hr (by omega) (he.trans (Nat.add_zero _).symm)
      exact (hne_free hmod0 hf).1 hr0
  · exact (R.hfin_keep hmod0).2.aux1 _ hidx hnc

private theorem aux1_cls_other {fc' c' : ℕ}
    (hfc' : fc' < vp.numCubbies) (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hnot : ¬(fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc)) :
    vbaAux1 vp s₃.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') =
      vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') := by
  have hc'_lt := vbaOneAddC_lt_pL R.env (Finset.mem_Icc.mp hc').2
  rw [Nat.add_assoc (fc' * _)]
  exact R.aux1_eq hfc' (by omega) (fun ⟨hf, hc⟩ => hnot ⟨hf, by omega⟩)
    fun _ _ => ⟨by omega, by omega⟩

omit R in
private theorem cntNew_lt (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) :
    rmCnt vp mem sc - 1 < 2 ^ (6 * vp.ell) :=
  (Nat.sub_le _ 1).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem aux1_cls_fc :
    vbaAux1 vp s₃.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + rmC vp s.mem sc) %
        2 ^ (6 * vp.ell) = rmCnt vp s.mem sc - 1 := by
  by_cases hmod0 : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · rw [(R.hfin_free hmod0).1]
    split_ifs with hz
    · exact (Nat.zero_mod _).trans hz.symm
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (cntNew_lt vp s.mem sc)]
  · rw [(R.hfin_keep hmod0).1, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (cntNew_lt vp s.mem sc)]

private theorem slab_slot_bounds {fc' c' k : ℕ}
    (hfc' : fc' < vp.numCubbies) (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
      else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let slabW' := vbaSlabBits vp.ell c'
    let cap' := vbaPageBits vp.ell / slabW'
    let lp_k := (locPagesOf fc' c').getD (k / cap') 0
    k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell) ∧
      k / cap' < (locPagesOf fc' c').length ∧ lp_k ∈ locPagesOf fc' c' ∧
      lp_k ∈ rmPoolL vp locPagesOf fc' ∧ vbaPageGOff vp s.mem fc' lp_k < vp.maxPages ∧
      (k % cap') * slabW' + slabW' ≤ vbaPageBits vp.ell := by
  have hk_orig : k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') %
      2 ^ (6 * vp.ell) := by
    split_ifs at hk with hcond
    · rcases hcond with ⟨rfl, rfl⟩
      exact hk.trans_le (Nat.sub_le _ 1)
    · exact hk
  obtain ⟨hdiv, hmem, hact, hg_act, hbit⟩ := vba_slot_page_mem (R.hcub fc' hfc') hc' hk_orig
  exact ⟨hk_orig, hdiv, hmem, hact, R.hpoolG.mem_lt hg_act, hbit⟩

private theorem prevLoc3_eq {lp : ℕ} (hlp : lp < vbaPLocal vp.ell) :
    vbaAux1 vp s₃.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell =
      vbaAux1 vp s.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell :=
  (R.hfin_prev lp hlp).trans (congrArg (· % vbaPLocal vp.ell)
    (R.hsw_views.aux1 _ (vbaAux1_meta_idx_lt R.fc_lt hlp) trivial))

private theorem cubbySpec_actGlob {fc' lp : ℕ}
    (hfc' : fc' < vp.numCubbies)
    (hlp : lp ∈ rmPoolL vp (rmLocPagesOf' vp s.mem sc locPagesOf) fc') :
    vbaPageGOff vp s₃.mem fc' lp ∈ rmActiveGlob' vp s.mem sc activeGlob := by
  obtain ⟨_, _, hpoolL, _, hact_inG, _, hcls⟩ := R.hcub fc' hfc'
  have hlp_sub := rmPoolL_sub vp s.mem sc locPagesOf fc' hlp
  rw [R.pageGOff_eq hfc' (hpoolL.mem_lt hlp_sub)]
  dsimp only [rmActiveGlob']
  by_cases hmod0 : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · rw [ite_eq_left hmod0, Finset.mem_erase]
    refine ⟨fun hg_eq => ?_, hact_inG lp hlp_sub⟩
    obtain ⟨c', hc', hlp_m⟩ := Finset.mem_biUnion.mp hlp
    obtain ⟨rfl, rfl, hlp_eq⟩ := vba_pageGOff_inj_cls R.hcub R.hdisjG hfc' R.fc_lt hc' R.c_in
      (List.mem_toFinset.mp (rmLocPagesOf'_sub _ _ _ _ _ _ hlp_m)) R.tail_mem.1 hg_eq
    dsimp only [rmLocPagesOf'] at hlp_m
    rw [ite_eq_left ⟨hmod0, rfl, rfl⟩, List.mem_toFinset] at hlp_m
    obtain ⟨_, _, _, _, hnd, _, _, _, _⟩ := hcls _ hc'
    obtain ⟨_, _, hne_L, hlast, _⟩ := R.cls_bounds
    exact ((mem_dropLast_iff_of_nodup hnd hne_L).mp hlp_m).2 (hlp_eq.trans hlast.symm)
  · rw [ite_eq_right hmod0]
    exact hact_inG lp hlp_sub

private theorem slab_keep_s3 {fc' c' k : ℕ}
    (hfc' : fc' < vp.numCubbies) (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
      else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let slabW' := vbaSlabBits vp.ell c'
    let cap' := vbaPageBits vp.ell / slabW'
    let lp_k := (locPagesOf fc' c').getD (k / cap') 0
    let g_k := vbaPageGOff vp s.mem fc' lp_k
    lp_k ∈ locPagesOf fc' c' ∧ g_k < vp.maxPages ∧
      (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').getD (k / cap') 0 = lp_k ∧
      vbaReadPageSlice vp s₃.mem (vp.instIdx * vp.maxPages + g_k) ((k % cap') * slabW') slabW' =
        vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g_k)
          ((k % cap') * slabW') slabW' := by
  intro slabW' cap' lp_k g_k
  obtain ⟨hcap'_pos, _, _, _, _, hlen', _, _, _⟩ := (R.hcub fc' hfc').2.2.2.2.2.2 c' hc'
  obtain ⟨_, hk_div_lt, hlp_mem, _, hg_lt, hbitEnd⟩ := R.slab_slot_bounds hfc' hc' hk
  have hdiv_lt' : k / cap' < (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').length := by
    dsimp only [rmLocPagesOf']
    split_ifs with hcond
    · obtain ⟨hmod0, rfl, rfl⟩ := hcond
      have hceil := (ceil_div_pred_of_mod_eq_zero R.cls_bounds.1 hcap'_pos hmod0).trans hlen'.symm
      rw [ite_eq_left (⟨rfl, rfl⟩ : _ ∧ _)] at hk
      rw [List.length_dropLast, ← hceil, Nat.add_sub_cancel]
      exact Nat.div_lt_add_sub_one_div hk hcap'_pos
    · exact hk_div_lt
  have hgetD_eq : (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').getD (k / cap') 0 = lp_k := by
    dsimp only [rmLocPagesOf'] at hdiv_lt' ⊢
    split_ifs with hcond
    · rw [ite_eq_left hcond] at hdiv_lt'
      obtain ⟨_, rfl, rfl⟩ := hcond
      dsimp only [lp_k, cap', slabW'] at hdiv_lt' hk_div_lt ⊢
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hdiv_lt', List.getElem?_eq_getElem hk_div_lt,
        List.getElem_dropLast]
    · rfl
  refine ⟨hlp_mem, hg_lt, hgetD_eq, ?_⟩
  by_cases hmod0 : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
  · have hlp_pool' : lp_k ∈ rmPoolL vp (rmLocPagesOf' vp s.mem sc locPagesOf) fc' :=
      Finset.mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr (hgetD_eq ▸ List.getD_mem 0 hdiv_lt')⟩
    have hg_act' := R.cubbySpec_actGlob hfc' hlp_pool'
    rw [R.pageGOff_eq hfc' (R.loc_lt hfc' hc' hlp_mem)] at hg_act'
    dsimp only [rmActiveGlob'] at hg_act'
    rw [ite_eq_left hmod0, Finset.mem_erase] at hg_act'
    exact (R.hfin_free hmod0).2.2.2.2.2.2 g_k hg_lt hg_act'.1 _ _ hbitEnd
  · exact (R.hfin_keep hmod0).2.pageSlice g_k hg_lt _ _ hbitEnd trivial

private theorem slab_keep_s2 {fc' c' k : ℕ}
    (hfc' : fc' < vp.numCubbies) (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
      else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell))
    (hnot_k0 : ¬(fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc ∧
      rmTailOwn vp s.mem sc ≠ rmLocSc vp sc ∧ k = k₀)) :
    let slabW' := vbaSlabBits vp.ell c'
    let cap' := vbaPageBits vp.ell / slabW'
    let g_k := vbaPageGOff vp s.mem fc' ((locPagesOf fc' c').getD (k / cap') 0)
    vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + g_k) ((k % cap') * slabW') slabW' =
      vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + g_k) ((k % cap') * slabW') slabW' := by
  intro slabW' cap' g_k
  obtain ⟨hcap'_pos, _, _, _, hnd', hlen', _, _, _⟩ := (R.hcub fc' hfc').2.2.2.2.2.2 c' hc'
  obtain ⟨_, hk_div_lt, hlp_mem, _, hg_lt, hbitEnd⟩ := R.slab_slot_bounds hfc' hc' hk
  refine R.hsw_views.pageSlice g_k hg_lt _ _ hbitEnd fun hown_ne => ?_
  by_cases hg_eq : g_k = vbaPageGOff vp s.mem (rmFc vp sc)
      ((vbaScDir vp s.mem sc / 2 ^ vp.ell) % vbaPLocal vp.ell)
  · obtain ⟨rfl, rfl, hlp_eq⟩ := vba_pageGOff_inj_cls R.hcub R.hdisjG hfc' R.fc_lt hc' R.c_in
      hlp_mem R.lp0_mem.1 hg_eq
    have hk0_div_lt : k₀ / cap' < (locPagesOf (rmFc vp sc) (rmC vp s.mem sc)).length :=
      hlen' ▸ Nat.div_lt_add_sub_one_div R.hk0_lt hcap'_pos
    have hq_eq : k / cap' = k₀ / cap' :=
      List.getD_inj_of_nodup hnd' 0 hk_div_lt hk0_div_lt (hlp_eq.trans R.hlp0_eq)
    have hsl_ne : k % cap' ≠ rmSl0 vp s.mem sc := by
      intro hsl_eq
      apply hnot_k0 ⟨rfl, rfl, hown_ne, ?_⟩
      rw [← Nat.div_add_mod k cap', ← Nat.div_add_mod k₀ cap', hq_eq, hsl_eq, R.hsl0_eq]
    rcases lt_or_gt_of_ne hsl_ne with hlt | hgt
    · exact Or.inr (Or.inl
        (show (k % cap') * slabW' + slabW' ≤ rmSl0 vp s.mem sc * slabW' by stride_omega))
    · exact Or.inr (Or.inr
        (show rmSl0 vp s.mem sc * slabW' + slabW' ≤ (k % cap') * slabW' by stride_omega))
  · exact Or.inl hg_eq

private theorem fwd_tail
    (hneq : rmTailOwn vp s.mem sc ≠ rmLocSc vp sc) :
    let sc' := rmFc vp sc * vbaScPerCubby vp + rmTailOwn vp s.mem sc
    let h := vbaScDir vp s₃.mem sc'
    let c := h % 2 ^ vp.ell
    let locP := (h / 2 ^ vp.ell) % vbaPLocal vp.ell
    let slotInP := (h / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
    h < 2 ^ (8 * vp.ell) ∧
      (c = 0 ↔ Function.update arr sc (MiniArray.init 0) sc' = MiniArray.init 0) ∧
      (c = 0 → h = 0) ∧
      (c ≠ 0 → 1 ≤ c ∧ c ≤ vbaCMax vp.frp.b ∧
        8 * (c - 1) ≤ vp.G + nibblePref (Function.update arr sc (MiniArray.init 0) sc') vp.G ∧
        ∃ k < vbaAux1 vp s₃.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell),
          locP = (rmLocPagesOf' vp s.mem sc locPagesOf (rmFc vp sc) c).getD
            (k / (vbaPageBits vp.ell / vbaSlabBits vp.ell c)) 0 ∧
          slotInP = k % (vbaPageBits vp.ell / vbaSlabBits vp.ell c) ∧
          h = c + locP * 2 ^ vp.ell + slotInP * 2 ^ (5 * vp.ell) ∧
          let slab := vbaReadPageSlice vp s₃.mem
            (vp.instIdx * vp.maxPages + vbaPageGOff vp s₃.mem (rmFc vp sc) locP)
            (slotInP * vbaSlabBits vp.ell c) (vbaSlabBits vp.ell c)
          slab % 2 ^ (8 * c) = packDelim4 (Function.update arr sc (MiniArray.init 0) sc') ∧
          (slab / 2 ^ (8 * c)) % 2 ^ (32 * c) =
            packData4 (Function.update arr sc (MiniArray.init 0) sc') ∧
          slab / 2 ^ (40 * c) = rmTailOwn vp s.mem sc) := by
  intro sc' h c locP slotInP
  obtain ⟨htl_mem, _, _, htailOwn_lt, htail_dir⟩ := R.tail_mem
  have hsc'_lt := vbaSc_lt_numSc R.fc_lt htailOwn_lt
  have hne_sc : sc' ≠ sc := fun heq =>
    hneq (Nat.add_left_cancel (heq.trans (Nat.div_add_mod' sc (vbaScPerCubby vp)).symm))
  have hh_eq : h = vbaScDir vp s.mem sc := (R.scDir_s3 hsc'_lt).trans (R.hsw_swap hneq).2
  obtain ⟨_, hc0_tail, _, hcne_tail⟩ := R.hfwd (rmFc vp sc) R.fc_lt _ htailOwn_lt
  obtain ⟨_, _, hcap_pos⟩ := vbaSlabBits_le_pageBits R.env R.hcM
  obtain ⟨_, hdec_c, hdec_lp, hdec_sl⟩ := scDir_pack_decode (c := rmC vp s.mem sc)
    (lp := rmTailLoc vp s.mem sc) (sl := (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc)
    (R.hcM.trans_lt (vbaCMax_lt_two_pow_ell R.env.ell_ge R.env.b_le_pow_div))
    (R.loc_lt R.fc_lt R.c_in htl_mem) ((Nat.mod_lt _ hcap_pos).trans_le (Nat.div_le_self _ _))
  dsimp only at hc0_tail hcne_tail
  rw [htail_dir, hdec_c] at hc0_tail hcne_tail
  rw [hdec_lp, hdec_sl] at hcne_tail
  have hc_ne0 : rmC vp s.mem sc ≠ 0 := Nat.ne_of_gt R.hc1
  obtain ⟨_, _, hc_lb, _, _, _, _, _, hdel, hdat, _⟩ := hcne_tail hc_ne0
  dsimp only [c, locP, slotInP]
  rw [Function.update_of_ne hne_sc, hh_eq]
  refine ⟨R.hhOld_lt, ⟨fun h0 => (hc_ne0 h0).elim,
    fun hi => (hc_ne0 (hc0_tail.mpr hi)).elim⟩, fun h0 => (hc_ne0 h0).elim, fun _ => ?_⟩
  have hk0_lt_new : k₀ < rmCnt vp s.mem sc - 1 :=
    Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt R.hk0_lt) fun hk_eq =>
      hneq (R.owner_tail_eq.symm.trans (hk_eq ▸ R.owner_k0_eq))
  obtain ⟨_, _, hgd, hs3⟩ := R.slab_keep_s3 (k := k₀) R.fc_lt R.c_in (by
    rwa [ite_eq_left (⟨rfl, rfl⟩ : rmFc vp sc = rmFc vp sc ∧ rmC vp s.mem sc = rmC vp s.mem sc)])
  refine ⟨R.hc1, R.hcM, hc_lb, k₀, hk0_lt_new.trans_eq R.aux1_cls_fc.symm,
    R.hlp0_eq.trans hgd.symm, R.hsl0_eq, R.hhOld_pack, ?_⟩
  rw [R.pageGOff_eq R.fc_lt (R.loc_lt R.fc_lt R.c_in R.lp0_mem.1)]
  rw [← R.hlp0_eq, ← R.hsl0_eq] at hs3
  rw [hs3.trans (R.hsw_swap hneq).1]
  exact ⟨hdel, hdat, rfl⟩

private theorem fwdSpec :
    VBAFwdSpec vp (Function.update arr sc (MiniArray.init 0))
      (rmLocPagesOf' vp s.mem sc locPagesOf) s₃.mem := by
  intro fc' hfc' locSc' hloc'
  have hsc'_lt := vbaSc_lt_numSc hfc' hloc'
  dsimp only
  by_cases heq_sc : fc' * vbaScPerCubby vp + locSc' = sc
  · rw [R.scDir_s3 hsc'_lt, heq_sc, R.hsw_clr, Function.update_self, Nat.zero_mod]
    exact ⟨Nat.two_pow_pos _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl,
      fun hne => (hne rfl).elim⟩
  · by_cases heq_tail : rmTailOwn vp s.mem sc ≠ rmLocSc vp sc ∧
        fc' = rmFc vp sc ∧ locSc' = rmTailOwn vp s.mem sc
    · obtain ⟨hneq, rfl, rfl⟩ := heq_tail
      exact R.fwd_tail hneq
    · obtain ⟨_, _, _, htailOwn_lt, _⟩ := R.tail_mem
      refine R.hfwd.preserve_at hfc' hloc' (Function.update_of_ne heq_sc _ _)
        ((R.scDir_s3 hsc'_lt).trans (R.hsw_views.scDir _ hsc'_lt
          ⟨heq_sc, fun hneq heq => heq_tail ⟨hneq, Nat.mul_add_inj_right hloc' htailOwn_lt heq⟩⟩))
        fun hc'_in k hk _ _ hown_k => ?_
      set c' := vbaScDir vp s.mem (fc' * vbaScPerCubby vp + locSc') % 2 ^ vp.ell
      have hown_k_eq : vbaOwnerOf vp s.mem locPagesOf fc' ⟨c', k⟩ = locSc' := hown_k
      have hk_new : k < if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
          else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell) := by
        split_ifs with hcond
        · obtain ⟨rfl, hc_e⟩ := hcond
          have hne_last : k ≠ rmCnt vp s.mem sc - 1 := fun hk_e => by
            have hsc_e : locSc' = rmTailOwn vp s.mem sc := hown_k_eq.symm.trans
              ((congrArg (vbaOwnerOf vp s.mem locPagesOf (rmFc vp sc))
                (by rw [hc_e, hk_e])).trans R.owner_tail_eq)
            exact heq_tail ⟨fun heq_o => heq_sc (by
              rw [hsc_e, heq_o, Nat.div_add_mod' sc (vbaScPerCubby vp)]), rfl, hsc_e⟩
          rw [hc_e] at hk
          exact Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hk) hne_last
        · exact hk
      have hnot_k0 : ¬(fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc ∧
          rmTailOwn vp s.mem sc ≠ rmLocSc vp sc ∧ k = k₀) := by
        rintro ⟨rfl, hc_e, _, rfl⟩
        have hsc_e : locSc' = rmLocSc vp sc := hown_k_eq.symm.trans
          ((congrArg (vbaOwnerOf vp s.mem locPagesOf (rmFc vp sc)) (by rw [hc_e])).trans
            R.owner_k0_eq)
        exact heq_sc (by rw [hsc_e, Nat.div_add_mod' sc (vbaScPerCubby vp)])
      obtain ⟨hlp_m, _, hgd, hs3⟩ := R.slab_keep_s3 hfc' hc'_in hk_new
      refine ⟨?_, hgd, R.pageGOff_eq hfc' (R.loc_lt hfc' hc'_in hlp_m),
        hs3.trans (R.slab_keep_s2 hfc' hc'_in hk_new hnot_k0)⟩
      by_cases heq_fc : fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc
      · rw [heq_fc.1, heq_fc.2, R.aux1_cls_fc]
        rwa [ite_eq_left heq_fc] at hk_new
      · rw [R.aux1_cls_other hfc' hc'_in heq_fc]
        rwa [ite_eq_right heq_fc] at hk_new

private theorem cubbyCls_fc_c_head :
    let fc := rmFc vp sc
    let c := rmC vp s.mem sc
    let pL := vbaPLocal vp.ell
    let prevLoc3 (lp : ℕ) := vbaAux1 vp s₃.mem (fc * (2 * pL) + pL + lp) % pL
    let raw3 := vbaAux1 vp s₃.mem (fc * (2 * pL) + 1 + c)
    let cntNew := rmCnt vp s.mem sc - 1
    let cap := rmCap vp s.mem sc
    raw3 < 2 ^ (10 * vp.ell) ∧ raw3 / 2 ^ (6 * vp.ell) < pL ∧
      (rmLocPagesOf' vp s.mem sc locPagesOf fc c).Nodup ∧
      (rmLocPagesOf' vp s.mem sc locPagesOf fc c).length = (cntNew + cap - 1) / cap ∧
      (cntNew = 0 → raw3 / 2 ^ (6 * vp.ell) = 0) ∧
      ClassPageChain prevLoc3 (rmLocPagesOf' vp s.mem sc locPagesOf fc c)
        (raw3 / 2 ^ (6 * vp.ell)) := by
  intro fc c pL prevLoc3 raw3 cntNew cap
  obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub fc R.fc_lt
  obtain ⟨hcap_pos, _, _, _, hnd_c, hlen_c, _, hch_c, _⟩ := hcls c R.c_in
  obtain ⟨hcnt_pos, _, _, hlast, _⟩ := R.cls_bounds
  have hcntNew_lt : cntNew < 2 ^ (6 * vp.ell) := cntNew_lt vp s.mem sc
  have htl_lt := R.loc_lt R.fc_lt R.c_in R.tail_mem.1
  have hch' : ClassPageChain prevLoc3 (locPagesOf fc c) (rmTailLoc vp s.mem sc) :=
    ClassPageChain.congr_prev
      (fun lp hlp => (R.prevLoc3_eq (R.loc_lt R.fc_lt R.c_in hlp)).symm) hch_c
  dsimp only [rmLocPagesOf']
  by_cases hmod0 : cntNew % cap = 0
  · rw [ite_eq_left ⟨hmod0, rfl, rfl⟩]
    have hceil := (ceil_div_pred_of_mod_eq_zero hcnt_pos hcap_pos hmod0).trans hlen_c.symm
    have hlen_dl : (locPagesOf fc c).dropLast.length = (cntNew + cap - 1) / cap := by
      rw [List.length_dropLast, ← hceil, Nat.add_sub_cancel]
    by_cases hz : cntNew = 0
    · have hraw_z : raw3 = 0 := (R.hfin_free hmod0).1.trans (ite_eq_left hz)
      have hdl_nil : (locPagesOf fc c).dropLast = [] := List.length_eq_zero_iff.mp (by
        rw [hlen_dl, hz, Nat.zero_add]
        exact Nat.div_eq_of_lt (Nat.sub_lt hcap_pos Nat.one_pos))
      rw [hraw_z, Nat.zero_div, hdl_nil]
      exact ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, List.nodup_nil,
        by rw [← hdl_nil, hlen_dl], fun _ => rfl, trivial⟩
    · set prevTail := vbaAux1 vp s₂.mem (fc * (2 * pL) + pL + rmTailLoc vp s.mem sc) % pL
      have hraw_nz : raw3 = cntNew + prevTail * 2 ^ (6 * vp.ell) :=
        (R.hfin_free hmod0).1.trans (ite_eq_right hz)
      have hpt_lt : prevTail < pL := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hlen_ge2 : 2 ≤ (locPagesOf fc c).length :=
        (Nat.add_le_add_right
          (pred_div_eq_ceil_div_sub_one (Nat.pos_of_ne_zero hz) hcap_pos).1 1).trans_eq hceil
      have hpt_eq : prevLoc3 (rmTailLoc vp s.mem sc) = prevTail := R.hfin_prev _ htl_lt
      rw [hraw_nz, Nat.add_mul_div_of_lt _ hcntNew_lt]
      refine ⟨vbaCls_pack_lt hcntNew_lt hpt_lt, hpt_lt, hnd_c.sublist (List.dropLast_sublist _),
        hlen_dl, fun h0 => (hz h0).elim, ?_⟩
      rw [← hpt_eq, ← hlast]
      exact ClassPageChain.dropLast hlen_ge2 hch'
  · have hraw_k : raw3 = cntNew + rmTailLoc vp s.mem sc * 2 ^ (6 * vp.ell) :=
      (R.hfin_keep hmod0).1
    obtain ⟨hge, hpd⟩ := pred_div_eq_ceil_div_sub_one hcnt_pos hcap_pos
    have h1 := (Nat.add_sub_one_div_eq_ite (a := cntNew) hcap_pos).trans
      (congrArg (cntNew / cap + ·) (ite_eq_left (Nat.pos_of_ne_zero hmod0)))
    rw [ite_eq_right (fun h => hmod0 h.1), hraw_k, Nat.add_mul_div_of_lt _ hcntNew_lt]
    exact ⟨vbaCls_pack_lt hcntNew_lt htl_lt, htl_lt, hnd_c,
      hlen_c.trans ((Nat.sub_add_cancel hge).symm.trans
        ((congrArg (· + 1) hpd.symm).trans h1.symm)),
      fun hz => (hmod0 (hz ▸ Nat.zero_mod cap)).elim, hch'⟩

private theorem cubbyCls_owner_ne {fc' c' k loc idx tgt : ℕ}
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hloc_lt : loc < vbaScPerCubby vp)
    (htgt_lt : tgt < vbaScPerCubby vp)
    (hk_orig : k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell))
    (hidx_lt : idx < rmCnt vp s.mem sc)
    (hown_k : vbaOwnerOf vp s.mem locPagesOf fc' ⟨c', k⟩ = loc)
    (hown_t : vbaOwnerOf vp s.mem locPagesOf (rmFc vp sc) ⟨rmC vp s.mem sc, idx⟩ = tgt)
    (hne_pair : ¬(fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc ∧ k = idx)) :
    fc' * vbaScPerCubby vp + loc ≠ rmFc vp sc * vbaScPerCubby vp + tgt := by
  intro heq
  obtain ⟨rfl, hloc_eq⟩ := Nat.mul_add_inj_right hloc_lt htgt_lt heq
  let S : Set ((_ : ℕ) × ℕ) := ((Finset.Icc 1 (vbaCMax vp.frp.b)).sigma fun c'' =>
    Finset.range (vbaAux1 vp s.mem (rmFc vp sc * (2 * vbaPLocal vp.ell) + 1 + c'') %
      2 ^ (6 * vp.ell)))
  have hS1 : (⟨c', k⟩ : (_ : ℕ) × ℕ) ∈ S :=
    Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hc', Finset.mem_range.mpr hk_orig⟩)
  have hS2 : (⟨rmC vp s.mem sc, idx⟩ : (_ : ℕ) × ℕ) ∈ S :=
    Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨R.c_in, Finset.mem_range.mpr hidx_lt⟩)
  obtain ⟨_, _, _, _, _, _, hcls⟩ := R.hcub _ R.fc_lt
  obtain ⟨_, howner_inj⟩ := vbaOwnerFn_inj_and_mod (mem := s.mem) (locPagesOf := locPagesOf)
    (fc := rmFc vp sc) (vbaCMax_lt_two_pow_ell R.env.ell_ge R.env.b_le_pow_div)
    (fun _ hc'' _ hlp => R.loc_lt R.fc_lt hc'' hlp) fun c'' hc'' => by
      obtain ⟨hcp, _, _, _, hnd, hlen, _, _, ho⟩ := hcls c'' hc''
      exact ⟨hcp, hnd, hlen, ho⟩
  have hinj := howner_inj hS1 hS2 (hown_k.trans (hloc_eq.trans hown_t.symm))
  have hc_eq : c' = rmC vp s.mem sc := congrArg Sigma.fst hinj
  rcases hc_eq with rfl
  exact hne_pair ⟨rfl, rfl, eq_of_heq (Sigma.mk.inj_iff.mp hinj).2⟩

private theorem cubbyCls_owner_ok {fc' c' k : ℕ}
    (hfc' : fc' < vp.numCubbies) (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < if fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc then rmCnt vp s.mem sc - 1
      else vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let slabW' := vbaSlabBits vp.ell c'
    let cap' := vbaPageBits vp.ell / slabW'
    let lp := (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').getD (k / cap') 0
    let sl := k % cap'
    let ownerLoc := vbaReadPageSlice vp s₃.mem
      (vp.instIdx * vp.maxPages + vbaPageGOff vp s₃.mem fc' lp) (sl * slabW') slabW' / 2 ^ (40 * c')
    ownerLoc < vbaScPerCubby vp ∧
      vbaScDir vp s₃.mem (fc' * vbaScPerCubby vp + ownerLoc) =
        c' + lp * 2 ^ vp.ell + sl * 2 ^ (5 * vp.ell) := by
  intro slabW' cap' lp sl ownerLoc
  have hk_s3 := R.slab_keep_s3 hfc' hc' hk
  have hlp_lt := R.loc_lt hfc' hc' hk_s3.1
  have hlp_eq : lp = (locPagesOf fc' c').getD (k / cap') 0 := hk_s3.2.2.1
  have hpg_eq := R.pageGOff_eq hfc' hlp_lt
  by_cases hk_swap : fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc ∧
      rmTailOwn vp s.mem sc ≠ rmLocSc vp sc ∧ k = k₀
  · obtain ⟨rfl, rfl, hneq, rfl⟩ := hk_swap
    have hs3_eq : vbaReadPageSlice vp s₃.mem (vp.instIdx * vp.maxPages +
        vbaPageGOff vp s.mem (rmFc vp sc) (rmLocP0 vp s.mem sc))
        (rmSl0 vp s.mem sc * vbaSlabBits vp.ell (rmC vp s.mem sc))
        (vbaSlabBits vp.ell (rmC vp s.mem sc)) = rmTailSlab vp s.mem sc := by
      have h3 := hk_s3.2.2.2
      rw [← R.hlp0_eq, ← R.hsl0_eq] at h3
      exact h3.trans (R.hsw_swap hneq).1
    dsimp only [ownerLoc, sl, slabW', cap'] at hlp_eq ⊢
    rw [hlp_eq, hpg_eq, ← R.hlp0_eq, ← R.hsl0_eq, hs3_eq]
    have hsc_lt := vbaSc_lt_numSc R.fc_lt R.tail_mem.2.2.2.1
    exact ⟨R.tail_mem.2.2.2.1, ((R.scDir_s3 hsc_lt).trans (R.hsw_swap hneq).2).trans R.hhOld_pack⟩
  · have hk_s2 := R.slab_keep_s2 hfc' hc' hk hk_swap
    obtain ⟨hk_orig, _, _, _, _, _⟩ := R.slab_slot_bounds hfc' hc' hk
    obtain ⟨hown_lt, hsc_old⟩ := ((R.hcub fc' hfc').2.2.2.2.2.2 c' hc').2.2.2.2.2.2.2.2 k hk_orig
    dsimp only [ownerLoc, lp, sl, slabW', cap'] at hown_lt hsc_old hlp_eq ⊢
    rw [hlp_eq, hpg_eq, hk_s3.2.2.2.trans hk_s2]
    have hsc_lt := vbaSc_lt_numSc hfc' hown_lt
    refine ⟨hown_lt, ((R.scDir_s3 hsc_lt).trans (R.hsw_views.scDir _ hsc_lt ⟨?_, ?_⟩)).trans
      hsc_old⟩
    · rw [← Nat.div_add_mod' sc (vbaScPerCubby vp)]
      exact R.cubbyCls_owner_ne hc' hown_lt (Nat.mod_lt _ R.env.scPerCubby_pos) hk_orig R.hk0_lt
        rfl R.owner_k0_eq fun ⟨h1, h2, h3⟩ => by
        by_cases heq_o : rmTailOwn vp s.mem sc = rmLocSc vp sc
        · rw [ite_eq_left ⟨h1, h2⟩] at hk
          obtain ⟨_, _, _, htailOwn_lt, _⟩ := R.tail_mem
          exact R.cubbyCls_owner_ne R.c_in (Nat.mod_lt _ R.env.scPerCubby_pos) htailOwn_lt
            R.hk0_lt (Nat.sub_lt R.cls_bounds.1 Nat.one_pos) R.owner_k0_eq R.owner_tail_eq
            (fun ⟨_, _, hke⟩ => by omega) (congrArg (rmFc vp sc * vbaScPerCubby vp + ·) heq_o.symm)
        · exact hk_swap ⟨h1, h2, heq_o, h3⟩
    · intro _
      exact R.cubbyCls_owner_ne hc' hown_lt R.tail_mem.2.2.2.1 hk_orig
        (Nat.sub_lt R.cls_bounds.1 Nat.one_pos) rfl R.owner_tail_eq fun ⟨h1, h2, h3⟩ => by
        rw [ite_eq_left ⟨h1, h2⟩] at hk
        omega

private theorem cubbySpec_poolL {fc' : ℕ} (hfc' : fc' < vp.numCubbies) :
    let pL := vbaPLocal vp.ell
    PoolInv pL (rmPoolL vp (rmLocPagesOf' vp s.mem sc locPagesOf) fc')
      (vbaAux1 vp s₃.mem (fc' * (2 * pL)) % 2 ^ (5 * vp.ell))
      (vbaAux1 vp s₃.mem (fc' * (2 * pL)) / 2 ^ (5 * vp.ell))
      (fun lp => vbaAux1 vp s₃.mem (fc' * (2 * pL) + pL + lp) / pL) := by
  dsimp only
  obtain ⟨_, _, hpoolL, hdisjL, _, _, hcls⟩ := R.hcub fc' hfc'
  by_cases hfree : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0 ∧ fc' = rmFc vp sc
  · obtain ⟨hmod0, rfl⟩ := hfree
    obtain ⟨_, _, hne_L, hlast, _⟩ := R.cls_bounds
    obtain ⟨_, _, _, _, hnd_c, _, _, _, _⟩ := hcls _ R.c_in
    have hact_eq : rmPoolL vp (rmLocPagesOf' vp s.mem sc locPagesOf) (rmFc vp sc) =
        (rmPoolL vp locPagesOf (rmFc vp sc)).erase (rmTailLoc vp s.mem sc) := by
      ext x
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_erase]
      constructor
      · rintro ⟨c', hc', hx⟩
        dsimp only [rmLocPagesOf'] at hx
        by_cases hc_eq : c' = rmC vp s.mem sc
        · subst c'
          rw [ite_eq_left ⟨hmod0, rfl, rfl⟩] at hx
          obtain ⟨hx_m, hx_n⟩ := (mem_dropLast_iff_of_nodup hnd_c hne_L).mp hx
          exact ⟨hlast ▸ hx_n, _, hc', hx_m⟩
        · rw [ite_eq_right (fun ⟨_, _, h⟩ => hc_eq h)] at hx
          exact ⟨fun heq => Finset.disjoint_left.mp (hdisjL c' hc' _ R.c_in hc_eq)
            (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr (heq ▸ R.tail_mem.1)), c', hc', hx⟩
      · rintro ⟨hx_n, c', hc', hx⟩
        refine ⟨c', hc', ?_⟩
        dsimp only [rmLocPagesOf']
        by_cases hc_eq : c' = rmC vp s.mem sc
        · subst c'
          rw [ite_eq_left ⟨hmod0, rfl, rfl⟩]
          exact (mem_dropLast_iff_of_nodup hnd_c hne_L).mpr ⟨hx, hlast.symm ▸ hx_n⟩
        · rwa [ite_eq_right (fun ⟨_, _, h⟩ => hc_eq h)]
    obtain ⟨_, hpoolL_f, _⟩ := R.hfin_free hmod0
    rwa [hact_eq]
  · have hact_eq : rmPoolL vp (rmLocPagesOf' vp s.mem sc locPagesOf) fc' =
        rmPoolL vp locPagesOf fc' :=
      Finset.biUnion_congr rfl fun _ _ => by
        dsimp only [rmLocPagesOf']
        rw [ite_eq_right (fun ⟨hm, hf, _⟩ => hfree ⟨hm, hf⟩)]
    have hc_lt := vbaOneAddC_lt_pL R.env R.hcM
    have hhead : vbaAux1 vp s₃.mem (fc' * (2 * vbaPLocal vp.ell)) =
        vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell)) :=
      Nat.add_zero (fc' * (2 * vbaPLocal vp.ell)) ▸ R.aux1_eq hfc' (r := 0) (by omega)
        (fun ⟨_, h⟩ => by omega) (fun hm hf => (hfree ⟨hm, hf⟩).elim)
    rw [hact_eq, hhead]
    exact hpoolL.congr_next fun lp hlp _ => by
      have hlt := hlp.trans_le hpoolL.bp_le
      rw [Nat.add_assoc (fc' * (2 * vbaPLocal vp.ell)) (vbaPLocal vp.ell) lp,
        R.aux1_eq hfc' (r := vbaPLocal vp.ell + lp) (by omega) (fun ⟨_, h⟩ => by omega)
          (fun hm hf => (hfree ⟨hm, hf⟩).elim)]

private theorem cubbySpec {fc' : ℕ}
    (hfc' : fc' < vp.numCubbies) :
    VBACubbySpec vp (rmLocPagesOf' vp s.mem sc locPagesOf)
      (rmActiveGlob' vp s.mem sc activeGlob) s₃.mem fc' := by
  set pL := vbaPLocal vp.ell
  obtain ⟨_, _, hpoolL, hdisjL, _, hinjG, hcls⟩ := R.hcub fc' hfc'
  have hactLoc'_sub := rmPoolL_sub vp s.mem sc locPagesOf fc'
  refine ⟨readPacked_lt _ _ _ _ _, fun _ _ => readPacked_lt _ _ _ _ _, R.cubbySpec_poolL hfc',
    fun c1 hc1 c2 hc2 hne => Disjoint.mono (rmLocPagesOf'_sub _ _ _ _ _ _)
      (rmLocPagesOf'_sub _ _ _ _ _ _) (hdisjL c1 hc1 c2 hc2 hne),
    fun _ hlp => R.cubbySpec_actGlob hfc' hlp, fun lp₁ h1 lp₂ h2 heq => ?_, fun c' hc' => ?_⟩
  · rw [R.pageGOff_eq hfc' (hpoolL.mem_lt (hactLoc'_sub h1)),
      R.pageGOff_eq hfc' (hpoolL.mem_lt (hactLoc'_sub h2))] at heq
    exact hinjG lp₁ (hactLoc'_sub h1) lp₂ (hactLoc'_sub h2) heq
  · by_cases heq : fc' = rmFc vp sc ∧ c' = rmC vp s.mem sc
    · obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨_, _, hcap_pos⟩ := vbaSlabBits_le_pageBits R.env R.hcM
      obtain ⟨hraw, htl, hnd, hlen, hz0, hch⟩ := R.cubbyCls_fc_c_head
      dsimp only [VBACubbyClsSpec]
      rw [R.aux1_cls_fc]
      exact ⟨hcap_pos, hraw, cntNew_lt vp s.mem sc, htl, hnd, hlen, hz0, hch, fun k hk =>
        R.cubbyCls_owner_ok hfc' hc' (by
          rwa [ite_eq_left
            (⟨rfl, rfl⟩ : rmFc vp sc = rmFc vp sc ∧ rmC vp s.mem sc = rmC vp s.mem sc)])⟩
    · exact (hcls c' hc').congr_of_eq (ite_eq_right fun h => heq h.2)
        (R.aux1_cls_other hfc' hc' heq)
        (fun lp hlp => by
          have hlp_lt := R.loc_lt hfc' hc' hlp
          by_cases hfc_e : fc' = rmFc vp sc
          · subst fc'
            exact R.prevLoc3_eq hlp_lt
          · exact congrArg (· % pL) (by
              rw [Nat.add_assoc]
              exact R.aux1_eq hfc' (by omega) (fun ⟨hf, _⟩ => hfc_e hf)
                (fun _ hf => (hfc_e hf).elim)))
        (fun k hk => R.cubbyCls_owner_ok hfc' hc' (by rwa [ite_eq_right heq]))

private theorem cardGlob_eq :
    #(rmActiveGlob' vp s.mem sc activeGlob) =
      ∑ fc' ∈ Finset.range vp.numCubbies,
        ∑ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
          (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').length := by
  dsimp only [rmActiveGlob']
  split_ifs with hmod0
  · have hsum_add := vbaPageCountSum_add_one (cMax := vbaCMax vp.frp.b)
      (f := fun fc' c' => (rmLocPagesOf' vp s.mem sc locPagesOf fc' c').length)
      (g := fun fc' c' => (locPagesOf fc' c').length) R.fc_lt R.c_in
      (by
        dsimp only [rmLocPagesOf']
        rw [ite_eq_left ⟨hmod0, rfl, rfl⟩, List.length_dropLast]
        exact Nat.sub_add_cancel R.cls_bounds.2.1)
      fun fc' _ c' _ hne => by
        dsimp only [rmLocPagesOf']
        rw [ite_eq_right fun h => hne h.2]
    exact Nat.add_right_cancel
      ((Finset.card_erase_add_one R.tail_mem.2.1).trans (R.hcardG.trans hsum_add.symm))
  · exact R.hcardG.trans (Finset.sum_congr rfl fun fc' _ => Finset.sum_congr rfl fun c' _ => by
      dsimp only [rmLocPagesOf']
      rw [ite_eq_right (fun h => hmod0 h.1)]).symm

private theorem rep_post :
    VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0)) s₃.mem ∧
      vbaActivePageCount vp s₃.mem ≤ vbaActivePageCount vp s.mem := by
  have hcub₃ := fun (fc' : ℕ) (hfc' : fc' < vp.numCubbies) => R.cubbySpec hfc'
  have hcard₃ := R.cardGlob_eq
  refine ⟨⟨rmLocPagesOf' vp s.mem sc locPagesOf, rmActiveGlob' vp s.mem sc activeGlob,
      fun sc' hsc' => ?_, R.fwdSpec, ?_, hcub₃,
      fun fc₁ h1 fc₂ h2 hne lp₁ hl₁ lp₂ hl₂ => ?_, hcard₃⟩, ?_⟩
  · by_cases heq : sc' = sc
    · subst heq
      rw [Function.update_self, nibblePref_init_zero, Nat.add_zero]
      exact R.env.G_le_half_b
    · rw [Function.update_of_ne heq]
      exact R.hsz sc' hsc'
  · by_cases hmod0 : (rmCnt vp s.mem sc - 1) % rmCap vp s.mem sc = 0
    · dsimp only [rmActiveGlob']
      rw [ite_eq_left hmod0]
      exact (R.hfin_free hmod0).2.2.1
    · dsimp only [rmActiveGlob']
      rw [ite_eq_right hmod0]
      have hpoolG₂ := R.hsw_views.poolG R.env R.hpoolG fun g _ hnin _ =>
        Or.inl fun heq => hnin (heq ▸ R.lp0_mem.2.2.1)
      exact (R.hfin_keep hmod0).2.poolG R.env hpoolG₂ fun _ _ _ => trivial
  · rw [R.pageGOff_eq h1 ((R.hcub fc₁ h1).2.2.1.mem_lt (rmPoolL_sub _ _ _ _ _ hl₁)),
      R.pageGOff_eq h2 ((R.hcub fc₂ h2).2.2.1.mem_lt (rmPoolL_sub _ _ _ _ _ hl₂))]
    exact R.hdisjG fc₁ h1 fc₂ h2 hne lp₁ (rmPoolL_sub _ _ _ _ _ hl₁) lp₂
      (rmPoolL_sub _ _ _ _ _ hl₂)
  · rw [vbaActivePageCount_eq_cardGlob hcub₃ hcard₃, vbaActivePageCount_eq_cardGlob R.hcub R.hcardG]
    dsimp only [rmActiveGlob']
    split_ifs
    · exact Finset.card_erase_le
    · exact le_rfl

end

end RemoveStep

/-! ## Section 4: `vbaRemoveCoreGenProg` Contract and Non-Vacuous Witness -/

private theorem vbaRemoveCore_nonzero {vp : VBAParams} {s : Memory.State}
    {arr : ℕ → MiniArray ℕ vp.G} {sc : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hrep : VarBitArrayRep vp arr s.mem) (hsc : sc < vbaNumSc vp)
    (hc0 : rmC vp s.mem sc ≠ 0) :
    let c := rmC vp s.mem sc
    Memory.FramedTriple vp.frp.w s
      (do
        if c ≤ vp.frp.b / 16 + 1 then
          let fc₁ := sc / (2 ^ (6 * vp.ell) / vp.G)
          if fc₁ < vp.numCubbies ∧ 0 < 2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell) then
            let info ← vbaReadTailInfoGenProg
              ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
                vp.numCubbies, vp.instIdx, vp.maxPages, fc₁, c⟩
            let ((cnt, tailLoc), (tailGOff, tailSlab)) := info
            if 0 < cnt ∧ cnt ≤ 2 ^ (6 * vp.ell) ∧ tailLoc < 2 ^ (4 * vp.ell) then
              vbaSwapAndClearScGenProg
                ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
                  vp.numCubbies, vp.instIdx, vp.maxPages, sc, vbaScDir vp s.mem sc, tailSlab⟩
              let cntNew := cnt - 1
              vbaFinishRemoveClassGenProg
                ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
                  vp.numCubbies, vp.instIdx, vp.maxPages, fc₁, c, cntNew, tailLoc, tailGOff⟩
            else pure ()
          else pure ()
        else pure ())
      42 (vbaOwnedWords vp)
      fun _ s' =>
        Memory.WellFormed vp.frp.w s' ∧
        VBAModifiesOnly vp s s' ∧
        VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0)) s'.mem ∧
        vbaActivePageCount vp s'.mem ≤ vbaActivePageCount vp s.mem := by
  intro c
  let fc := rmFc vp sc
  obtain ⟨locPagesOf, activeGlob, hsz, hfwd, hpoolG, hcub, hdisjG, hcardG⟩ := hrep
  have hfc : fc < vp.numCubbies := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hsc)
  obtain ⟨hhOld_lt, _, _, hcne⟩ :=
    hfwd fc hfc (rmLocSc vp sc) (Nat.mod_lt sc hctx.env.scPerCubby_pos)
  dsimp only at hhOld_lt hcne
  have hsc_dec : fc * vbaScPerCubby vp + rmLocSc vp sc = sc := Nat.div_add_mod' sc _
  rw [hsc_dec] at hhOld_lt hcne
  obtain ⟨hc1, hcM, _, k₀, hk0_lt, hlp0_eq, hsl0_eq, hhOld_pack, _, _, hown_k0⟩ := hcne hc0
  have hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b) := Finset.mem_Icc.mpr ⟨hc1, hcM⟩
  obtain ⟨_, _, hpoolL, _, _, _, hcls⟩ := hcub fc hfc
  obtain ⟨hcap_pos, _, hcnt_lt, htl_lt, _, hlen_c, _, _, hown_c⟩ := hcls c hc_in
  have hcnt_pos : 0 < rmCnt vp s.mem sc := (Nat.zero_le k₀).trans_lt hk0_lt
  obtain ⟨_, htl_last, _, htl_act, htg_act⟩ := vba_tail_page_mem (hcub fc hfc) hc_in hcnt_pos
  obtain ⟨_, _, _, hg0_act, hbit0⟩ := vba_slot_page_mem (hcub fc hfc) hc_in hk0_lt
  dsimp only [c, rmC] at hg0_act hbit0
  rw [← hlp0_eq] at hg0_act
  rw [← hsl0_eq] at hbit0
  have hown_tail := hown_c (rmCnt vp s.mem sc - 1) (Nat.sub_lt hcnt_pos Nat.one_pos)
  dsimp only at hown_tail
  rw [(pred_div_eq_ceil_div_sub_one hcnt_pos hcap_pos).2, ← hlen_c, htl_last] at hown_tail
  simp only [show c ≤ vp.frp.b / 16 + 1 from hcM,
    show sc / (2 ^ (6 * vp.ell) / vp.G) < vp.numCubbies from hfc,
    show 0 < 2 ^ (3 * vp.ell) / (40 * c + 6 * vp.ell) from hcap_pos, and_self, ↓reduceIte]
  refine ((vbaReadTailInfoGenProg_framedTriple hctx hfc hc1 hcM hcnt_pos
    (hpoolG.mem_lt htg_act)).call (Set.empty_subset _) (c₂ := 14 + 22)
      fun info s₁ ⟨hs₁, hinfo⟩ _ => ?_).mono (by decide) fun _ _ => id
  rw [hs₁, hinfo]
  dsimp only
  unfold vbaPLocal at htl_lt
  rw [ite_eq_left ⟨hcnt_pos, hcnt_lt.le, htl_lt⟩]
  refine ((vbaSwapAndClearScGenProg_framedTriple hctx hwf hsc hhOld_lt hc1 hcM
    (fun _ => hpoolG.mem_lt hg0_act) (fun _ => hbit0)
    (fun _ => hown_tail.1)).wellFormed hwf).call subset_rfl (c₂ := 22)
    fun _ s₂ ⟨⟨hmod₂, hsw_clr, hsw_swap, hsw_views⟩, hwf₂⟩ _ => ?_
  have hpoolL₂ := hsw_views.poolL hfc hpoolL trivial (fun _ _ => trivial)
  have hpoolG₂ := hsw_views.poolG hctx.env hpoolG fun _ _ hn _ =>
    Or.inl fun heq => hn (heq ▸ hg0_act)
  refine (vbaFinishRemoveClassGenProg_framedTriple (hctx.of_mod hmod₂) hwf₂ hfc hc1 hcM
    ((Nat.sub_le _ 1).trans_lt hcnt_lt) htl_act htg_act hpoolL₂ hpoolG₂).mono
    (by decide) fun _ s₃ ⟨hwf₃, hmod₃, hfin_p, hfin_k, hfin_f⟩ =>
      ⟨hwf₃, hmod₂.trans hmod₃, (⟨hctx.env, hsc, hsz, hfwd, hpoolG, hcub, hdisjG, hcardG,
        hhOld_lt, hc1, hcM, hk0_lt, hlp0_eq, hsl0_eq, hhOld_pack, hown_k0, hsw_clr, hsw_swap,
        hsw_views, hfin_p, hfin_k, hfin_f⟩ :
        RemoveStep vp arr s s₂ s₃ locPagesOf activeGlob sc k₀).rep_post⟩

/-- `Memory.FramedTriple` specification for `vbaRemoveCoreGenProg`: removes logical sub-chunk
`sc < vbaNumSc vp` from its size class by swapping in the tail slab of that class and recycling
any newly emptied local/global tail page, preserving `Memory.WellFormed`, `VBAModifiesOnly vp`,
`VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0))`, and monotonicity of
`vbaActivePageCount vp` within `memoryCost ≤ 44` over `vbaOwnedWords vp`. -/
public theorem vbaRemoveCoreGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {arr : ℕ → MiniArray ℕ vp.G} {sc : ℕ}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hrep : VarBitArrayRep vp arr s.mem) (hsc : sc < vbaNumSc vp) :
    Memory.FramedTriple vp.frp.w s
      (vbaRemoveCoreGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, sc⟩)
      44 (vbaOwnedWords vp)
      fun _ s' =>
        Memory.WellFormed vp.frp.w s' ∧
        VBAModifiesOnly vp s s' ∧
        VarBitArrayRep vp (Function.update arr sc (MiniArray.init 0)) s'.mem ∧
        vbaActivePageCount vp s'.mem ≤ vbaActivePageCount vp s.mem := by
  obtain ⟨h10e, _, _⟩ := vbaEnv_arith hctx.env
  have hG_pos : 0 < vp.G := Nat.lt_of_lt_of_le (by decide) hctx.env.G_ge
  have hread : Memory.FramedTriple vp.frp.w s
      (readPackedGenProg (((vp.frp.base, vp.offAux), (8 * vp.ell, vp.frp.w)), sc))
      2 ∅ fun r t => r = vbaScDir vp s.mem sc ∧ t = s := by
    have h := ft_readAux hctx (r := 0) (by decide) hsc hctx.env.dir_le_reg
    rwa [Nat.zero_mul, Nat.add_zero] at h
  rw [vbaRemoveCoreGenProg_eq]
  simp only [pure_bind, Nat.one_shiftLeft, h10e, hG_pos,
    show 0 < 2 ^ (6 * vp.ell) / vp.G from hctx.env.scPerCubby_pos,
    show sc < vp.numCubbies * (2 ^ (6 * vp.ell) / vp.G) from hsc,
    Nat.and_two_pow_sub_one_eq_mod, and_self, ↓reduceIte]
  refine (?_ : Memory.FramedTriple vp.frp.w s _ (2 + 42) (vbaOwnedWords vp) _).mono
    (by decide) fun _ _ => id
  framed_triple_step
  by_cases hc0 : rmC vp s.mem sc = 0
  · simp only [hc0, ↓reduceIte]
    obtain ⟨_, _, _, hfwd, _⟩ := id hrep
    have hfc : sc / vbaScPerCubby vp < vp.numCubbies :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hsc)
    obtain ⟨_, h0, _⟩ := hfwd _ hfc _ (Nat.mod_lt sc hctx.env.scPerCubby_pos)
    rw [Nat.div_add_mod' sc (vbaScPerCubby vp)] at h0
    rw [(Function.update_eq_self_iff (f := arr) (a := sc)).mpr (h0.mp hc0).symm]
    exact Memory.FramedTriple.pure (c := 42) ⟨hwf, VBAModifiesOnly.refl vp s, hrep, le_rfl⟩
  · simp only [hc0, ↓reduceIte]
    exact vbaRemoveCore_nonzero hctx hwf hrep hsc hc0

/-- Closed non-vacuity check inhabiting `VBAWriteCtx`, `Memory.WellFormed`, `VarBitArrayRep`,
and `vbaRemoveCoreGenProg_framedTriple` at `w = 266369`. -/
private example : ∃ (vp : VBAParams) (s : Memory.State) (arr : ℕ → MiniArray ℕ vp.G),
    VBAWriteCtx 266369 vp s.frontier ∧ Memory.WellFormed 266369 s ∧ VarBitArrayRep vp arr s.mem ∧
    Memory.FramedTriple 266369 s
      (vbaRemoveCoreGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, 0⟩)
      44 (vbaOwnedWords vp)
      (fun _ s' =>
        Memory.WellFormed 266369 s' ∧ VBAModifiesOnly vp s s' ∧
        VarBitArrayRep vp (Function.update arr 0 (MiniArray.init 0)) s'.mem ∧
        vbaActivePageCount vp s'.mem ≤ vbaActivePageCount vp s.mem) := by
  obtain ⟨vp, s, ⟨henv, _, hfrA, hfrM⟩, hwf, h32, hmeta_eq, _, hcub⟩ := VBAPre.exists_witness
  let s₀ : Memory.State := ⟨fun _ => 0, s.frontier⟩
  have hwf₀ : Memory.WellFormed vp.frp.w s₀ :=
    ⟨henv.w_eq.symm ▸ hwf.frontier_fits, fun _ => Nat.two_pow_pos _⟩
  have hctx₀ : VBAWriteCtx vp.frp.w vp s₀.frontier :=
    ⟨henv.w_eq.symm ▸ henv, ⟨by omega, by omega, Or.inl hmeta_eq.ge⟩, hfrA, henv.w_eq.symm ▸ hfrM⟩
  have hrep₀ : VarBitArrayRep vp (fun _ => MiniArray.init 0) s₀.mem :=
    vbaRep_of_zero (henv.w_eq ▸ henv) ⟨rfl, rfl⟩ (fun _ _ => rfl)
  have hsc₀ : 0 < vbaNumSc vp := Nat.mul_pos hcub henv.scPerCubby_pos
  refine ⟨vp, s₀, _, ?_, ?_, hrep₀, ?_⟩
  · rwa [← henv.w_eq]
  · rwa [← henv.w_eq]
  · rw [← henv.w_eq]
    exact vbaRemoveCoreGenProg_framedTriple hctx₀ hwf₀ hrep₀ hsc₀

/-- Closed non-vacuity check instantiating `vbaFinishRemoveClassGenProg_framedTriple` on a
non-empty keep-branch witness (`fc = 0`, `c = 1`, `cntNew = 1`, `tailLoc = 0`, `tailGOff = 0`,
`activeLoc = {0}`, `activeGlob = {0}`) at `w = 266369`. -/
private example : ∃ (vp : VBAParams) (s : Memory.State),
    VBAWriteCtx 266369 vp s.frontier ∧ Memory.WellFormed 266369 s ∧
    Memory.FramedTriple 266369 s
      (vbaFinishRemoveClassGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, 0, 1, 1, 0, 0⟩)
      22 (vbaOwnedWords vp)
      (fun _ s' => Memory.WellFormed 266369 s' ∧ VBAModifiesOnly vp s s') := by
  obtain ⟨vp, s, ⟨henv, _, hfrA, hfrM⟩, hwf, _, hmeta_eq, hmax, hcub⟩ := VBAPre.exists_witness
  have hell := henv.ell_ge
  let m₁ := writePacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w
    (fun _ => 0) 0 (2 ^ (5 * vp.ell))
  let s₀ : Memory.State :=
    ⟨Function.update m₁ (vp.frp.base + 16 + 2 * vp.instIdx + 1) 1, s.frontier⟩
  have hctx₀ : VBAWriteCtx vp.frp.w vp s₀.frontier :=
    ⟨henv.w_eq.symm ▸ henv, ⟨by omega, by omega, Or.inl hmeta_eq.ge⟩, hfrA, henv.w_eq.symm ▸ hfrM⟩
  have hwf₀ : Memory.WellFormed vp.frp.w s₀ := ⟨henv.w_eq.symm ▸ hwf.frontier_fits, fun a => by
    dsimp only [s₀]
    by_cases ha : a = vp.frp.base + 16 + 2 * vp.instIdx + 1
    · rw [ha, Function.update_self]
      exact Nat.one_lt_two_pow hctx₀.env.w_pos.ne'
    · rw [Function.update_of_ne ha]
      exact writePacked_lt_two_pow (vbaEnv_arith hctx₀.env).1.le
        (fun _ => Nat.two_pow_pos _) 0 (2 ^ (5 * vp.ell)) a⟩
  have haux0 : vbaAux1 vp s₀.mem 0 = 2 ^ (5 * vp.ell) :=
    (Nat.one_mul vp.regWords ▸ vba_readPacked_of_write_hdr hctx₀.env hctx₀.disj
      (off := 1) (r := 1) (k := 10 * vp.ell) (idx := 0) (val := 1) (by decide) m₁).trans
      (readPacked_writePacked_self _ _ _ _ _ (Nat.pow_lt_pow_right Nat.one_lt_two (by omega)))
  refine ⟨vp, s₀, henv.w_eq ▸ hctx₀, henv.w_eq ▸ hwf₀, ?_⟩
  rw [← henv.w_eq]
  exact (vbaFinishRemoveClassGenProg_framedTriple hctx₀ hwf₀ hcub le_rfl (Nat.le_add_left 1 _)
    (Nat.one_lt_two_pow (by omega)) (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)
    (by
      rw [Nat.zero_mul, haux0, Nat.mod_self, Nat.div_self (Nat.two_pow_pos _)]
      exact ⟨[], List.nodup_nil, (fun _ h => nomatch h),
        (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ Nat.one_pos),
        Nat.one_le_two_pow, rfl, rfl⟩)
    (by
      dsimp only [s₀, m₁]
      rw [Function.update_of_ne (by omega), Function.update_self,
        ← Nat.add_zero (vp.frp.base + 16 + 2 * vp.instIdx), ← Nat.one_mul vp.regWords,
        vba_hdr_of_write_aux hctx₀.env hctx₀.disj (r := 1) (off := 0) (by decide)]
      exact ⟨[], List.nodup_nil, (fun _ h => nomatch h),
        (fun x hx => (Finset.mem_singleton.mp hx).symm ▸ Nat.one_pos),
        hmax, rfl, rfl⟩)).mono
    le_rfl fun _ _ ⟨hwf', hmod, _⟩ => ⟨hwf', hmod⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
