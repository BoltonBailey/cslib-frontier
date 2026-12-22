/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayInsertBase
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayInsertSlot
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveCore
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Swap-Compacted Dynamic `VarBitArray` Core Insert and Top-Level Write Contracts

Composes the swap-compacted insertion stage contracts from `VarBitArrayInsertSlot` and the
swap-compacted removal contract from `VarBitArrayRemoveCore` into full `Memory.FramedTriple`
specifications for `vbaInsertCoreGenProg` and `vbaWriteGenProg`, together with cross-instance
heap-frame preservation corollaries for `VarBitArrayRep` and `vbaActivePageCount`.

## Main definitions

* `VBAWritePost`: named postcondition structure shared by `vbaInsertCoreGenProg_framedTriple` and
  `vbaWriteGenProg_framedTriple`, bundling `Memory.WellFormed`, `VBAModifiesOnly`,
  `VarBitArrayRep` at the updated logical array, and `vbaActivePageCount ≤ + 1`.

## Main results

* `vbaInsertCoreGenProg_framedTriple`: `Memory.FramedTriple` specification (`cost ≤ 34` over
  `vbaOwnedWords vp`) for `vbaInsertCoreGenProg`, establishing `VBAWritePost` at
  `Function.update arr₀ sc A'`.
* `vbaWriteGenProg_framedTriple`: top-level `Memory.FramedTriple` specification (`cost ≤ 94` over
  `vbaOwnedWords d.vp`) for `vbaWriteGenProg`, establishing `VBAWritePost` at
  `Function.update arr (d.idx / vp.G) ((arr (d.idx / vp.G)).write ⟨d.idx % vp.G, _⟩ d.newVal)`.
* `VarBitArrayRep.of_vbaWrite_other`: cross-instance frame corollary showing `VBAModifiesOnly vp`
  preserves `VarBitArrayRep vp' arr'` for every distinct instance `vp'` sharing `(base, offMeta,
  w, ell, maxPages)` with disjoint `AuxRegion`s.
* `vbaActivePageCount_of_vbaWrite_other`: cross-instance frame corollary showing
  `VBAModifiesOnly vp` preserves `vbaActivePageCount vp'` for every distinct instance `vp'` with
  disjoint `AuxRegion`s.

## Implementation notes

* Reuses `vbaRemoveCoreGenProg_framedTriple`, `vbaPrepareInsertSlotGenProg_framedTriple`,
  `vbaCommitSlabGenProg_framedTriple`, `framedTriple_vbaSubChunkClassGen`,
  `framedTriple_vbaReadSubChunkWordsGen`, `framedTriple_spliceSubChunkGen`,
  `vbaCubby_capacity_bounds`, `VarBitArrayRep.congr_mem`, `VBAFwdSpec.preserve_at`,
  `VBACubbyClsSpec.congr_of_eq`, `VBAOtherViewsEq.poolL`, `VBAOtherViewsEq.poolG`,
  `vbaActivePageCount_congr`, `vbaActivePageCount_eq_cardGlob`, and `vbaPageCountSum_add_one`.
* An inline checked `private example` unpacks `VBAPre.exists_init_witness` at `w = 266369` and
  instantiates `vbaWriteGenProg_framedTriple` by writing a non-zero value into entry `0` of a
  zero-initialized `VarBitArray`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory Finset
open Cslib.DataStructure.Dictionary.KickTree BitPackedArray FourRussians IntrusiveDListPool
  MiniArraySlice

/-! ## Section 1: Shared Postcondition and Arithmetic Helpers -/

/-- Named postcondition structure for swap-compacted dynamic `VarBitArray` insertion and write
specifications (`vbaInsertCoreGenProg_framedTriple` and `vbaWriteGenProg_framedTriple`). -/
public structure VBAWritePost (vp : VBAParams) (arr' : ℕ → MiniArray ℕ vp.G) (s : Memory.State)
    (_ : Unit) (s' : Memory.State) : Prop where
  /-- Output memory remains word-bounded. -/
  wf : Memory.WellFormed vp.frp.w s'
  /-- Memory modifications stay inside `vbaOwnedWords vp` and `vp`'s `SlotMeta` bit slice,
  preserving `frontier`. -/
  mod : VBAModifiesOnly vp s s'
  /-- Representation invariant holds for the updated logical array `arr'`. -/
  rep : VarBitArrayRep vp arr' s'.mem
  /-- Active `SlotMeta` page count increases by at most one page. -/
  activePageCount_le : vbaActivePageCount vp s'.mem ≤ vbaActivePageCount vp s.mem + 1

private abbrev insFc (vp : VBAParams) (sc : ℕ) : ℕ := sc / vbaScPerCubby vp
private abbrev insLocSc (vp : VBAParams) (sc : ℕ) : ℕ := sc % vbaScPerCubby vp

private abbrev insCnt (vp : VBAParams) (mem : ℕ → ℕ) (sc cNew : ℕ) : ℕ :=
  vbaAux1 vp mem (insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew) % 2 ^ (6 * vp.ell)

private abbrev insOldTail (vp : VBAParams) (mem : ℕ → ℕ) (sc cNew : ℕ) : ℕ :=
  vbaAux1 vp mem (insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew) / 2 ^ (6 * vp.ell)

private abbrev insCap (vp : VBAParams) (cNew : ℕ) : ℕ :=
  vbaPageBits vp.ell / vbaSlabBits vp.ell cNew

private abbrev insPoolL (vp : VBAParams) (locPagesOf : ℕ → ℕ → List ℕ) (fc : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c' => (locPagesOf fc c').toFinset)

private abbrev insLocPagesOf' (sc cNew : ℕ) (vp : VBAParams) (prep : VBAPreparedSlot)
    (locPagesOf : ℕ → ℕ → List ℕ) (fc' c' : ℕ) : List ℕ :=
  if prep.newSlot = 0 ∧ fc' = insFc vp sc ∧ c' = cNew then
    locPagesOf (insFc vp sc) cNew ++ [prep.targetLocP]
  else locPagesOf fc' c'

private abbrev insActiveGlob' (prep : VBAPreparedSlot) (activeGlob : Finset ℕ) : Finset ℕ :=
  if prep.newSlot = 0 then insert prep.targetGOff activeGlob else activeGlob

private theorem ceil_div_succ_of_mod_ne {cnt cap : ℕ} (hcap : 0 < cap) (hne : cnt % cap ≠ 0) :
    0 < cnt ∧ ((cnt + 1) + cap - 1) / cap = (cnt + cap - 1) / cap ∧
      cnt / cap = (cnt + cap - 1) / cap - 1 := by
  have h1 := Nat.add_sub_one_div_eq_ite (a := cnt) hcap
  rw [ite_eq_left (Nat.pos_of_ne_zero hne)] at h1
  have h2 : ((cnt + 1) + cap - 1) / cap = cnt / cap + 1 := by
    rw [show cnt + 1 + cap - 1 = cnt + cap by omega, Nat.add_div_right _ hcap]
  exact ⟨Nat.pos_of_ne_zero fun h0 => hne (h0 ▸ Nat.zero_mod cap), h2.trans h1.symm,
    by rw [h1, Nat.add_sub_cancel]⟩

private theorem ceil_div_succ_of_mod_eq {cnt cap : ℕ} (hcap : 0 < cap) (heq : cnt % cap = 0) :
    cnt / cap = (cnt + cap - 1) / cap ∧
      ((cnt + 1) + cap - 1) / cap = (cnt + cap - 1) / cap + 1 := by
  have h1 := Nat.add_sub_one_div_eq_ite (a := cnt) hcap
  rw [ite_eq_right (by omega : ¬ 0 < cnt % cap), Nat.add_zero] at h1
  have h2 : ((cnt + 1) + cap - 1) / cap = cnt / cap + 1 := by
    rw [show cnt + 1 + cap - 1 = cnt + cap by omega, Nat.add_div_right _ hcap]
  exact ⟨h1.symm, by omega⟩

private theorem vba_oldTail_mem {vp : VBAParams} {locPagesOf : ℕ → ℕ → List ℕ}
    {activeGlob : Finset ℕ} {mem : ℕ → ℕ} {fc c : ℕ}
    (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hcub : VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hne : (vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) %
      (vbaPageBits vp.ell / vbaSlabBits vp.ell c) ≠ 0) :
    let raw := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c)
    let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
    raw / 2 ^ (6 * vp.ell) ∈ locPagesOf fc c ∧
      raw / 2 ^ (6 * vp.ell) ∈ insPoolL vp locPagesOf fc ∧
      vbaPageGOff vp mem fc (raw / 2 ^ (6 * vp.ell)) ∈ activeGlob ∧
      (locPagesOf fc c).getD ((raw % 2 ^ (6 * vp.ell)) / cap) 0 = raw / 2 ^ (6 * vp.ell) := by
  obtain ⟨hcap, _, _, _, _, hlen, _, hch, _⟩ := hcub.2.2.2.2.2.2 c hc_in
  obtain ⟨hcnt_pos, _, hdiv⟩ := ceil_div_succ_of_mod_ne hcap hne
  have hlen_pos : 0 < (locPagesOf fc c).length :=
    hlen.symm ▸ Nat.pos_of_ne_zero fun h0 =>
      Nat.not_lt_zero _ (h0 ▸ Nat.div_lt_add_sub_one_div hcnt_pos hcap)
  have hlast := ClassPageChain.getD_last (List.ne_nil_of_length_pos hlen_pos) hch
  have hmem := hlast ▸ List.getD_mem 0 (Nat.sub_lt hlen_pos Nat.one_pos)
  have hact : vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) / 2 ^ (6 * vp.ell) ∈
      insPoolL vp locPagesOf fc :=
    Finset.mem_biUnion.mpr ⟨c, hc_in, List.mem_toFinset.mpr hmem⟩
  exact ⟨hmem, hact, hcub.2.2.2.2.1 _ hact, by rw [hdiv, ← hlen, hlast]⟩

private theorem vba_nz_targetGOff_mem {vp : VBAParams} {s s₁ : Memory.State}
    {locPagesOf : ℕ → ℕ → List ℕ} {activeGlob : Finset ℕ} {fc c : ℕ} {prep : VBAPreparedSlot}
    (hfc : fc < vp.numCubbies) (hc_in : c ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hcub : VBACubbySpec vp locPagesOf activeGlob s.mem fc)
    (hprep : VBAPrepareInsertPost vp s fc c (insPoolL vp locPagesOf fc) activeGlob prep s₁)
    (hz : prep.newSlot ≠ 0) : prep.targetGOff ∈ activeGlob := by
  rw [← hprep.pageGOff_eq, (hprep.nz_otherViews hz).pageGOff fc hfc _ hprep.targetLocP_lt,
    hprep.nz_targetLocP_eq hz]
  exact (vba_oldTail_mem hc_in hcub (hprep.newSlot_eq ▸ hz)).2.2.1

/-! ## Section 2: `VarBitArrayRep` Preservation Across Insertion -/

private structure InsertStep (vp : VBAParams) (arr₀ : ℕ → MiniArray ℕ vp.G)
    (s s₁ s₂ : Memory.State) (locPagesOf : ℕ → ℕ → List ℕ) (activeGlob : Finset ℕ)
    (sc cNew : ℕ) (A' : MiniArray ℕ vp.G) (prep : VBAPreparedSlot) : Prop where
  env : VBAEnv vp.frp.w vp
  hsc : sc < vbaNumSc vp
  harr0 : arr₀ sc = MiniArray.init 0
  hfit' : vp.G + nibblePref A' vp.G ≤ vp.frp.b / 2
  hc0 : cNew ≠ 0
  hc0_iff : cNew = 0 ↔ A' = MiniArray.init 0
  hc1 : 1 ≤ cNew
  hcM : cNew ≤ vbaCMax vp.frp.b
  hc_lb : 8 * (cNew - 1) ≤ vp.G + nibblePref A' vp.G
  hdel_lt : packDelim4 A' < 2 ^ (8 * cNew)
  hdat_lt : packData4 A' < 2 ^ (32 * cNew)
  hcnt1_lt : insCnt vp s.mem sc cNew + 1 < 2 ^ (6 * vp.ell)
  hsz : ∀ sc' < vbaNumSc vp, vp.G + nibblePref (arr₀ sc') vp.G ≤ vp.frp.b / 2
  hfwd : VBAFwdSpec vp arr₀ locPagesOf s.mem
  hpoolG : PoolInv vp.maxPages activeGlob
    (s.mem (vp.frp.base + 16 + 2 * vp.instIdx))
    (s.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s.mem)
  hcub : ∀ fc' < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob s.mem fc'
  hdisjG : ∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
    ∀ lp₁ ∈ insPoolL vp locPagesOf fc₁, ∀ lp₂ ∈ insPoolL vp locPagesOf fc₂,
      vbaPageGOff vp s.mem fc₁ lp₁ ≠ vbaPageGOff vp s.mem fc₂ lp₂
  hcardG : #activeGlob = ∑ fc' ∈ Finset.range vp.numCubbies,
    ∑ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b), (locPagesOf fc' c').length
  hprep : VBAPrepareInsertPost vp s (insFc vp sc) cNew
    (insPoolL vp locPagesOf (insFc vp sc)) activeGlob prep s₁
  hcom : VBACommitSlabPost vp s₁ sc cNew prep.targetLocP prep.targetGOff prep.newSlot
    (packDelim4 A') (packData4 A') () s₂

namespace InsertStep

section
variable {vp : VBAParams} {arr₀ : ℕ → MiniArray ℕ vp.G}
  {s s₁ s₂ : Memory.State} {locPagesOf : ℕ → ℕ → List ℕ} {activeGlob : Finset ℕ}
  {sc cNew : ℕ} {A' : MiniArray ℕ vp.G} {prep : VBAPreparedSlot}
  (I : InsertStep vp arr₀ s s₁ s₂ locPagesOf activeGlob sc cNew A' prep)
include I

private theorem fc_lt : insFc vp sc < vp.numCubbies :=
  Nat.div_lt_of_lt_mul (lt_of_lt_of_eq I.hsc (Nat.mul_comm _ _))

private theorem loc_lt : insLocSc vp sc < vbaScPerCubby vp :=
  Nat.mod_lt sc I.env.scPerCubby_pos

omit I in
private theorem sc_decomp (vp : VBAParams) (sc : ℕ) :
    insFc vp sc * vbaScPerCubby vp + insLocSc vp sc = sc := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod sc (vbaScPerCubby vp)

private theorem c_in : cNew ∈ Finset.Icc 1 (vbaCMax vp.frp.b) :=
  Finset.mem_Icc.mpr ⟨I.hc1, I.hcM⟩

private theorem cap_pos : 0 < insCap vp cNew := (vbaSlabBits_le_pageBits I.env I.hcM).2.2

private theorem aux1_eq {fc' r : ℕ} (hfc' : fc' < vp.numCubbies) (hr : r < 2 * vbaPLocal vp.ell)
    (hne_c : ¬(fc' = insFc vp sc ∧ r = 1 + cNew))
    (hne_h : ¬(prep.newSlot = 0 ∧ fc' = insFc vp sc ∧ r = 0))
    (hne_m : ¬(prep.newSlot = 0 ∧ fc' = insFc vp sc ∧ r = vbaPLocal vp.ell + prep.targetLocP)) :
    vbaAux1 vp s₂.mem (fc' * (2 * vbaPLocal vp.ell) + r) =
      vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + r) := by
  have hpL : 0 < vbaPLocal vp.ell := Nat.two_pow_pos _
  have hcp := vbaOneAddC_lt_pL I.env I.hcM
  have htlp := I.hprep.targetLocP_lt
  have hidx : fc' * (2 * vbaPLocal vp.ell) + r < vp.numCubbies * (2 * vbaPLocal vp.ell) :=
    Nat.mul_comm (2 * vbaPLocal vp.ell) fc' ▸ Nat.mul_add_lt_mul_of_lt_of_lt hfc' hr
  have hnc : fc' * (2 * vbaPLocal vp.ell) + r ≠ insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew :=
    fun he => hne_c (Nat.mul_add_inj_right hr (by omega) (he.trans (Nat.add_assoc _ _ _)))
  refine (I.hcom.otherViews.aux1 _ hidx trivial).trans ?_
  by_cases hz : prep.newSlot = 0
  · refine (I.hprep.zero hz).aux1_other _ hidx (fun he => ?_) (fun he => ?_) hnc
    · obtain ⟨hf, hr0⟩ := Nat.mul_add_inj_right hr (by omega) (he.trans (Nat.add_zero _).symm)
      exact hne_h ⟨hz, hf, hr0⟩
    · obtain ⟨hf, hrm⟩ := Nat.mul_add_inj_right hr (by omega) (he.trans (Nat.add_assoc _ _ _))
      exact hne_m ⟨hz, hf, hrm⟩
  · exact (I.hprep.nz_otherViews hz).aux1 _ hidx hnc

private theorem aux1_cls_fc :
    vbaAux1 vp s₂.mem (insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew) % 2 ^ (6 * vp.ell) =
      insCnt vp s.mem sc cNew + 1 ∧
    vbaAux1 vp s₂.mem (insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew) / 2 ^ (6 * vp.ell) =
      prep.targetLocP := by
  have heq : vbaAux1 vp s₂.mem (insFc vp sc * (2 * vbaPLocal vp.ell) + 1 + cNew) =
      insCnt vp s.mem sc cNew + 1 + prep.targetLocP * 2 ^ (6 * vp.ell) :=
    (I.hcom.otherViews.aux1 _ (vbaAux1_cls_idx_lt I.env.ell_ge I.env.b_le_pow_div I.fc_lt I.hcM)
      trivial).trans I.hprep.cls_eq
  exact ⟨by rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt I.hcnt1_lt],
    by rw [heq, Nat.add_mul_div_of_lt _ I.hcnt1_lt]⟩

private theorem aux1_cls_other {fc' c' : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hnot : ¬(fc' = insFc vp sc ∧ c' = cNew)) :
    vbaAux1 vp s₂.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') =
      vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') := by
  have h1 := vbaOneAddC_lt_pL I.env (Finset.mem_Icc.mp hc').2
  rw [Nat.add_assoc (fc' * _)]
  exact I.aux1_eq hfc' (by omega) (fun ⟨hf, hc⟩ => hnot ⟨hf, by omega⟩)
    (fun ⟨_, _, h⟩ => by omega) (fun ⟨_, _, h⟩ => by omega)

private theorem aux1_meta_eq {fc' lp : ℕ} (hfc' : fc' < vp.numCubbies)
    (hlp : lp < vbaPLocal vp.ell)
    (hne : ¬(prep.newSlot = 0 ∧ fc' = insFc vp sc ∧ lp = prep.targetLocP)) :
    vbaAux1 vp s₂.mem (fc' * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) =
      vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) := by
  have hcp := vbaOneAddC_lt_pL I.env I.hcM
  rw [Nat.add_assoc (fc' * _)]
  exact I.aux1_eq hfc' (by omega) (fun ⟨_, h⟩ => by omega) (fun ⟨_, _, h⟩ => by omega)
    fun ⟨hz, hf, h⟩ => hne ⟨hz, hf, by omega⟩

private theorem prevLoc_eq {fc' c' lp : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b)) (hlp : lp ∈ locPagesOf fc' c') :
    vbaAux1 vp s₂.mem (fc' * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell =
      vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) %
        vbaPLocal vp.ell := by
  have hact : lp ∈ insPoolL vp locPagesOf fc' :=
    Finset.mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr hlp⟩
  exact congrArg (· % vbaPLocal vp.ell) (I.aux1_meta_eq hfc' ((I.hcub fc' hfc').2.2.1.mem_lt hact)
    fun ⟨hz, hf, heq⟩ => (I.hprep.zero hz).targetLocP_not_mem (heq ▸ hf ▸ hact))

private theorem mem_locPagesOf' {fc' c' x : ℕ} :
    x ∈ insLocPagesOf' sc cNew vp prep locPagesOf fc' c' ↔
      x ∈ locPagesOf fc' c' ∨
        (prep.newSlot = 0 ∧ fc' = insFc vp sc ∧ c' = cNew ∧ x = prep.targetLocP) := by
  dsimp only [insLocPagesOf']
  by_cases h : prep.newSlot = 0 ∧ fc' = insFc vp sc ∧ c' = cNew
  · obtain ⟨hz, rfl, rfl⟩ := h
    rw [ite_eq_left ⟨hz, rfl, rfl⟩, List.mem_append, List.mem_singleton]
    exact ⟨fun hm => hm.imp id fun hx => ⟨hz, rfl, rfl, hx⟩, fun hm => hm.imp id fun h' => h'.2.2.2⟩
  · rw [ite_eq_right h]
    exact ⟨Or.inl, fun hm => hm.elim id fun h' => (h ⟨h'.1, h'.2.1, h'.2.2.1⟩).elim⟩

private theorem actLoc'_eq (fc' : ℕ) :
    insPoolL vp (insLocPagesOf' sc cNew vp prep locPagesOf) fc' =
      if prep.newSlot = 0 ∧ fc' = insFc vp sc then
        insert prep.targetLocP (insPoolL vp locPagesOf fc')
      else insPoolL vp locPagesOf fc' := by
  ext x
  by_cases hcond : prep.newSlot = 0 ∧ fc' = insFc vp sc
  · rw [ite_eq_left hcond]
    simp only [insPoolL, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert,
      I.mem_locPagesOf']
    refine ⟨fun ⟨c', hc', hx⟩ => hx.elim (fun ho => Or.inr ⟨c', hc', ho⟩) fun h => Or.inl h.2.2.2,
      fun h => h.elim (fun hx => ⟨cNew, I.c_in, Or.inr ⟨hcond.1, hcond.2, rfl, hx⟩⟩)
        fun ⟨c', hc', ho⟩ => ⟨c', hc', Or.inl ho⟩⟩
  · rw [ite_eq_right hcond]
    simp only [insPoolL, Finset.mem_biUnion, List.mem_toFinset, I.mem_locPagesOf']
    exact exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun h => h.elim id fun h' => (hcond ⟨h'.1, h'.2.1⟩).elim, Or.inl⟩

private theorem pageGOff_old {fc' lp : ℕ} (hfc' : fc' < vp.numCubbies)
    (hlp : lp ∈ insPoolL vp locPagesOf fc') :
    vbaPageGOff vp s₂.mem fc' lp = vbaPageGOff vp s.mem fc' lp := by
  have hlt := (I.hcub fc' hfc').2.2.1.mem_lt hlp
  refine (I.hcom.otherViews.pageGOff fc' hfc' lp hlt).trans ?_
  by_cases hz : prep.newSlot = 0
  · exact (I.hprep.zero hz).pageGOff_other fc' hfc' lp hlt fun he =>
      (I.hprep.zero hz).targetLocP_not_mem ((Prod.mk.inj he).2 ▸ (Prod.mk.inj he).1 ▸ hlp)
  · exact (I.hprep.nz_otherViews hz).pageGOff fc' hfc' lp hlt

private theorem pageGOff_case {fc' lp : ℕ} (hfc' : fc' < vp.numCubbies)
    (hlp : lp ∈ insPoolL vp (insLocPagesOf' sc cNew vp prep locPagesOf) fc') :
    (prep.newSlot = 0 ∧ fc' = insFc vp sc ∧ lp = prep.targetLocP ∧
      vbaPageGOff vp s₂.mem fc' lp = prep.targetGOff) ∨
    (lp ∈ insPoolL vp locPagesOf fc' ∧
      vbaPageGOff vp s₂.mem fc' lp = vbaPageGOff vp s.mem fc' lp) := by
  rw [I.actLoc'_eq fc'] at hlp
  by_cases hnew : prep.newSlot = 0 ∧ fc' = insFc vp sc
  · obtain ⟨hz, rfl⟩ := hnew
    rw [ite_eq_left ⟨hz, rfl⟩] at hlp
    rcases Finset.mem_insert.mp hlp with rfl | hold
    · exact Or.inl ⟨hz, rfl, rfl,
        (I.hcom.otherViews.pageGOff _ I.fc_lt _ I.hprep.targetLocP_lt).trans I.hprep.pageGOff_eq⟩
    · exact Or.inr ⟨hold, I.pageGOff_old I.fc_lt hold⟩
  · rw [ite_eq_right hnew] at hlp
    exact Or.inr ⟨hlp, I.pageGOff_old hfc' hlp⟩

private theorem pageGOff_inj {fc₁ fc₂ lp₁ lp₂ : ℕ}
    (h1 : fc₁ < vp.numCubbies) (h2 : fc₂ < vp.numCubbies)
    (hl1 : lp₁ ∈ insPoolL vp (insLocPagesOf' sc cNew vp prep locPagesOf) fc₁)
    (hl2 : lp₂ ∈ insPoolL vp (insLocPagesOf' sc cNew vp prep locPagesOf) fc₂)
    (heq : vbaPageGOff vp s₂.mem fc₁ lp₁ = vbaPageGOff vp s₂.mem fc₂ lp₂) :
    fc₁ = fc₂ ∧ lp₁ = lp₂ := by
  rcases I.pageGOff_case h1 hl1 with ⟨hz, rfl, rfl, hg1⟩ | ⟨ho1, hg1⟩
  · rcases I.pageGOff_case h2 hl2 with ⟨_, rfl, rfl, _⟩ | ⟨ho2, hg2⟩
    · exact ⟨rfl, rfl⟩
    · exact ((I.hprep.zero hz).targetGOff_not_mem
        ((hg1.symm.trans (heq.trans hg2)) ▸ (I.hcub fc₂ h2).2.2.2.2.1 lp₂ ho2)).elim
  · rcases I.pageGOff_case h2 hl2 with ⟨hz, rfl, rfl, hg2⟩ | ⟨ho2, hg2⟩
    · exact ((I.hprep.zero hz).targetGOff_not_mem
        ((hg2.symm.trans (heq.symm.trans hg1)) ▸ (I.hcub fc₁ h1).2.2.2.2.1 lp₁ ho1)).elim
    · rw [hg1, hg2] at heq
      by_cases hfc : fc₁ = fc₂
      · subst hfc
        exact ⟨rfl, (I.hcub fc₁ h1).2.2.2.2.2.1 lp₁ ho1 lp₂ ho2 heq⟩
      · exact (I.hdisjG fc₁ h1 fc₂ h2 hfc lp₁ ho1 lp₂ ho2 heq).elim

private theorem target_getD :
    (insLocPagesOf' sc cNew vp prep locPagesOf (insFc vp sc) cNew).getD
      (insCnt vp s.mem sc cNew / insCap vp cNew) 0 = prep.targetLocP ∧
      vbaPageGOff vp s₂.mem (insFc vp sc) prep.targetLocP = prep.targetGOff := by
  refine ⟨?_, (I.hcom.otherViews.pageGOff _ I.fc_lt _ I.hprep.targetLocP_lt).trans
    I.hprep.pageGOff_eq⟩
  dsimp only [insLocPagesOf']
  by_cases hz : prep.newSlot = 0
  · obtain ⟨hdiv, _⟩ := ceil_div_succ_of_mod_eq I.cap_pos (I.hprep.newSlot_eq.symm.trans hz)
    have hlen := ((I.hcub _ I.fc_lt).2.2.2.2.2.2 cNew I.c_in).2.2.2.2.2.1
    rw [ite_eq_left ⟨hz, rfl, rfl⟩, hdiv, ← hlen, List.getD_append_singleton,
      ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  · rw [ite_eq_right (fun h => hz h.1), I.hprep.nz_targetLocP_eq hz]
    exact (vba_oldTail_mem I.c_in (I.hcub _ I.fc_lt) (I.hprep.newSlot_eq ▸ hz)).2.2.2

private theorem slab_old {fc' c' k : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let slabW' := vbaSlabBits vp.ell c'
    let cap' := vbaPageBits vp.ell / slabW'
    let lp := (locPagesOf fc' c').getD (k / cap') 0
    (insLocPagesOf' sc cNew vp prep locPagesOf fc' c').getD (k / cap') 0 = lp ∧
    vbaPageGOff vp s₂.mem fc' lp = vbaPageGOff vp s.mem fc' lp ∧
    vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem fc' lp)
      ((k % cap') * slabW') slabW' =
      vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem fc' lp)
        ((k % cap') * slabW') slabW' := by
  intro slabW' cap' lp
  obtain ⟨hcap', _, _, _, hnd', hlen', _, _, _⟩ := (I.hcub fc' hfc').2.2.2.2.2.2 c' hc'
  have hk_div : k / cap' < (locPagesOf fc' c').length :=
    hlen'.symm ▸ Nat.div_lt_add_sub_one_div hk hcap'
  have hlp_mem : lp ∈ locPagesOf fc' c' := List.getD_mem 0 hk_div
  have hlp_act : lp ∈ insPoolL vp locPagesOf fc' :=
    Finset.mem_biUnion.mpr ⟨c', hc', List.mem_toFinset.mpr hlp_mem⟩
  have hg_act := (I.hcub fc' hfc').2.2.2.2.1 lp hlp_act
  have hg_lt := I.hpoolG.mem_lt hg_act
  have hbit' : (k % cap') * slabW' + slabW' ≤ vbaPageBits vp.ell :=
    vbaSlabBit_le_pageBits (Nat.mod_lt k hcap')
  refine ⟨by
    dsimp only [insLocPagesOf']
    split_ifs with h
    · obtain ⟨_, rfl, rfl⟩ := h
      rw [List.getD_append_singleton, ite_eq_left hk_div]
    · rfl, I.pageGOff_old hfc' hlp_act, (I.hcom.otherViews.pageSlice _ hg_lt _ _ hbit' ?_).trans
      (I.hprep.pageSlice_eq _ hg_lt _ _ hbit')⟩
  by_cases hz : prep.newSlot = 0
  · exact Or.inl fun he => (I.hprep.zero hz).targetGOff_not_mem (he ▸ hg_act)
  · by_cases hgg : vbaPageGOff vp s.mem fc' lp = prep.targetGOff
    · obtain ⟨hm_t, ha_t, _, hgd_t⟩ :=
        vba_oldTail_mem I.c_in (I.hcub _ I.fc_lt) (I.hprep.newSlot_eq ▸ hz)
      have hpg_tg : vbaPageGOff vp s.mem (insFc vp sc) (insOldTail vp s.mem sc cNew) =
          prep.targetGOff := by
        dsimp only [insOldTail]
        rw [← I.hprep.nz_targetLocP_eq hz, ← (I.hprep.nz_otherViews hz).pageGOff _ I.fc_lt _
          I.hprep.targetLocP_lt, I.hprep.pageGOff_eq]
      have hfc_eq : fc' = insFc vp sc := by_contra fun hne =>
        I.hdisjG fc' hfc' _ I.fc_lt hne lp hlp_act _ ha_t (hgg.trans hpg_tg.symm)
      subst hfc_eq
      have hlp_eq := (I.hcub _ I.fc_lt).2.2.2.2.2.1 lp hlp_act _ ha_t (hgg.trans hpg_tg.symm)
      have hc_eq : c' = cNew := by_contra fun hne =>
        Finset.disjoint_left.mp ((I.hcub _ I.fc_lt).2.2.2.1 c' hc' cNew I.c_in hne)
          (List.mem_toFinset.mpr hlp_mem) (List.mem_toFinset.mpr (hlp_eq ▸ hm_t))
      subst c'
      have hq_eq : k / insCap vp cNew = insCnt vp s.mem sc cNew / insCap vp cNew := by
        obtain ⟨hcnt_pos, _, hdiv⟩ := ceil_div_succ_of_mod_ne I.cap_pos (I.hprep.newSlot_eq ▸ hz)
        have hpos : 0 < (locPagesOf (insFc vp sc) cNew).length :=
          hlen'.symm ▸ (Nat.zero_div _ ▸ Nat.div_lt_add_sub_one_div hcnt_pos I.cap_pos)
        exact List.getD_inj_of_nodup hnd' 0 hk_div
          ((hdiv.trans (congrArg (· - 1) hlen'.symm)).symm ▸ Nat.sub_lt hpos Nat.one_pos)
          (hlp_eq.trans hgd_t.symm)
      have hmod_lt : k % insCap vp cNew < insCnt vp s.mem sc cNew % insCap vp cNew := by
        have h1 := Nat.div_add_mod k (insCap vp cNew)
        have h2 := Nat.div_add_mod (insCnt vp s.mem sc cNew) (insCap vp cNew)
        dsimp only [insCnt, insCap] at hq_eq h1 h2 ⊢
        rw [hq_eq] at h1
        omega
      refine Or.inr (Or.inl ?_)
      rw [I.hprep.newSlot_eq, ← Nat.add_one_mul]
      exact Nat.mul_le_mul_right _ hmod_lt
    · exact Or.inl hgg

private theorem cubbyCls_owner_old {fc' c' k : ℕ} (hfc' : fc' < vp.numCubbies)
    (hc' : c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b))
    (hk : k < vbaAux1 vp s.mem (fc' * (2 * vbaPLocal vp.ell) + 1 + c') % 2 ^ (6 * vp.ell)) :
    let slabW' := vbaSlabBits vp.ell c'
    let cap' := vbaPageBits vp.ell / slabW'
    let lp := (insLocPagesOf' sc cNew vp prep locPagesOf fc' c').getD (k / cap') 0
    let own := vbaReadPageSlice vp s₂.mem (vp.instIdx * vp.maxPages + vbaPageGOff vp s₂.mem fc' lp)
      ((k % cap') * slabW') slabW' / 2 ^ (40 * c')
    own < vbaScPerCubby vp ∧
      vbaScDir vp s₂.mem (fc' * vbaScPerCubby vp + own) =
        c' + lp * 2 ^ vp.ell + (k % cap') * 2 ^ (5 * vp.ell) := by
  obtain ⟨hgetD, hpg, hsl⟩ := I.slab_old hfc' hc' hk
  obtain ⟨hcap', _, _, _, _, hlen', _, _, hown'⟩ := (I.hcub fc' hfc').2.2.2.2.2.2 c' hc'
  obtain ⟨hown_lt, hsc_eq⟩ := hown' k hk
  dsimp only
  rw [hgetD, hpg, hsl]
  have hown_sc_lt := vbaSc_lt_numSc hfc' hown_lt
  have hne_sc : fc' * vbaScPerCubby vp +
      vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages +
        vbaPageGOff vp s.mem fc' ((locPagesOf fc' c').getD
          (k / (vbaPageBits vp.ell / vbaSlabBits vp.ell c')) 0))
        ((k % (vbaPageBits vp.ell / vbaSlabBits vp.ell c')) * vbaSlabBits vp.ell c')
        (vbaSlabBits vp.ell c') / 2 ^ (40 * c') ≠ sc := by
    intro heq
    have hlp_lt := (I.hcub fc' hfc').2.2.1.mem_lt (Finset.mem_biUnion.mpr ⟨c', hc',
      List.mem_toFinset.mpr (List.getD_mem 0 (hlen'.symm ▸ Nat.div_lt_add_sub_one_div hk hcap'))⟩)
    have hdec := scDir_pack_decode
      ((Finset.mem_Icc.mp hc').2.trans_lt (vbaCMax_lt_two_pow_ell I.env.ell_ge I.env.b_le_pow_div))
      hlp_lt ((Nat.mod_lt k hcap').trans_le (Nat.div_le_self _ _))
    have hsc0 := (I.hfwd _ I.fc_lt _ I.loc_lt).2.1
    rw [sc_decomp vp sc] at hsc0
    have h0 := hsc0.mpr I.harr0
    have := (Finset.mem_Icc.mp hc').1
    have hmod : vbaScDir vp s.mem sc % 2 ^ vp.ell = c' := heq ▸ hsc_eq ▸ hdec.2.1
    omega
  rw [I.hcom.otherViews.scDir _ hown_sc_lt hne_sc, I.hprep.scDir_eq _ hown_sc_lt]
  exact ⟨hown_lt, hsc_eq⟩

private theorem fwdSpec :
    VBAFwdSpec vp (Function.update arr₀ sc A')
      (insLocPagesOf' sc cNew vp prep locPagesOf) s₂.mem := by
  intro fc' hfc' locSc' hloc'
  by_cases heq : fc' * vbaScPerCubby vp + locSc' = sc
  · rcases Nat.mul_add_inj_right hloc' I.loc_lt (heq.trans (sc_decomp vp sc).symm) with ⟨rfl, rfl⟩
    obtain ⟨hh_lt, hh_mod, hh_lp, hh_sl⟩ := scDir_pack_decode
      (I.hcM.trans_lt (vbaCMax_lt_two_pow_ell I.env.ell_ge I.env.b_le_pow_div))
      I.hprep.targetLocP_lt
      (I.hprep.newSlot_eq ▸ (Nat.mod_lt _ I.cap_pos).trans_le (Nat.div_le_self _ _))
    dsimp only
    rw [sc_decomp vp sc, Function.update_self, I.hcom.scDir_eq, hh_mod, hh_lp, hh_sl,
      I.aux1_cls_fc.1, I.target_getD.2]
    exact ⟨hh_lt, I.hc0_iff, fun h0 => (I.hc0 h0).elim, fun _ =>
      ⟨I.hc1, I.hcM, I.hc_lb, insCnt vp s.mem sc cNew, Nat.lt_succ_self _, I.target_getD.1.symm,
        I.hprep.newSlot_eq, rfl, I.hcom.delim_eq.trans (Nat.mod_eq_of_lt I.hdel_lt),
        I.hcom.data_eq.trans (Nat.mod_eq_of_lt I.hdat_lt), I.hcom.locSc_eq⟩⟩
  · have hsc'_lt := vbaSc_lt_numSc hfc' hloc'
    refine I.hfwd.preserve_at hfc' hloc' (Function.update_of_ne heq _ _)
      ((I.hcom.otherViews.scDir _ hsc'_lt heq).trans (I.hprep.scDir_eq _ hsc'_lt))
      fun hc_in k hk _ _ _ => ⟨?_, I.slab_old hfc' hc_in hk⟩
    by_cases hf : fc' = insFc vp sc ∧
        vbaScDir vp s.mem (fc' * vbaScPerCubby vp + locSc') % 2 ^ vp.ell = cNew
    · rcases hf with ⟨rfl, hc_eq⟩
      rw [hc_eq] at hk ⊢
      rw [I.aux1_cls_fc.1]
      exact hk.trans (Nat.lt_succ_self _)
    · rw [I.aux1_cls_other hfc' hc_in hf]
      exact hk

private theorem cubbyCls_cNew :
    VBACubbyClsSpec vp (insLocPagesOf' sc cNew vp prep locPagesOf) s₂.mem (insFc vp sc) cNew := by
  obtain ⟨_, _, _, hold_lt, hnd, hlen, _, hch, _⟩ := (I.hcub _ I.fc_lt).2.2.2.2.2.2 cNew I.c_in
  dsimp only [VBACubbyClsSpec]
  rw [I.aux1_cls_fc.1, I.aux1_cls_fc.2]
  have hch' := ClassPageChain.congr_prev (fun lp hlp => (I.prevLoc_eq I.fc_lt I.c_in hlp).symm) hch
  refine ⟨I.cap_pos, readPacked_lt _ _ _ _ _, I.hcnt1_lt, I.hprep.targetLocP_lt, ?_⟩
  suffices h : _ ∧ _ ∧ _ from ⟨h.1, h.2.1, fun hz => (Nat.succ_ne_zero _ hz).elim, h.2.2,
    fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (I.cubbyCls_owner_old I.fc_lt I.c_in)
      fun he => by
        subst he
        rw [I.target_getD.1, I.target_getD.2, ← I.hprep.newSlot_eq, I.hcom.locSc_eq,
          sc_decomp vp sc, I.hcom.scDir_eq]
        exact ⟨I.loc_lt, rfl⟩⟩
  dsimp only [insLocPagesOf']
  by_cases hz : prep.newSlot = 0
  · obtain ⟨_, hceil⟩ := ceil_div_succ_of_mod_eq I.cap_pos (I.hprep.newSlot_eq.symm.trans hz)
    have hmeta := (I.hcom.otherViews.aux1 _ (vbaAux1_meta_idx_lt I.fc_lt I.hprep.targetLocP_lt)
      trivial).trans (I.hprep.zero hz).meta_eq
    rw [ite_eq_left ⟨hz, rfl, rfl⟩]
    exact ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun _ hm _ hy h =>
        (I.hprep.zero hz).targetLocP_not_mem (Finset.mem_biUnion.mpr ⟨cNew, I.c_in,
          List.mem_toFinset.mpr ((h.trans (List.mem_singleton.mp hy)) ▸ hm)⟩)⟩,
      by rw [List.length_append, List.length_singleton, hlen, hceil],
      ClassPageChain.snoc hch' fun _ => by rw [hmeta, Nat.mod_eq_of_lt hold_lt]⟩
  · obtain ⟨_, hceil, _⟩ := ceil_div_succ_of_mod_ne I.cap_pos (I.hprep.newSlot_eq ▸ hz)
    rw [ite_eq_right (fun h => hz h.1), I.hprep.nz_targetLocP_eq hz]
    exact ⟨hnd, hlen.trans hceil.symm, hch'⟩

private theorem cubbySpec {fc' : ℕ} (hfc' : fc' < vp.numCubbies) :
    VBACubbySpec vp (insLocPagesOf' sc cNew vp prep locPagesOf)
      (insActiveGlob' prep activeGlob) s₂.mem fc' := by
  obtain ⟨_, _, hpoolL', hdisjL', hact_inG', _, hcls'⟩ := I.hcub fc' hfc'
  refine ⟨readPacked_lt _ _ _ _ _, fun _ _ => readPacked_lt _ _ _ _ _, ?_,
    fun c₁ hc₁ c₂ hc₂ hne => Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_,
    fun lp hlp => ?_, fun lp₁ h1 lp₂ h2 heq => (I.pageGOff_inj hfc' hfc' h1 h2 heq).2,
    fun c' hc' => ?_⟩
  · change PoolInv _ (insPoolL vp (insLocPagesOf' sc cNew vp prep locPagesOf) fc') _ _ _
    rw [I.actLoc'_eq fc']
    by_cases hnew : prep.newSlot = 0 ∧ fc' = insFc vp sc
    · obtain ⟨hz, rfl⟩ := hnew
      rw [ite_eq_left ⟨hz, rfl⟩]
      exact I.hcom.otherViews.poolL I.fc_lt (I.hprep.zero hz).poolL trivial fun _ _ => trivial
    · have hhdr := I.aux1_eq hfc' (r := 0) (Nat.mul_pos Nat.two_pos (Nat.two_pow_pos _))
        (fun ⟨_, h⟩ => by omega) (fun ⟨hz, hf, _⟩ => hnew ⟨hz, hf⟩)
        (fun ⟨_, _, h⟩ => Nat.ne_of_gt (Nat.add_pos_left (Nat.two_pow_pos (4 * vp.ell)) _) h.symm)
      rw [Nat.add_zero] at hhdr
      rw [ite_eq_right hnew, hhdr]
      exact hpoolL'.congr_next fun lp hbp _ => congrArg (· / vbaPLocal vp.ell)
        (I.aux1_meta_eq hfc' (hbp.trans_le hpoolL'.bp_le) fun ⟨hz, hf, _⟩ => hnew ⟨hz, hf⟩).symm
  · rcases I.mem_locPagesOf'.mp (List.mem_toFinset.mp hx₁) with h1 | ⟨hz, rfl, rfl, rfl⟩ <;>
    rcases I.mem_locPagesOf'.mp (List.mem_toFinset.mp hx₂) with h2 | ⟨hz', hf, hce, hx⟩
    · exact Finset.disjoint_left.mp (hdisjL' c₁ hc₁ c₂ hc₂ hne)
        (List.mem_toFinset.mpr h1) (List.mem_toFinset.mpr h2)
    · exact (I.hprep.zero hz').targetLocP_not_mem (Finset.mem_biUnion.mpr
        ⟨c₁, hc₁, List.mem_toFinset.mpr (hf ▸ hx ▸ h1)⟩)
    · exact (I.hprep.zero hz).targetLocP_not_mem (Finset.mem_biUnion.mpr
        ⟨c₂, hc₂, List.mem_toFinset.mpr h2⟩)
    · exact hne hce.symm
  · dsimp only [insActiveGlob']
    rcases I.pageGOff_case hfc' hlp with ⟨hz, _, _, hg⟩ | ⟨ho, hg⟩
    · rw [ite_eq_left hz, hg]
      exact Finset.mem_insert_self _ _
    · rw [hg]
      split_ifs
      · exact Finset.mem_insert_of_mem (hact_inG' lp ho)
      · exact hact_inG' lp ho
  · by_cases hcc : fc' = insFc vp sc ∧ c' = cNew
    · rcases hcc with ⟨rfl, rfl⟩
      exact I.cubbyCls_cNew
    · exact (hcls' c' hc').congr_of_eq (ite_eq_right fun h => hcc h.2)
        (I.aux1_cls_other hfc' hc' hcc) (fun lp hlp => I.prevLoc_eq hfc' hc' hlp)
        (fun k hk => I.cubbyCls_owner_old hfc' hc' hk)

private theorem poolG :
    PoolInv vp.maxPages (insActiveGlob' prep activeGlob)
      (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (s₂.mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx s₂.mem) := by
  dsimp only [insActiveGlob']
  by_cases hz : prep.newSlot = 0
  · rw [ite_eq_left hz]
    exact I.hcom.otherViews.poolG I.env (I.hprep.zero hz).poolG fun _ _ hnin =>
      Or.inl fun he => hnin (he ▸ Finset.mem_insert_self _ _)
  · rw [ite_eq_right hz]
    exact I.hcom.otherViews.poolG I.env
      ((I.hprep.nz_otherViews hz).poolG I.env I.hpoolG fun _ _ _ => trivial)
      fun _ _ hnin => Or.inl fun he =>
        hnin (he ▸ vba_nz_targetGOff_mem I.fc_lt I.c_in (I.hcub _ I.fc_lt) I.hprep hz)

private theorem cardGlob :
    #(insActiveGlob' prep activeGlob) = ∑ fc' ∈ Finset.range vp.numCubbies,
      ∑ c' ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
        (insLocPagesOf' sc cNew vp prep locPagesOf fc' c').length := by
  dsimp only [insActiveGlob']
  by_cases hz : prep.newSlot = 0
  · rw [ite_eq_left hz, Finset.card_insert_of_notMem (I.hprep.zero hz).targetGOff_not_mem, I.hcardG]
    exact vbaPageCountSum_add_one I.fc_lt I.c_in
      (by simp only [insLocPagesOf', hz, and_self, ↓reduceIte, List.length_append,
        List.length_singleton])
      fun _ _ _ _ hne => by
        dsimp only [insLocPagesOf']
        rw [ite_eq_right fun h => hne h.2]
  · rw [ite_eq_right hz, I.hcardG]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      dsimp only [insLocPagesOf']
      rw [ite_eq_right fun h => hz h.1]

end

end InsertStep

/-! ## Section 3: `vbaInsertCoreGenProg_framedTriple` and `vbaWriteGenProg_framedTriple` -/

/-- `Memory.FramedTriple` specification for `vbaInsertCoreGenProg`: inserts logical sub-chunk
`sc < vbaNumSc vp` with packed `(packDelim4 A', packData4 A')` into size class `cNew`, preserving
`VBAWritePost` (`Memory.WellFormed`, `VBAModifiesOnly`, `VarBitArrayRep` at
`Function.update arr₀ sc A'`, and `vbaActivePageCount ≤ + 1`) within `cost ≤ 34` over
`vbaOwnedWords vp`. -/
public theorem vbaInsertCoreGenProg_framedTriple {vp : VBAParams} {s : Memory.State}
    {arr₀ : ℕ → MiniArray ℕ vp.G} {sc cNew : ℕ} {A' : MiniArray ℕ vp.G}
    (hctx : VBAWriteCtx vp.frp.w vp s.frontier) (hwf : Memory.WellFormed vp.frp.w s)
    (hrep : VarBitArrayRep vp arr₀ s.mem) (hsc : sc < vbaNumSc vp)
    (harr0 : arr₀ sc = MiniArray.init 0)
    (hbudget : vbaActivePageCount vp s.mem + 1 ≤ vp.maxPages)
    (hfit' : vp.G + nibblePref A' vp.G ≤ vp.frp.b / 2)
    (hc0_iff : cNew = 0 ↔ A' = MiniArray.init 0)
    (hcne : cNew ≠ 0 →
      1 ≤ cNew ∧ cNew ≤ vbaCMax vp.frp.b ∧
      8 * (cNew - 1) ≤ vp.G + nibblePref A' vp.G ∧
      packDelim4 A' < 2 ^ (8 * cNew) ∧
      packData4 A' < 2 ^ (32 * cNew)) :
    Memory.FramedTriple vp.frp.w s
      (vbaInsertCoreGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, sc, cNew, packDelim4 A', packData4 A'⟩)
      34 (vbaOwnedWords vp) (VBAWritePost vp (Function.update arr₀ sc A') s) := by
  rw [vbaInsertCoreGenProg_eq]
  by_cases hc0 : cNew = 0
  · rw [ite_eq_left hc0, (Function.update_eq_self_iff (f := arr₀) (a := sc)).mpr
      ((hc0_iff.mp hc0).trans harr0.symm)]
    exact Memory.FramedTriple.pure (c := 34) ⟨hwf, VBAModifiesOnly.refl vp s, hrep, Nat.le_succ _⟩
  · obtain ⟨hc1, hcM, hc_lb, hdel_lt, hdat_lt⟩ := hcne hc0
    obtain ⟨locPagesOf, activeGlob, hsz, hfwd, hpoolG, hcub, hdisjG, hcardG⟩ := id hrep
    have hfc : insFc vp sc < vp.numCubbies :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hsc (Nat.mul_comm _ _))
    have hc_in : cNew ∈ Finset.Icc 1 (vbaCMax vp.frp.b) := Finset.mem_Icc.mpr ⟨hc1, hcM⟩
    obtain ⟨hcap_sum, hcnt_fn⟩ := vbaCubby_capacity_bounds hctx.env hrep hfc
    have hcnt1_lt : insCnt vp s.mem sc cNew + 1 < 2 ^ (6 * vp.ell) :=
      (Nat.succ_le_of_lt (hcnt_fn _ (Nat.mod_lt sc hctx.env.scPerCubby_pos)
        ((hfwd _ hfc _ (Nat.mod_lt sc hctx.env.scPerCubby_pos)).2.1.mpr
          ((Nat.mul_comm _ _ ▸ Nat.div_add_mod sc (vbaScPerCubby vp)).symm ▸ harr0))
        cNew hc_in)).trans_lt (Nat.div_lt_self (Nat.two_pow_pos _) hctx.env.G_ge)
    simp only [hc0, pure_bind, Nat.one_shiftLeft, show cNew ≤ vp.frp.b / 16 + 1 from hcM,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 6 ≤ 10)) (vbaEnv_arith hctx.env).1,
      lt_of_lt_of_le (by decide : 0 < 2) hctx.env.G_ge,
      show 0 < 2 ^ (6 * vp.ell) / vp.G from hctx.env.scPerCubby_pos,
      show sc < vp.numCubbies * (2 ^ (6 * vp.ell) / vp.G) from hsc, and_self, ↓reduceIte]
    refine (vbaPrepareInsertSlotGenProg_framedTriple hctx hwf hfc hc1 hcM hcnt1_lt fun _ =>
      ⟨(hcub _ hfc).2.2.1, (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
          List.toFinset_card_le _)).trans_lt ((Finset.sum_congr rfl fun c' hc' =>
          ((hcub _ hfc).2.2.2.2.2.2 c' hc').2.2.2.2.2.1).symm ▸ hcap_sum), hpoolG,
        Nat.lt_of_succ_le (vbaActivePageCount_eq_cardGlob hcub hcardG ▸ hbudget)⟩).call
      subset_rfl (c₂ := 8) fun prep s₁ hprep _ => ?_
    refine (vbaCommitSlabGenProg_framedTriple (hctx.of_mod hprep.mod) hprep.wf hsc hc1 hcM
      hprep.targetLocP_lt (if hz : prep.newSlot = 0 then (hprep.zero hz).targetGOff_lt
        else hpoolG.mem_lt (vba_nz_targetGOff_mem hfc hc_in (hcub _ hfc) hprep hz))
      (hprep.newSlot_eq.symm ▸ vbaSlabBit_le_pageBits
        (Nat.mod_lt _ (vbaSlabBits_le_pageBits hctx.env hcM).2.2))
      (delimNew := packDelim4 A') (dataNew := packData4 A')).mono le_rfl fun _ s₂ hcom => ?_
    let I : InsertStep vp arr₀ s s₁ s₂ locPagesOf activeGlob sc cNew A' prep :=
      ⟨hctx.env, hsc, harr0, hfit', hc0, hc0_iff, hc1, hcM, hc_lb, hdel_lt, hdat_lt, hcnt1_lt,
        hsz, hfwd, hpoolG, hcub, hdisjG, hcardG, hprep, hcom⟩
    have hcub₂ := fun (fc' : ℕ) (hfc' : fc' < vp.numCubbies) => I.cubbySpec hfc'
    refine ⟨hcom.wf, hprep.mod.trans hcom.mod, ⟨insLocPagesOf' sc cNew vp prep locPagesOf,
      insActiveGlob' prep activeGlob, fun sc' hsc' => if he : sc' = sc then
        ((congrArg (Function.update arr₀ sc A') he).trans (Function.update_self sc A' arr₀)).symm ▸
          hfit'
        else (Function.update_of_ne he A' arr₀).symm ▸ hsz sc' hsc', I.fwdSpec, I.poolG, hcub₂,
      fun fc₁ h1 fc₂ h2 hne lp₁ hl₁ lp₂ hl₂ heq => hne (I.pageGOff_inj h1 h2 hl₁ hl₂ heq).1,
      I.cardGlob⟩, ?_⟩
    rw [vbaActivePageCount_eq_cardGlob hcub₂ I.cardGlob, vbaActivePageCount_eq_cardGlob hcub hcardG]
    dsimp only [insActiveGlob']
    split_ifs
    · exact Finset.card_insert_le _ _
    · exact Nat.le_succ _

/-- Top-level `Memory.FramedTriple` specification for `vbaWriteGenProg`: updates logical entry
`d.idx < vbaNumSc d.vp * d.vp.G` to `d.newVal` within `cost ≤ 94` over `vbaOwnedWords d.vp`,
establishing `VBAWritePost` (`Memory.WellFormed`, `VBAModifiesOnly`, `VarBitArrayRep`, and
`vbaActivePageCount ≤ + 1`). -/
public theorem vbaWriteGenProg_framedTriple {w : ℕ} {d : VBAWriteInput} {s : Memory.State}
    {arr : ℕ → MiniArray ℕ d.vp.G}
    (hpre : VBAPre w d.vp s) (hdisj : VBADisjoint w d.vp)
    (hwf : Memory.WellFormed w s) (hfr_rep : FRTablesRep d.vp.frp s.mem)
    (hrep : VarBitArrayRep d.vp arr s.mem)
    (hidx : d.idx < vbaNumSc d.vp * d.vp.G)
    (hbudget : vbaActivePageCount d.vp s.mem + 1 ≤ d.vp.maxPages)
    (hfit_new : d.vp.G + nibblePref
      ((arr (d.idx / d.vp.G)).write
        ⟨d.idx % d.vp.G, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hpre.1.G_ge)⟩
        d.newVal) d.vp.G ≤ d.vp.frp.b / 2) :
    let sc := d.idx / d.vp.G
    let inSc : Fin d.vp.G :=
      ⟨d.idx % d.vp.G, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hpre.1.G_ge)⟩
    Memory.FramedTriple w s (vbaWriteGenProg d) 94 (vbaOwnedWords d.vp)
      (VBAWritePost d.vp (Function.update arr sc ((arr sc).write inSc d.newVal)) s) := by
  have hw_eq := hpre.1.w_eq
  subst hw_eq
  let vp := d.vp
  let sc := d.idx / vp.G
  have hG_pos : 0 < vp.G := lt_of_lt_of_le (by decide) hpre.1.G_ge
  let inSc : Fin vp.G := ⟨d.idx % vp.G, Nat.mod_lt _ hG_pos⟩
  let A' := (arr sc).write inSc d.newVal
  have hsc : sc < vbaNumSc vp := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
  have hctx : VBAWriteCtx vp.frp.w vp s.frontier := ⟨hpre.1, hdisj, hpre.2.2.1, hpre.2.2.2⟩
  obtain ⟨_, _, hsz, _⟩ := id hrep
  have hfit_old : vp.G + nibblePref (arr sc) vp.G ≤ vp.frp.b :=
    (hsz sc hsc).trans (Nat.div_le_self _ _)
  have hfit_new_b : vp.G + nibblePref A' vp.G ≤ vp.frp.b := hfit_new.trans (Nat.div_le_self _ _)
  rw [vbaWriteGenProg_eq]
  simp only [show 0 < d.vp.G from hG_pos, pure_bind, ↓reduceIte]
  refine (framedTriple_vbaReadSubChunkWordsGen hpre hrep hsc).call (Set.empty_subset _) (c₂ := 88)
    fun words s₁ ⟨hs₁, hwords⟩ _ => ?_
  subst s₁
  rw [hwords]
  dsimp only
  refine (framedTriple_spliceSubChunkGen hpre.2.1 hfr_rep (arr sc) inSc d.newVal hfit_old
    hfit_new_b).call (Set.empty_subset _) (c₂ := 80) fun wordsNew s₂ ⟨hs₂, hwNew⟩ _ => ?_
  subst s₂
  rw [hwNew]
  dsimp only
  refine (framedTriple_vbaSubChunkClassGen hpre.2.1 hfr_rep hpre.1.G_ge A' hfit_new).call
    (Set.empty_subset _) (c₂ := 78) fun cNew s₃ ⟨hs₃, hc0_iff, hcne⟩ _ => ?_
  subst s₃
  refine (vbaRemoveCoreGenProg_framedTriple hctx hwf hrep hsc).call subset_rfl (c₂ := 34)
    fun _ s₄ ⟨hwf₄, hmod₄, hrep₄, hpage₄⟩ _ => ?_
  refine (vbaInsertCoreGenProg_framedTriple (hctx.of_mod hmod₄) hwf₄ hrep₄ hsc
    (Function.update_self sc _ arr) ((Nat.add_le_add_right hpage₄ 1).trans hbudget) hfit_new
    hc0_iff hcne).mono le_rfl fun _ s₅ hpost₅ => ?_
  have hrep₅ := hpost₅.rep
  rw [Function.update_idem] at hrep₅
  exact ⟨hpost₅.wf, hmod₄.trans hpost₅.mod, hrep₅,
    hpost₅.activePageCount_le.trans (Nat.add_le_add_right hpage₄ 1)⟩

/-! ## Section 4: Cross-Instance Frame Preservation Corollaries -/

private theorem vba_aux_not_mem_owned {vp vp' : VBAParams} {a : ℕ}
    (hdisj' : VBADisjoint vp'.frp.w vp') (hinst : vp.instIdx < 8)
    (hbase_eq : vp'.frp.base = vp.frp.base)
    (haux_disj : vp'.offAux + 3 * vp'.regWords ≤ vp.offAux ∨
      vp.offAux + 3 * vp.regWords ≤ vp'.offAux)
    (haux_meta' : vp'.offAux + 3 * vp'.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / vp.frp.w + 2 ≤
        vp'.offAux)
    (ha : vp'.frp.base + vp'.offAux ≤ a ∧ a < vp'.frp.base + vp'.offAux + 3 * vp'.regWords) :
    a ∉ vbaOwnedWords vp := by
  have h32A' := hdisj'.1
  rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
  · omega
  · rcases haux_disj with hd1 | hd2 <;> omega
  · rcases haux_meta' with hm1 | hm2 <;> omega

/-- Cross-instance frame corollary: a `VBAModifiesOnly vp s s'` transition preserves
`VarBitArrayRep vp' arr'` for every other dynamic `VarBitArray` instance `vp'`
(`vp'.instIdx ≠ vp.instIdx`) sharing `(base, offMeta, w, ell, maxPages)` with disjoint
`AuxRegion`s. -/
public theorem VarBitArrayRep.of_vbaWrite_other {vp vp' : VBAParams}
    {arr' : ℕ → MiniArray ℕ vp'.G} {s s' : Memory.State}
    (hdisj : VBADisjoint vp.frp.w vp) (hinst : vp.instIdx < 8)
    (henv' : VBAEnv vp'.frp.w vp') (hdisj' : VBADisjoint vp'.frp.w vp')
    (hw_eq : vp'.frp.w = vp.frp.w) (hbase_eq : vp'.frp.base = vp.frp.base)
    (hmeta_eq : vp'.offMeta = vp.offMeta) (hell_eq : vp'.ell = vp.ell)
    (hmp_eq : vp'.maxPages = vp.maxPages) (hi_ne : vp'.instIdx ≠ vp.instIdx)
    (haux_disj : vp'.offAux + 3 * vp'.regWords ≤ vp.offAux ∨
      vp.offAux + 3 * vp.regWords ≤ vp'.offAux)
    (haux_meta' : vp'.offAux + 3 * vp'.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / vp.frp.w + 2 ≤
        vp'.offAux)
    (haux'_meta : vp.offAux + 3 * vp.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp'.instIdx + 1) * vp'.maxPages) * vbaPageBits vp'.ell) / vp.frp.w + 2 ≤
        vp.offAux)
    (hmod : VBAModifiesOnly vp s s') (hrep' : VarBitArrayRep vp' arr' s.mem) :
    VarBitArrayRep vp' arr' s'.mem := by
  have hiI' := henv'.instIdx_lt
  have h32A := hdisj.1
  have h32M := hdisj.2.1
  refine VarBitArrayRep.congr_mem henv' hrep' ⟨?_, ?_⟩
    (fun a ha => hmod.2.1 a (vba_aux_not_mem_owned hdisj' hinst hbase_eq haux_disj haux_meta' ha))
    (fun p ⟨hplo, hphi⟩ => ?_)
  · rw [hbase_eq]
    refine hmod.2.1 _ ?_
    rintro ((⟨h1, h2⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) <;> omega
  · rw [hbase_eq]
    refine hmod.2.1 _ ?_
    rintro ((⟨h1, h2⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) <;> omega
  · rw [hbase_eq, hmeta_eq, hw_eq]
    refine hmod.2.2 p ?_ ?_
    · rw [hell_eq, hmp_eq] at hplo hphi
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · have hm := Nat.mul_le_mul_right (vbaPageBits vp.ell)
          (Nat.mul_le_mul_right vp.maxPages (show vp'.instIdx + 1 ≤ vp.instIdx by omega))
        omega
      · have hm := Nat.mul_le_mul_right (vbaPageBits vp.ell)
          (Nat.mul_le_mul_right vp.maxPages (show vp.instIdx + 1 ≤ vp'.instIdx by omega))
        omega
    · rintro ⟨h1, h2⟩
      have hle := Nat.le_add_right (vp.frp.base + vp.offMeta) (p / vp.frp.w)
      have hdiv : p / vp.frp.w ≤
          (((vp'.instIdx + 1) * vp'.maxPages) * vbaPageBits vp'.ell) / vp.frp.w :=
        Nat.div_le_div_right hphi.le
      rcases haux'_meta with hm1 | hm2 <;> omega

/-- Cross-instance frame corollary: a `VBAModifiesOnly vp s s'` transition preserves
`vbaActivePageCount vp'` for every other dynamic `VarBitArray` instance `vp'` sharing `base` with
disjoint `AuxRegion`s. -/
public theorem vbaActivePageCount_of_vbaWrite_other {vp vp' : VBAParams} {s s' : Memory.State}
    (hmod : VBAModifiesOnly vp s s')
    (henv' : VBAEnv vp'.frp.w vp') (hdisj' : VBADisjoint vp'.frp.w vp')
    (hinst : vp.instIdx < 8) (hbase_eq : vp'.frp.base = vp.frp.base)
    (haux_disj : vp'.offAux + 3 * vp'.regWords ≤ vp.offAux ∨
      vp.offAux + 3 * vp.regWords ≤ vp'.offAux)
    (haux_meta' : vp'.offAux + 3 * vp'.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / vp.frp.w + 2 ≤
        vp'.offAux) :
    vbaActivePageCount vp' s'.mem = vbaActivePageCount vp' s.mem :=
  vbaActivePageCount_congr henv' fun a ⟨hlo, hhi⟩ =>
    hmod.2.1 a (vba_aux_not_mem_owned hdisj' hinst hbase_eq haux_disj haux_meta'
      ⟨by omega, by omega⟩)

/-! ## Section 5: Non-Vacuous Concrete Witness -/

/-- Closed non-vacuity check instantiating `vbaWriteGenProg_framedTriple` on an initialized
zero `VarBitArray` witness at `w = 266369` by writing the non-zero value `5` into entry `0`. -/
private example :
    ∃ (vp : VBAParams) (s : Memory.State) (hG : 0 < vp.G),
      Memory.FramedTriple 266369 s (vbaWriteGenProg ⟨vp, 0, 5⟩) 94 (vbaOwnedWords vp)
        (VBAWritePost vp
          (Function.update (fun _ => MiniArray.init 0) 0
            ((MiniArray.init 0).write ⟨0, hG⟩ 5)) s) := by
  obtain ⟨vp, t, hpre, hwf, hfr, hrep, h32, hmeta_eq, hG, hmp, hcub, hact0⟩ :=
    VBAPre.exists_init_witness
  have hG_pos : 0 < vp.G := by omega
  have hdisj : VBADisjoint 266369 vp := ⟨by omega, by omega, Or.inl hmeta_eq.ge⟩
  have hidx : 0 < vbaNumSc vp * vp.G := Nat.mul_pos (Nat.mul_pos hcub hpre.1.scPerCubby_pos) hG_pos
  have hfit_new : vp.G + nibblePref
      (((fun _ : ℕ => MiniArray.init (K := vp.G) 0) (0 / vp.G)).write
        ⟨0 % vp.G, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hpre.1.G_ge)⟩ 5) vp.G ≤
      vp.frp.b / 2 := by
    dsimp only
    have hnb : nibblePref ((MiniArray.init (K := vp.G) 0).write
        ⟨0 % vp.G, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hpre.1.G_ge)⟩ 5) vp.G ≤ vp.G := by
      rw [nibblePref_full_eq_sum]
      refine (Finset.sum_le_card_nsmul Finset.univ _ 1 fun j _ => ?_).trans_eq
        (by rw [Finset.card_fin, smul_eq_mul, Nat.mul_one])
      dsimp only [MiniArray.write, MiniArray.init]
      by_cases hj : j = ⟨0 % vp.G, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hpre.1.G_ge)⟩
      · rw [hj, Function.update_self]
        have := nibbleSize_le_of_lt_two_pow (v := 5) (a := 4) (by decide)
        omega
      · rw [Function.update_of_ne hj]
        have := nibbleSize_le_of_lt_two_pow (v := 0) (a := 0) (by decide)
        omega
    have := hpre.1.ell_ge
    have := hpre.1.ell_mul_lt_b
    omega
  refine ⟨vp, t, hG_pos, ?_⟩
  simpa only [Nat.zero_div, Nat.zero_mod] using
    vbaWriteGenProg_framedTriple (d := ⟨vp, 0, 5⟩) hpre hdisj hwf hfr hrep hidx
      (show vbaActivePageCount vp t.mem + 1 ≤ vp.maxPages by omega) hfit_new

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
