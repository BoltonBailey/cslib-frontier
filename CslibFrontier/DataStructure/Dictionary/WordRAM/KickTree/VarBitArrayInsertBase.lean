/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayWriteBase
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Swap-Compacted Dynamic `VarBitArray` Insertion and Top-Level Write Subroutines

Implements the Word-RAM dynamic `VarBitArray` sub-chunk size-class classifier
(`vbaSubChunkClassGenProg`), global and cubby-local free-page allocators
(`vbaAllocGlobalPageGenProg`, `vbaAllocLocalPageGenProg`), swap-compacted slab insertion
pipeline (`vbaLinkNewPageGenProg`, `vbaPrepareInsertSlotGenProg`, `vbaCommitSlabGenProg`,
`vbaInsertCoreGenProg`), and the top-level write routine (`vbaWriteGenProg`, composing
`vbaReadSubChunkWordsGenProg`, `MiniArraySlice.spliceSubChunkGenProg`, `vbaSubChunkClassGenProg`,
`vbaRemoveCoreGenProg`, and `vbaInsertCoreGenProg`) with `*_eq` unfolding equations and uniform
width-free `RealizesBounded .exact` (`¬ReadsWidth`) compilation certificates.

For `vbaSubChunkClassGenProg`, this module also establishes the read-only (`∅`-frame)
`Memory.FramedTriple` and `vbaSubChunkClassGenProg_spec` correctness specification. For the
page-allocator, insertion, and top-level write subroutines, this module supplies program
definitions, unfolding equations, and `RealizesBounded .exact` compilation certificates only;
`ValidHistory`, `Memory.FramedTriple`, `VarBitArrayRep` preservation, and constant `memoryCost`
bounds remain tracked under `#5186`.

## Main definitions

* `VBASubChunkClassInput`, `vbaSubChunkClassGenProg`: `O(1)` target size-class classifier over
  `lookupSelect1Prog`.
* `VBAAllocGlobalInput`, `vbaAllocGlobalPageGenProg`, `vbaAllocGlobalPageGenProg_eq`,
  `VBAAllocLocalInput`, `vbaAllocLocalPageGenProg`, `vbaAllocLocalPageGenProg_eq`: global and
  per-cubby local free-page allocators.
* `VBALinkNewPageInput`, `vbaLinkNewPageGenProg`, `vbaLinkNewPageGenProg_eq`,
  `VBAPreparedSlot`, `vbaPrepareInsertSlotGenProg`, `vbaPrepareInsertSlotGenProg_eq`,
  `VBACommitInput`, `vbaCommitSlabGenProg`, `vbaCommitSlabGenProg_eq`: modular insertion stages.
* `VBAInsertInput`, `vbaInsertCoreGenProg`, `vbaInsertCoreGenProg_eq`: top-level sub-chunk
  insertion subroutine.
* `VBAWriteInput`, `vbaWriteWords`, `VBAWritePre`, `vbaWriteGenProg`, `vbaWriteGenProg_eq`:
  top-level swap-compacted dynamic `VarBitArray` write subroutine.

## Main results

* `framedTriple_vbaSubChunkClassGen`, `vbaSubChunkClassGenProg_spec`: `∅`-frame
  `Memory.FramedTriple` (`cost ≤ 2`) and `VBAFwdSpec`-compatible size-class bounds corollary for
  `vbaSubChunkClassGenProg`.
* `realizesBounded_vbaWriteGen`: uniform width-free `RealizesBounded .exact` compilation
  certificate for `vbaWriteGenProg`.

## Implementation notes

* Reuses `MiniArraySlice.spliceSubChunkGenProg` directly rather than wrapping it, matching
  `BitPackedArray.readPageSliceGenProg` / `writePageSliceGenProg` reuse across sibling modules.
* Reuses `FRTablesParams.Valid.mono`, `vbaInstMaxPages_lt_two_pow_w`, and the shared pool/fit
  helpers promoted in `VarBitArrayWriteBase` (`vbaLocalPool_bounds`, `vbaPool_bounds`,
  `vbaPageSlicePre_of_fitM`, `vbaFit_a1`, `vbaFit_a2`, `vbaFc2_lt`, `vbaCubbyClassWords`).
* `realizesBounded_vbaSubChunkClassGen` and `realizesBounded_vbaInsertCoreGen` are kept `private`
  as internal compilation stages feeding `realizesBounded_vbaWriteGen`.
* An inline checked `private example` unpacks `VBAPre.exists_witness` at `w = 266369` to inhabit
  `VBAWritePre` and `Memory.WellFormed` alongside `realizesBounded_vbaWriteGen`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice

/-! ## Section 1: Size-Class Computation (`vbaSubChunkClassGenProg`) -/

/-- Input record for `vbaSubChunkClassGenProg`. -/
structure VBASubChunkClassInput where
  /-- Precomputed Four-Russians table parameters. -/
  frp : FRTablesParams
  /-- Sub-chunk entry count `G`. -/
  G : ℕ
  /-- Packed unary delimiter word. -/
  delimNew : ℕ
  /-- Packed nibble data word. -/
  dataNew : ℕ
deriving Repr, DecidableEq

/-- Explicit `11`-word left-associated encoding of `VBASubChunkClassInput`. -/
private word_enc_structure vbaSubChunkClassWords : VBASubChunkClassInput where
  frp : frTablesParamsWords, G : wordWords, delimNew : wordWords, dataNew : wordWords

/-- `O(1)` computation of the target size class `cNew`: `0` when `d.dataNew = 0`,
`¬(2 ≤ d.G ∧ d.G ≤ d.frp.b)`, or `d.frp.b ≤ select1(d.delimNew &&& (1 <<< d.frp.b - 1), d.G - 1)`,
and otherwise `pLast / 8 + 1`. -/
def vbaSubChunkClassGenProg (d : VBASubChunkClassInput) : Memory.Prog ℕ := do
  if d.dataNew = 0 then
    pure 0
  else if 2 ≤ d.G ∧ d.G ≤ d.frp.b then
    let maskB ← pure ((1 <<< d.frp.b) - 1)
    let dw ← pure (d.delimNew &&& maskB)
    let gm1 ← pure (d.G - 1)
    let pLast ← lookupSelect1Prog (d.frp, (dw, gm1))
    if pLast < d.frp.b then
      pure (pLast / 8 + 1)
    else pure 0
  else pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`vbaSubChunkClassGenProg`. -/
private theorem realizesBounded_vbaSubChunkClassGen :
    RealizesBounded .exact vbaSubChunkClassGenProg vbaSubChunkClassWords
      (WordEncoding.encode (α := ℕ))
      (fun w d s => d.frp.w = w ∧ d.frp.Valid s.frontier) (fun _ _ => 0) := by
  unfold vbaSubChunkClassGenProg
  realize [realizesBounded_lookupSelect1]
  all_goals simp only [Nat.one_shiftLeft] at *
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hv⟩ := h
    subst hEq
    have hb_pos := hv.b_pos
    have h2b := hv.two_le_b
    have hb_le_w := hv.b_le_w
    have h4b_w := hv.four_b_lt_w
    have hw_lt : d.frp.w < 2 ^ d.frp.w := Nat.lt_two_pow_self
    have h8_w : 8 < 2 ^ d.frp.w := by omega
    have h2b_w := hv.two_pow_b_lt_two_pow_w
    have h1b : 1 ≤ 2 ^ d.frp.b := Nat.one_le_two_pow
    have hdw_lt : d.delimNew &&& (2 ^ d.frp.b - 1) < d.frp.powB := by
      rw [hv.powB_eq]
      exact Nat.and_two_pow_sub_one_lt _ _
    have hdw_w : d.delimNew &&& (2 ^ d.frp.b - 1) < 2 ^ d.frp.w :=
      (Nat.and_two_pow_sub_one_lt _ _).trans h2b_w
    try unfold Fits)
  all_goals first
    | exact hv
    | omega

private theorem packData4_eq_zero_iff {G : ℕ} (A : MiniArray ℕ G) :
    packData4 A = 0 ↔ A = MiniArray.init 0 := by
  refine ⟨fun h0 => ?_, fun h => h ▸ packData4_init_zero G⟩
  cases A with
  | mk data =>
    congr
    funext i
    refine Nat.eq_of_testBit_eq fun t => ?_
    rw [Nat.zero_testBit]
    by_cases ht : t < 4 * nibbleSize (data i)
    · rw [← testBit_packData4 ⟨data⟩ i ht, h0, Nat.zero_testBit]
    · exact Nat.testBit_lt_two_pow ((lt_two_pow_four_mul_nibbleSize (data i)).trans_le
        (Nat.pow_le_pow_right two_pos (by omega)))

/-- Read-only (`∅`-frame, `cost ≤ 2`) `Memory.FramedTriple` specification for
`vbaSubChunkClassGenProg`. -/
theorem framedTriple_vbaSubChunkClassGen {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (hG2 : 2 ≤ G) (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b / 2) :
    Memory.FramedTriple frp.w s
      (vbaSubChunkClassGenProg ⟨frp, G, packDelim4 A, packData4 A⟩) 2 ∅ fun cNew t =>
        t = s ∧ (cNew = 0 ↔ A = MiniArray.init 0) ∧
        (cNew ≠ 0 →
          1 ≤ cNew ∧ cNew ≤ vbaCMax frp.b ∧
          8 * (cNew - 1) ≤ G + nibblePref A G ∧
          packDelim4 A < 2 ^ (8 * cNew) ∧
          packData4 A < 2 ^ (32 * cNew)) := by
  have hfit_b : G + nibblePref A G ≤ frp.b := hfit.trans (Nat.div_le_self _ _)
  have hG_le_b : G ≤ frp.b := (Nat.le_add_right _ _).trans hfit_b
  by_cases hdat0 : packData4 A = 0
  · have hA0 : A = MiniArray.init 0 := (packData4_eq_zero_iff A).mp hdat0
    unfold vbaSubChunkClassGenProg
    dsimp only
    simp only [hdat0, ite_true]
    framed_triple
    exact ⟨rfl, ⟨fun _ => hA0, fun _ => rfl⟩, fun hne => (hne rfl).elim⟩
  · have hA_ne : A ≠ MiniArray.init 0 := fun h0 => hdat0 ((packData4_eq_zero_iff A).mpr h0)
    have hd_lt : packDelim4 A < frp.powB :=
      hv.powB_eq ▸ (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos hfit_b)
    have hmaskD : packDelim4 A &&& (1 <<< frp.b - 1) = packDelim4 A := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (hv.powB_eq ▸ hd_lt)]
    have hpLast_sel : select1Entry frp.b (packDelim4 A) (G - 1) = (G - 1) + nibblePref A G := by
      have hs := select1_packDelim4_eq (b := frp.b) A hfit_b ⟨G - 1, by omega⟩
      dsimp only at hs
      rw [show G - 1 + 1 = G by omega] at hs
      exact hs
    have hpLast_lt : (G - 1) + nibblePref A G < frp.b := by omega
    have hsel_ft := (framedTriple_lookupSelect1 hv hrep hd_lt (k := G - 1) (by omega)).mono
      (Q' := fun res t => res = (G - 1) + nibblePref A G ∧ t = s) le_rfl
      fun _ _ h => ⟨h.2.trans hpLast_sel, h.1⟩
    unfold vbaSubChunkClassGenProg
    dsimp only
    simp only [hdat0, ite_false, hG2, hG_le_b, and_self, ite_true, pure_bind, hmaskD]
    refine Memory.FramedTriple.call_eq hsel_ft (Set.empty_subset _) (c₂ := 0) ?_
    simp only [hpLast_lt, ite_true]
    framed_triple
    set cNew := ((G - 1) + nibblePref A G) / 8 + 1
    have hdel_lt : packDelim4 A < 2 ^ (8 * cNew) :=
      (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hdat_lt : packData4 A < 2 ^ (32 * cNew) :=
      (packData4_lt A).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    refine ⟨rfl, ⟨fun h0 => (by omega : False).elim, fun h0 => (hA_ne h0).elim⟩, fun _ => ?_⟩
    refine ⟨by omega, ?_, by omega, hdel_lt, hdat_lt⟩
    unfold vbaCMax
    omega

/-- Pure correctness corollary of `framedTriple_vbaSubChunkClassGen`. -/
theorem vbaSubChunkClassGenProg_spec {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (hG2 : 2 ≤ G) (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b / 2) :
    let prog := vbaSubChunkClassGenProg ⟨frp, G, packDelim4 A, packData4 A⟩
    let cNew := (Memory.spec 0).clientResult s prog
    (Memory.spec frp.w).ValidHistory s ((Memory.spec frp.w).clientHistory s prog) ∧
      memoryCost prog s ≤ 2 ∧
      (Memory.spec 0).clientState s prog = s ∧
      (cNew = 0 ↔ A = MiniArray.init 0) ∧
      (cNew ≠ 0 →
        1 ≤ cNew ∧ cNew ≤ vbaCMax frp.b ∧
        8 * (cNew - 1) ≤ G + nibblePref A G ∧
        packDelim4 A < 2 ^ (8 * cNew) ∧
        packData4 A < 2 ^ (32 * cNew)) := by
  have hft := framedTriple_vbaSubChunkClassGen hv hrep hG2 A hfit
  have hst := (clientState_width frp.w _ _).symm.trans hft.post.1
  have hres_eq := clientResult_width frp.w
    (vbaSubChunkClassGenProg ⟨frp, G, packDelim4 A, packData4 A⟩) s
  have hpost := hft.post
  rw [hres_eq] at hpost
  exact ⟨hft.validHistory, memoryCost_eq_totalCost frp.w _ s ▸ hft.cost_le, hst,
    hpost.2.1, hpost.2.2⟩

attribute [irreducible] vbaSubChunkClassGenProg

/-! ## Section 2: Shared Bounds and Free-Page Allocators -/

private theorem vbaCMax_of_le {c b : ℕ} (h : c ≤ b / 16 + 1) : c ≤ vbaCMax b := h

private theorem vbaCommit_arith {w b ell c locSc targetLocP newSlot delimNew dataNew : ℕ}
    (hell65 : 65 ≤ ell) (h64e : 64 * ell < b) (h64b : 64 * b < w)
    (hb_pow : b ≤ 2 ^ ell / 64) (hcb : c ≤ b / 16 + 1)
    (hloc : locSc < 2 ^ (6 * ell)) (hlocP : targetLocP < 2 ^ (4 * ell))
    (hns : newSlot < 2 ^ (3 * ell)) :
    40 * c + 6 * ell < 2 ^ ell ∧
      (delimNew &&& (2 ^ (8 * c) - 1)) +
        (((dataNew &&& (2 ^ (32 * c) - 1)) <<< (8 * c)) + (locSc <<< (40 * c))) < 2 ^ w ∧
      c + ((targetLocP <<< ell) + (newSlot <<< (5 * ell))) < 2 ^ w ∧
      2 ^ (8 * c) < 2 ^ w ∧ 2 ^ (32 * c) < 2 ^ w ∧ 2 ^ (40 * c) < 2 ^ w ∧
      40 * c + 6 * ell ≤ w := by
  have hpow : ∀ {k}, 2 + k ≤ w → 4 * 2 ^ k ≤ 2 ^ w := fun hk =>
    (Nat.pow_add 2 2 _).symm.le.trans (Nat.pow_le_pow_right two_pos hk)
  have hsl_w := hpow (by omega : 2 + (40 * c + 6 * ell) ≤ w)
  have h8_w := hpow (by omega : 2 + 8 * ell ≤ w)
  have hdw := Nat.and_two_pow_sub_one_lt delimNew (8 * c)
  have hpw := shiftLeft_lt_two_pow_of_lt (Nat.and_two_pow_sub_one_lt dataNew (32 * c))
    (by omega : 32 * c + 8 * c ≤ 40 * c + 6 * ell)
  have hls := shiftLeft_lt_two_pow_of_lt hloc (by omega : 6 * ell + 40 * c ≤ 40 * c + 6 * ell)
  have hs1 := shiftLeft_lt_two_pow_of_lt hlocP (by omega : 4 * ell + ell ≤ 8 * ell)
  have hs2 := shiftLeft_lt_two_pow_of_lt hns (by omega : 3 * ell + 5 * ell ≤ 8 * ell)
  have h8_sl := Nat.pow_le_pow_right two_pos (by omega : 8 * c ≤ 40 * c + 6 * ell)
  refine ⟨vbaSlabBits_lt_two_pow_ell hell65 hb_pow (vbaCMax_of_le hcb), ?_, ?_,
    by stride_omega, by stride_omega, by stride_omega, by omega⟩ <;> stride_omega

/-- Input record for `vbaAllocGlobalPageGenProg`. -/
structure VBAAllocGlobalInput where
  /-- Word address of the per-instance global free-page list head. -/
  hdrFreeAddr : ℕ
  /-- Base word address of the paged `SlotMeta` region (`base + offMeta`). -/
  metaAddr : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Page bit capacity `vbaPageBits ell`. -/
  sPage : ℕ
  /-- First global page index owned by this instance (`instIdx * maxPages`). -/
  instPageBase : ℕ
  /-- Global page capacity `maxPages` allocated to this instance. -/
  maxPages : ℕ
  /-- Global page pointer width `64 * b`. -/
  ptrBits : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaAllocGlobalWords : VBAAllocGlobalInput where
  hdrFreeAddr : wordWords, metaAddr : wordWords, w : wordWords, sPage : wordWords,
  instPageBase : wordWords, maxPages : wordWords, ptrBits : wordWords

private def VBAAllocGlobalPre (w : ℕ) (d : VBAAllocGlobalInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 2 ≤ w ∧ d.ptrBits ≤ w ∧ Fits w (d.hdrFreeAddr + 1) ∧
    Fits w (d.instPageBase + d.maxPages) ∧
    ∀ g < d.maxPages, Fits w (pageSliceWordOff w d.sPage (d.instPageBase + g) 0) ∧
      d.metaAddr + pageSliceWordOff w d.sPage (d.instPageBase + g) 0 + 1 < s.frontier

/-- Pop or bump-allocate a global `SlotMeta` page offset in `0 .. d.maxPages - 1`. -/
def vbaAllocGlobalPageGenProg (d : VBAAllocGlobalInput) : Memory.Prog ℕ := do
  let globHead ← Memory.read d.hdrFreeAddr
  if globHead = 0 then
    let bumpAddr ← pure (d.hdrFreeAddr + 1)
    let globBump ← Memory.read bumpAddr
    if globBump < d.maxPages then
      let nextBump ← pure (globBump + 1)
      Memory.write bumpAddr nextBump
      pure globBump
    else pure 0
  else
    let newGOff ← pure (globHead - 1)
    if newGOff < d.maxPages ∧ d.ptrBits ≤ d.w ∧ d.ptrBits ≤ d.sPage then
      let gPage ← pure (d.instPageBase + newGOff)
      let z0 ← pure 0
      let nextH ← readPageSliceGenProg ⟨d.metaAddr, d.w, d.sPage, gPage, z0, d.ptrBits⟩
      Memory.write d.hdrFreeAddr nextH
      pure newGOff
    else pure 0

private theorem realizesBounded_vbaAllocGlobalPageGen :
    RealizesBounded .exact vbaAllocGlobalPageGenProg vbaAllocGlobalWords
      (WordEncoding.encode (α := ℕ)) VBAAllocGlobalPre (fun _ _ => 0) := by
  unfold vbaAllocGlobalPageGenProg
  realize [realizesBounded_readPageSliceGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hw2, hpw, hfHdr, hfPg, hfMeta⟩ := h
    subst hEq
    have hfHdr_raw : d.hdrFreeAddr + 1 < 2 ^ d.w := hfHdr
    have hfPg_raw : d.instPageBase + d.maxPages < 2 ^ d.w := hfPg
    try unfold Fits)
  all_goals try omega
  · obtain ⟨hfit, hfr⟩ := hfMeta (s.mem d.hdrFreeAddr - 1) (by omega)
    exact ⟨rfl, hw2, hpw, hfit, hfr⟩

/-- Unfolding equation for `vbaAllocGlobalPageGenProg`. -/
theorem vbaAllocGlobalPageGenProg_eq (d : VBAAllocGlobalInput) :
    vbaAllocGlobalPageGenProg d = (do
      let globHead ← Memory.read d.hdrFreeAddr
      if globHead = 0 then
        let bumpAddr ← pure (d.hdrFreeAddr + 1)
        let globBump ← Memory.read bumpAddr
        if globBump < d.maxPages then
          let nextBump ← pure (globBump + 1)
          Memory.write bumpAddr nextBump
          pure globBump
        else pure 0
      else
        let newGOff ← pure (globHead - 1)
        if newGOff < d.maxPages ∧ d.ptrBits ≤ d.w ∧ d.ptrBits ≤ d.sPage then
          let gPage ← pure (d.instPageBase + newGOff)
          let z0 ← pure 0
          let nextH ← readPageSliceGenProg ⟨d.metaAddr, d.w, d.sPage, gPage, z0, d.ptrBits⟩
          Memory.write d.hdrFreeAddr nextH
          pure newGOff
        else pure 0) := by
  rfl

attribute [irreducible] vbaAllocGlobalPageGenProg

/-- Input record for `vbaAllocLocalPageGenProg`. -/
structure VBAAllocLocalInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of `Aux1` (`offAux + regWords`). -/
  offA1 : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaAllocLocalWords : VBAAllocLocalInput where
  base : wordWords, offA1 : wordWords, ell : wordWords, w : wordWords,
  numCubbies : wordWords, fc : wordWords

private def VBAAllocLocalPre (w : ℕ) (d : VBAAllocLocalInput) (_ : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < w ∧ (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    Fits w (d.base + d.offA1 + packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w)

/-- Pop or bump-allocate a cubby-local page ID `newLocP < vbaPLocal d.ell` for cubby `d.fc`. -/
def vbaAllocLocalPageGenProg (d : VBAAllocLocalInput) : Memory.Prog ℕ := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies then
    let pLocal ← pure (1 <<< (4 * d.ell))
    let mask5 ← pure ((1 <<< (5 * d.ell)) - 1)
    let hdrIdx ← pure (d.fc * (2 * pLocal))
    let hdr ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), hdrIdx)
    let locHead ← pure (hdr &&& mask5)
    let locBump ← pure ((hdr >>> (5 * d.ell)) &&& mask5)
    if locHead = 0 then
      if locBump < pLocal then
        let newHdr ← pure ((locBump + 1) <<< (5 * d.ell))
        writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
        pure locBump
      else pure 0
    else
      let newLocP ← pure (locHead - 1)
      if newLocP < pLocal then
        let metaIdx ← pure (hdrIdx + pLocal + newLocP)
        let metaEntry ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), metaIdx)
        let newHdr ← pure (((metaEntry >>> (4 * d.ell)) &&& mask5) + (locBump <<< (5 * d.ell)))
        writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
        pure newLocP
      else pure 0
  else pure 0

private theorem realizesBounded_vbaAllocLocalPageGen :
    RealizesBounded .exact vbaAllocLocalPageGenProg vbaAllocLocalWords
      (WordEncoding.encode (α := ℕ)) VBAAllocLocalPre (fun _ _ => 0) := by
  unfold vbaAllocLocalPageGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, hcub_lt, hfit⟩ := h
    subst hEq
    simp only [Nat.one_shiftLeft] at *
    obtain ⟨_, _, h5_10, _, h2_10_w, h10_w, _, _, hn1⟩ :=
      vbaLocalPool_bounds hell65 h64e hcub_lt
    unfold vbaPLocal at *
    have ⟨h1_4, h1_5, hw_lt⟩ : 1 ≤ 2 ^ (4 * d.ell) ∧ 1 ≤ 2 ^ (5 * d.ell) ∧ d.w < 2 ^ d.w :=
      ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.lt_two_pow_self⟩
    have h4_5 : 2 ^ (4 * d.ell) < 2 ^ (5 * d.ell) := by stride_omega
    have hfit_raw : d.base + d.offA1 +
        packedWords (d.numCubbies * (2 * 2 ^ (4 * d.ell))) (10 * d.ell) d.w < 2 ^ d.w := hfit
    have h_m4 : ∀ x, (x >>> (4 * d.ell)) &&& (2 ^ (5 * d.ell) - 1) < 2 ^ (5 * d.ell) :=
      fun x => Nat.and_two_pow_sub_one_lt _ _
    try unfold Fits)
  all_goals try omega
  all_goals first
    | (have hfc2 := vbaFc2_lt (pLocal := 2 ^ (4 * d.ell)) (by omega : d.fc < d.numCubbies)
       omega)
    | (refine (shiftLeft_lt_two_pow_of_lt (a := 5 * d.ell) (w := 10 * d.ell) ?_ ?_).trans h10_w
       all_goals omega)
    | exact Nat.lt_of_lt_of_le (Nat.add_lt_add (h_m4 _)
        (shiftLeft_lt_two_pow_of_lt (w := 10 * d.ell)
          (Nat.and_two_pow_sub_one_lt _ (5 * d.ell)) (by omega))) (by omega)
    | (have hfc2 := vbaFc2_lt (pLocal := 2 ^ (4 * d.ell)) (by omega : d.fc < d.numCubbies)
       exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial, by omega, by omega, by omega, hfit⟩)

/-- Unfolding equation for `vbaAllocLocalPageGenProg`. -/
theorem vbaAllocLocalPageGenProg_eq (d : VBAAllocLocalInput) :
    vbaAllocLocalPageGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies then
        let pLocal ← pure (1 <<< (4 * d.ell))
        let mask5 ← pure ((1 <<< (5 * d.ell)) - 1)
        let hdrIdx ← pure (d.fc * (2 * pLocal))
        let hdr ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), hdrIdx)
        let locHead ← pure (hdr &&& mask5)
        let locBump ← pure ((hdr >>> (5 * d.ell)) &&& mask5)
        if locHead = 0 then
          if locBump < pLocal then
            let newHdr ← pure ((locBump + 1) <<< (5 * d.ell))
            writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
            pure locBump
          else pure 0
        else
          let newLocP ← pure (locHead - 1)
          if newLocP < pLocal then
            let metaIdx ← pure (hdrIdx + pLocal + newLocP)
            let metaEntry ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), metaIdx)
            let newHdr ← pure (((metaEntry >>> (4 * d.ell)) &&& mask5) +
              (locBump <<< (5 * d.ell)))
            writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
            pure newLocP
          else pure 0
      else pure 0) := by
  rfl

attribute [irreducible] vbaAllocLocalPageGenProg

/-! ## Section 3: Swap-Compact `Insert` Pipeline -/

/-- Input record for `vbaLinkNewPageGenProg`. -/
structure VBALinkNewPageInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
  /-- Target size class `c`. -/
  c : ℕ
  /-- Active slab count `cnt` prior to linking the new tail page. -/
  cnt : ℕ
  /-- Previous tail local page ID `oldTail`. -/
  oldTail : ℕ
  /-- Newly allocated local page ID `newLocP`. -/
  newLocP : ℕ
  /-- Newly allocated global page offset `newGOff`. -/
  newGOff : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaLinkNewPageWords : VBALinkNewPageInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, w : wordWords, b : wordWords,
  ell : wordWords, numCubbies : wordWords, maxPages : wordWords, fc : wordWords, c : wordWords,
  cnt : wordWords, oldTail : wordWords, newLocP : wordWords, newGOff : wordWords

private def VBALinkNewPagePre (w : ℕ) (d : VBALinkNewPageInput) (_ : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.maxPages + 1 < 2 ^ (64 * d.b) ∧ (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords)

/-- Link newly allocated `(d.newLocP, d.newGOff)` as the new tail page of class `(d.fc, d.c)`. -/
def vbaLinkNewPageGenProg (d : VBALinkNewPageInput) : Memory.Prog Unit := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies then
    let pLocal ← pure (1 <<< (4 * d.ell))
    let p6 ← pure (1 <<< (6 * d.ell))
    if d.c < pLocal ∧ 1 + d.c < pLocal ∧ d.cnt < p6 ∧ d.cnt + 1 < p6 ∧
        d.oldTail < pLocal ∧ d.newLocP < pLocal ∧ d.newGOff < d.maxPages then
      let offA1 ← pure (d.offAux + d.regWords)
      let offA2 ← pure (d.offAux + 2 * d.regWords)
      let ptrBits ← pure (64 * d.b)
      let hdrIdx ← pure (d.fc * (2 * pLocal))
      let metaIdx ← pure (hdrIdx + pLocal + d.newLocP)
      let gIdx ← pure (d.fc * pLocal + d.newLocP)
      let clsIdx ← pure (hdrIdx + (1 + d.c))
      let newCls ← pure ((d.cnt + 1) + (d.newLocP <<< (6 * d.ell)))
      writePackedGenProg ((((d.base, offA1), (e10, d.w)), metaIdx), d.oldTail)
      writePackedGenProg ((((d.base, offA2), (ptrBits, d.w)), gIdx), d.newGOff)
      writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
    else pure ()
  else pure ()

private theorem realizesBounded_vbaLinkNewPageGen :
    RealizesBounded .exact vbaLinkNewPageGenProg vbaLinkNewPageWords
      (WordEncoding.encode (α := Unit)) VBALinkNewPagePre (fun _ _ => 0) := by
  unfold vbaLinkNewPageGenProg
  realize [realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hmP, hcub, hr1, hr2, hfitA⟩ := h
    subst hEq
    simp only [Nat.one_shiftLeft] at *
    obtain ⟨_, _, _, h6_10, h2_10_w, _, h6_w, h2_4_6, hn1⟩ :=
      vbaLocalPool_bounds hell65 (by omega) hcub
    unfold vbaPLocal at hn1
    have ⟨h2pl_w, hm_w, hn2, h6_10_w⟩ :
        2 * 2 ^ (4 * d.ell) < 2 ^ d.w ∧ d.maxPages < 2 ^ d.w ∧
          d.numCubbies * 2 ^ (4 * d.ell) < 2 ^ d.w ∧
          2 ^ (6 * d.ell) + 2 ^ (10 * d.ell) ≤ 2 ^ d.w :=
      ⟨by omega, Nat.lt_of_succ_lt (hmP.trans_le (by stride_omega : 2 ^ (64 * d.b) ≤ 2 ^ d.w)),
        by stride_omega, by omega⟩
    have ⟨h1_4, h1_6, hw_lt⟩ : 1 ≤ 2 ^ (4 * d.ell) ∧ 1 ≤ 2 ^ (6 * d.ell) ∧ d.w < 2 ^ d.w :=
      ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.lt_two_pow_self⟩
    have ⟨hfit_a1, hfit_a2⟩ := And.intro (vbaFit_a1 hr1 hfitA) (vbaFit_a2 hr2 hfitA)
    unfold Fits at hfitA
    unfold Fits)
  all_goals try omega
  all_goals first
    | (have hfc2 := vbaFc2_lt (pLocal := 2 ^ (4 * d.ell)) (by omega : d.fc < d.numCubbies)
       omega)
    | (rw [Nat.mul_comm d.fc]
       exact (Nat.mul_add_lt_mul_of_lt_of_lt
         (by omega : d.fc < d.numCubbies) (by omega : d.newLocP < 2 ^ (4 * d.ell))).trans
         (Nat.mul_comm d.numCubbies _ ▸ hn2))
    | exact (Nat.add_lt_add (by omega : d.cnt + 1 < 2 ^ (6 * d.ell))
        (shiftLeft_lt_two_pow_of_lt (w := 10 * d.ell)
          (by omega : d.newLocP < 2 ^ (4 * d.ell)) (by omega))).trans_le h6_10_w
    | (have hfc2 := vbaFc2_lt (pLocal := 2 ^ (4 * d.ell)) (by omega : d.fc < d.numCubbies)
       exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial,
         by omega, by omega, by omega, hfit_a1⟩)
    | (refine ⟨d.numCubbies * 2 ^ (4 * d.ell), trivial,
         by omega, by omega, ?_, hfit_a2⟩
       rw [Nat.mul_comm d.fc]
       exact Nat.mul_add_lt_mul_of_lt_of_lt
         (by omega : d.fc < d.numCubbies) (by omega : d.newLocP < 2 ^ (4 * d.ell)))

/-- Unfolding equation for `vbaLinkNewPageGenProg`. -/
theorem vbaLinkNewPageGenProg_eq (d : VBALinkNewPageInput) :
    vbaLinkNewPageGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies then
        let pLocal ← pure (1 <<< (4 * d.ell))
        let p6 ← pure (1 <<< (6 * d.ell))
        if d.c < pLocal ∧ 1 + d.c < pLocal ∧ d.cnt < p6 ∧ d.cnt + 1 < p6 ∧
            d.oldTail < pLocal ∧ d.newLocP < pLocal ∧ d.newGOff < d.maxPages then
          let offA1 ← pure (d.offAux + d.regWords)
          let offA2 ← pure (d.offAux + 2 * d.regWords)
          let ptrBits ← pure (64 * d.b)
          let hdrIdx ← pure (d.fc * (2 * pLocal))
          let metaIdx ← pure (hdrIdx + pLocal + d.newLocP)
          let gIdx ← pure (d.fc * pLocal + d.newLocP)
          let clsIdx ← pure (hdrIdx + (1 + d.c))
          let newCls ← pure ((d.cnt + 1) + (d.newLocP <<< (6 * d.ell)))
          writePackedGenProg ((((d.base, offA1), (e10, d.w)), metaIdx), d.oldTail)
          writePackedGenProg ((((d.base, offA2), (ptrBits, d.w)), gIdx), d.newGOff)
          writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaLinkNewPageGenProg

/-- Return bundle `(targetLocP, targetGOff, newSlot)` from `vbaPrepareInsertSlotGenProg`. -/
structure VBAPreparedSlot where
  /-- Target cubby-local page ID. -/
  targetLocP : ℕ
  /-- Target global page offset. -/
  targetGOff : ℕ
  /-- Intra-page slab slot index. -/
  newSlot : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaPreparedSlotWords : VBAPreparedSlot where
  targetLocP : wordWords, targetGOff : wordWords, newSlot : wordWords

private def VBAPrepareInsertPre (w : ℕ) (d : VBACubbyClassInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 3 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧ Fits w (d.base + 32) ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Reserve the next slab slot `(targetLocP, targetGOff, newSlot)` in class `(d.fc, d.c)`,
allocating and linking a new local/global page when `cnt % cap = 0`. -/
def vbaPrepareInsertSlotGenProg (d : VBACubbyClassInput) : Memory.Prog VBAPreparedSlot := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
    let sPage ← pure (1 <<< (3 * d.ell))
    let cap ← pure (sPage / (40 * d.c + 6 * d.ell))
    if 0 < cap then
      let offA1 ← pure (d.offAux + d.regWords)
      let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
      let raw ← readPackedGenProg (((d.base, offA1), (e10, d.w)), clsIdx)
      let cnt ← pure (raw &&& ((1 <<< (6 * d.ell)) - 1))
      let oldTail ← pure ((raw >>> (6 * d.ell)) &&& ((1 <<< (4 * d.ell)) - 1))
      if cnt + 1 < 1 <<< (6 * d.ell) then
        let newSlot ← pure (cnt % cap)
        if newSlot ≠ 0 then
          let newCls ← pure ((cnt + 1) + (oldTail <<< (6 * d.ell)))
          writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
          let offA2 ← pure (d.offAux + 2 * d.regWords)
          let ptrBits ← pure (64 * d.b)
          let gIdx ← pure (d.fc * (1 <<< (4 * d.ell)) + oldTail)
          let gOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
          pure ⟨oldTail, gOff, newSlot⟩
        else
          let newLocP ← vbaAllocLocalPageGenProg ⟨d.base, offA1, d.ell, d.w, d.numCubbies, d.fc⟩
          let hdrFreeAddr ← pure (d.base + 16 + 2 * d.instIdx)
          let metaAddr ← pure (d.base + d.offMeta)
          let instPageBase ← pure (d.instIdx * d.maxPages)
          let ptrBits ← pure (64 * d.b)
          let newGOff ← vbaAllocGlobalPageGenProg
            ⟨hdrFreeAddr, metaAddr, d.w, sPage, instPageBase, d.maxPages, ptrBits⟩
          vbaLinkNewPageGenProg
            ⟨d.base, d.offAux, d.regWords, d.w, d.b, d.ell, d.numCubbies, d.maxPages,
              d.fc, d.c, cnt, oldTail, newLocP, newGOff⟩
          pure ⟨newLocP, newGOff, 0⟩
      else pure ⟨0, 0, 0⟩
    else pure ⟨0, 0, 0⟩
  else pure ⟨0, 0, 0⟩

private theorem realizesBounded_vbaPrepareInsertSlotGen :
    RealizesBounded .exact vbaPrepareInsertSlotGenProg vbaCubbyClassWords
      vbaPreparedSlotWords VBAPrepareInsertPre (fun _ _ => 0) := by
  unfold vbaPrepareInsertSlotGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_writePackedGen,
    realizesBounded_vbaAllocLocalPageGen, realizesBounded_vbaAllocGlobalPageGen,
    realizesBounded_vbaLinkNewPageGen]
  all_goals (
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32,
      hr1, hr2, hfitA, hfrM⟩ := h
    subst hEq
    have hfitM := hmem.frontier_fits.of_le hfrM
    clear hmem hwords
    obtain ⟨hw2, hpg_w, h2pl_w, h6_w, h6_10, hm_lt, hn1, hn2, h2_10_w⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    simp only [Nat.one_shiftLeft] at *
    have ⟨h1_3, h1_4, h1_6, hw_lt, hf32_lt⟩ :
        1 ≤ 2 ^ (3 * d.ell) ∧ 1 ≤ 2 ^ (4 * d.ell) ∧ 1 ≤ 2 ^ (6 * d.ell) ∧
          d.w < 2 ^ d.w ∧ d.base + 32 < 2 ^ d.w :=
      ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.lt_two_pow_self, hf32⟩
    have hmeta_lt : d.base + d.offMeta < 2 ^ d.w :=
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2)).trans_lt hfitM
    have hinst_lt :=
      ((Nat.le_add_right _ _).trans_eq (Nat.succ_mul d.instIdx d.maxPages).symm).trans_lt hm_lt
    have ⟨hfit_a1, hfit_a2⟩ := And.intro (vbaFit_a1 hr1 hfitA) (vbaFit_a2 hr2 hfitA)
    unfold vbaPLocal at *
    unfold vbaPageBits at hpg_w
    unfold Fits at hfitA
    try unfold Fits)
  all_goals try omega
  all_goals first
    | exact (Nat.add_lt_add_right (Nat.and_two_pow_sub_one_lt _ _) 1).trans_le (by omega)
    | refine (Nat.add_lt_add (by omega) (shiftLeft_lt_two_pow_of_lt (w := 10 * d.ell)
        (Nat.and_two_pow_sub_one_lt _ _) (by omega))).trans_le (by omega)
    | (rw [Nat.mul_comm d.fc]
       exact (Nat.mul_add_lt_mul_of_lt_of_lt (by omega : d.fc < d.numCubbies)
         (Nat.and_two_pow_sub_one_lt _ _)).trans (Nat.mul_comm d.numCubbies _ ▸ hn2))
    | exact (vbaAux1_cls_idx_lt (c := d.c) hell65 hb_pow (by omega)
        (vbaCMax_of_le (by omega))).trans hn1
    | exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial, by omega, by omega,
        vbaAux1_cls_idx_lt (c := d.c) hell65 hb_pow (by omega) (vbaCMax_of_le (by omega)), hfit_a1⟩
    | (refine ⟨d.numCubbies * 2 ^ (4 * d.ell), trivial, by omega, by omega, ?_, hfit_a2⟩
       rw [Nat.mul_comm d.fc]
       exact Nat.mul_add_lt_mul_of_lt_of_lt
         (by omega : d.fc < d.numCubbies) (Nat.and_two_pow_sub_one_lt _ _))
    | (unfold VBAAllocLocalPre
       dsimp only
       exact ⟨rfl, hell65, by omega, hcub, hfit_a1⟩)
    | exact ⟨rfl, hell65, h64e, h64b, hmP, hcub, hr1, hr2, hfitA⟩
    | (unfold VBAAllocGlobalPre
       dsimp only
       refine ⟨rfl, hw2, h64b.le, by fits, Nat.succ_mul _ _ ▸ hm_lt, fun g hg => ?_⟩
       obtain ⟨_, _, _, hf, hfr⟩ := vbaPageSlicePre_of_fitM hw2 (Nat.zero_le _) hg (Nat.zero_le _)
         hfitM (le_trans hfrM
           (le_trans (Memory.frontier_le_clientState _ _) (Memory.frontier_le_clientState _ _)))
       exact ⟨hf, hfr⟩)

/-- Unfolding equation for `vbaPrepareInsertSlotGenProg`. -/
theorem vbaPrepareInsertSlotGenProg_eq (d : VBACubbyClassInput) :
    vbaPrepareInsertSlotGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * d.ell))
        let cap ← pure (sPage / (40 * d.c + 6 * d.ell))
        if 0 < cap then
          let offA1 ← pure (d.offAux + d.regWords)
          let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
          let raw ← readPackedGenProg (((d.base, offA1), (e10, d.w)), clsIdx)
          let cnt ← pure (raw &&& ((1 <<< (6 * d.ell)) - 1))
          let oldTail ← pure ((raw >>> (6 * d.ell)) &&& ((1 <<< (4 * d.ell)) - 1))
          if cnt + 1 < 1 <<< (6 * d.ell) then
            let newSlot ← pure (cnt % cap)
            if newSlot ≠ 0 then
              let newCls ← pure ((cnt + 1) + (oldTail <<< (6 * d.ell)))
              writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
              let offA2 ← pure (d.offAux + 2 * d.regWords)
              let ptrBits ← pure (64 * d.b)
              let gIdx ← pure (d.fc * (1 <<< (4 * d.ell)) + oldTail)
              let gOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
              pure ⟨oldTail, gOff, newSlot⟩
            else
              let newLocP ← vbaAllocLocalPageGenProg ⟨d.base, offA1, d.ell, d.w, d.numCubbies, d.fc⟩
              let hdrFreeAddr ← pure (d.base + 16 + 2 * d.instIdx)
              let metaAddr ← pure (d.base + d.offMeta)
              let instPageBase ← pure (d.instIdx * d.maxPages)
              let ptrBits ← pure (64 * d.b)
              let newGOff ← vbaAllocGlobalPageGenProg
                ⟨hdrFreeAddr, metaAddr, d.w, sPage, instPageBase, d.maxPages, ptrBits⟩
              vbaLinkNewPageGenProg
                ⟨d.base, d.offAux, d.regWords, d.w, d.b, d.ell, d.numCubbies, d.maxPages,
                  d.fc, d.c, cnt, oldTail, newLocP, newGOff⟩
              pure ⟨newLocP, newGOff, 0⟩
          else pure ⟨0, 0, 0⟩
        else pure ⟨0, 0, 0⟩
      else pure ⟨0, 0, 0⟩) := by
  rfl

attribute [irreducible] vbaPrepareInsertSlotGenProg

/-- Input record for `vbaCommitSlabGenProg`. -/
structure VBACommitInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Absolute base address `base + offMeta` of the `SlotMeta` page pool. -/
  metaAddr : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Global page base `instIdx * maxPages`. -/
  instPageBase : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Global sub-chunk index `sc`. -/
  sc : ℕ
  /-- Cubby-local sub-chunk index `sc % scPerC`. -/
  locSc : ℕ
  /-- Target size class `c ≥ 1`. -/
  c : ℕ
  /-- Intra-page slab index `newSlot`. -/
  newSlot : ℕ
  /-- Packed unary delimiter bits. -/
  delimNew : ℕ
  /-- Packed nibble data bits. -/
  dataNew : ℕ
  /-- Target cubby-local page ID `targetLocP`. -/
  targetLocP : ℕ
  /-- Target global page offset `targetGOff`. -/
  targetGOff : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaCommitWords : VBACommitInput where
  base : wordWords, offAux : wordWords, metaAddr : wordWords, w : wordWords, b : wordWords,
  ell : wordWords, instPageBase : wordWords, maxPages : wordWords, sc : wordWords,
  locSc : wordWords, c : wordWords, newSlot : wordWords, delimNew : wordWords,
  dataNew : wordWords, targetLocP : wordWords, targetGOff : wordWords

private def VBACommitPre (w : ℕ) (d : VBACommitInput) (s : Memory.State) : Prop :=
  ∃ N, d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.sc < N ∧
    Fits w (d.base + d.offAux + packedWords N (8 * d.ell) w) ∧
    Fits w (d.instPageBase + d.maxPages) ∧
    ∀ g < d.maxPages, ∀ bOff ≤ vbaPageBits d.ell,
      Fits w (pageSliceWordOff w (vbaPageBits d.ell) (d.instPageBase + g) bOff) ∧
      d.metaAddr + pageSliceWordOff w (vbaPageBits d.ell) (d.instPageBase + g) bOff + 1 < s.frontier

/-- Write the packed `(d.delimNew, d.dataNew, d.locSc)` slab and update the sub-chunk directory
header at `d.sc`. -/
def vbaCommitSlabGenProg (d : VBACommitInput) : Memory.Prog Unit := do
  let e8 ← pure (8 * d.ell)
  if e8 < d.w ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
    let sPage ← pure (1 <<< (3 * d.ell))
    if d.locSc < 1 <<< (6 * d.ell) ∧ d.targetLocP < 1 <<< (4 * d.ell) ∧
        d.targetGOff < d.maxPages ∧ d.newSlot < sPage then
      let slabW ← pure (40 * d.c + 6 * d.ell)
      let bitOff ← pure (d.newSlot * slabW)
      if bitOff + slabW ≤ sPage then
        let newSlab ← pure
          ((d.delimNew &&& ((1 <<< (8 * d.c)) - 1)) +
            (((d.dataNew &&& ((1 <<< (32 * d.c)) - 1)) <<< (8 * d.c)) +
              (d.locSc <<< (40 * d.c))))
        let gPage ← pure (d.instPageBase + d.targetGOff)
        writePageSliceGenProg (⟨d.metaAddr, d.w, sPage, gPage, bitOff, slabW⟩, newSlab)
        let newHdr ← pure (d.c + ((d.targetLocP <<< d.ell) + (d.newSlot <<< (5 * d.ell))))
        writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), d.sc), newHdr)
      else pure ()
    else pure ()
  else pure ()

private theorem realizesBounded_vbaCommitSlabGen :
    RealizesBounded .exact vbaCommitSlabGenProg vbaCommitWords
      (WordEncoding.encode (α := Unit)) VBACommitPre (fun _ _ => 0) := by
  unfold vbaCommitSlabGenProg
  realize [realizesBounded_writePageSliceGen, realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨N, hEq, hell65, h64e, h64b, hb_pow, hsc_N, hfit0, hfitPg, hfitM⟩ := h
    subst hEq
    simp only [Nat.one_shiftLeft] at *
    have ⟨h1_3, h1_4, h1_6, h1_8c, h1_32c, hw_lt, hpg_w, h4_w, h6ell_w⟩ :
        1 ≤ 2 ^ (3 * d.ell) ∧ 1 ≤ 2 ^ (4 * d.ell) ∧ 1 ≤ 2 ^ (6 * d.ell) ∧
          1 ≤ 2 ^ (8 * d.c) ∧ 1 ≤ 2 ^ (32 * d.c) ∧ d.w < 2 ^ d.w ∧
          2 ^ (3 * d.ell) < 2 ^ d.w ∧ 2 ^ (4 * d.ell) < 2 ^ d.w ∧
          2 ^ (6 * d.ell) < 2 ^ d.w := by
      refine ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow,
        Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.lt_two_pow_self, ?_, ?_, ?_⟩ <;> stride_omega
    have hfitPg_raw : d.instPageBase + d.maxPages < 2 ^ d.w := hfitPg
    try unfold Fits)
  all_goals try omega
  all_goals try exact ⟨N, trivial, by omega, by omega, hsc_N, hfit0⟩
  all_goals
    have hcb := vbaCommit_arith hell65 h64e h64b hb_pow (c := d.c) (locSc := d.locSc)
      (targetLocP := d.targetLocP) (newSlot := d.newSlot) (delimNew := d.delimNew)
      (dataNew := d.dataNew) (by omega) (by omega) (by omega) (by omega)
    first
      | omega
      | (have hmul := vbaSlotInP_mul_le hell65 hb_pow h6ell_w (c := d.c) (slotInP := d.newSlot)
           (vbaCMax_of_le (by omega))
           (show d.newSlot < vbaPageBits d.ell from (by omega : d.newSlot < 2 ^ (3 * d.ell)))
         omega)
      | (unfold PageSlicePre
         dsimp only
         unfold vbaPageBits at hfitM
         have hle : d.newSlot * (40 * d.c + 6 * d.ell) ≤ 2 ^ (3 * d.ell) :=
           (Nat.le_add_right _ _).trans (Nat.le_of_not_lt hc)
         obtain ⟨hf, hfr⟩ := hfitM d.targetGOff (by omega) _ hle
         exact ⟨rfl, by omega, by omega, hf, hfr⟩)

/-- Unfolding equation for `vbaCommitSlabGenProg`. -/
theorem vbaCommitSlabGenProg_eq (d : VBACommitInput) :
    vbaCommitSlabGenProg d = (do
      let e8 ← pure (8 * d.ell)
      if e8 < d.w ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * d.ell))
        if d.locSc < 1 <<< (6 * d.ell) ∧ d.targetLocP < 1 <<< (4 * d.ell) ∧
            d.targetGOff < d.maxPages ∧ d.newSlot < sPage then
          let slabW ← pure (40 * d.c + 6 * d.ell)
          let bitOff ← pure (d.newSlot * slabW)
          if bitOff + slabW ≤ sPage then
            let newSlab ← pure
              ((d.delimNew &&& ((1 <<< (8 * d.c)) - 1)) +
                (((d.dataNew &&& ((1 <<< (32 * d.c)) - 1)) <<< (8 * d.c)) +
                  (d.locSc <<< (40 * d.c))))
            let gPage ← pure (d.instPageBase + d.targetGOff)
            writePageSliceGenProg (⟨d.metaAddr, d.w, sPage, gPage, bitOff, slabW⟩, newSlab)
            let newHdr ← pure (d.c + ((d.targetLocP <<< d.ell) + (d.newSlot <<< (5 * d.ell))))
            writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), d.sc), newHdr)
          else pure ()
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaCommitSlabGenProg

/-- Input record for `vbaInsertCoreGenProg`. -/
structure VBAInsertInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `VarBitArray` auxiliary directory regions. -/
  offAux : ℕ
  /-- Words per auxiliary region. -/
  regWords : ℕ
  /-- Word offset of the global `SlotMeta` page pool. -/
  offMeta : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Four-Russians parameter `b`. -/
  b : ℕ
  /-- Sub-chunk entry count `G`. -/
  G : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- `VarBitArray` instance index (`< 3`). -/
  instIdx : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Global sub-chunk index `sc`. -/
  sc : ℕ
  /-- New target size class `cNew` (`0` if all-zero sub-chunk). -/
  cNew : ℕ
  /-- Packed unary delimiter bits. -/
  delimNew : ℕ
  /-- Packed nibble data bits. -/
  dataNew : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaInsertWords : VBAInsertInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, G : wordWords, ell : wordWords, numCubbies : wordWords,
  instIdx : wordWords, maxPages : wordWords, sc : wordWords, cNew : wordWords,
  delimNew : wordWords, dataNew : wordWords

private def VBAInsertPre (w : ℕ) (d : VBAInsertInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 3 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧ Fits w (d.base + 32) ∧
    packedWords (d.numCubbies * (2 ^ (6 * d.ell) / d.G)) (8 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Insert sub-chunk `d.sc` with `(d.delimNew, d.dataNew)` into target size class `d.cNew`. -/
def vbaInsertCoreGenProg (d : VBAInsertInput) : Memory.Prog Unit := do
  if d.cNew = 0 then
    pure ()
  else
    let e6 ← pure (6 * d.ell)
    if d.cNew ≤ d.b / 16 + 1 ∧ e6 < d.w ∧ 0 < d.G then
      let scPerC ← pure ((1 <<< e6) / d.G)
      if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
        let fc ← pure (d.sc / scPerC)
        let locSc ← pure (d.sc % scPerC)
        let prep ← vbaPrepareInsertSlotGenProg
          ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
            d.numCubbies, d.instIdx, d.maxPages, fc, d.cNew⟩
        let metaAddr ← pure (d.base + d.offMeta)
        let instPageBase ← pure (d.instIdx * d.maxPages)
        vbaCommitSlabGenProg
          ⟨d.base, d.offAux, metaAddr, d.w, d.b, d.ell,
            instPageBase, d.maxPages, d.sc, locSc, d.cNew, prep.newSlot,
            d.delimNew, d.dataNew, prep.targetLocP, prep.targetGOff⟩
      else pure ()
    else pure ()

private theorem realizesBounded_vbaInsertCoreGen :
    RealizesBounded .exact vbaInsertCoreGenProg vbaInsertWords (WordEncoding.encode (α := Unit))
      VBAInsertPre (fun _ _ => 0) := by
  unfold vbaInsertCoreGenProg
  realize [realizesBounded_vbaPrepareInsertSlotGen, realizesBounded_vbaCommitSlabGen]
  all_goals (
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32,
      hr0, hr1, hr2, hfitA, hfrM⟩ := h
    subst hEq
    have hfitM := hmem.frontier_fits.of_le hfrM
    clear hmem hwords
    have hm_lt := vbaInstMaxPages_lt_two_pow_w (by omega) hell65 hb_pow hiI hmP hfitM
    have h6ell_w : 2 ^ (6 * d.ell) < 2 ^ d.w := by stride_omega
    try simp only [Nat.one_shiftLeft] at *
    have hnSc := vbaNumSc_lt_two_pow_w (G := d.G) hcub
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hmeta_lt : d.base + d.offMeta < 2 ^ d.w :=
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2)).trans_lt hfitM
    have hfit_a0 : Fits d.w (d.base + d.offAux +
        packedWords (d.numCubbies * (2 ^ (6 * d.ell) / d.G)) (8 * d.ell) d.w) := by fits
    have hinst_lt : d.instIdx * d.maxPages < 2 ^ d.w := by
      rw [Nat.succ_mul] at hm_lt
      omega
    try unfold Fits)
  all_goals try omega
  all_goals first
    | exact ⟨rfl, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32, hr1, hr2, hfitA, hfrM⟩
    | (unfold VBACommitPre
       dsimp only
       refine ⟨d.numCubbies * (2 ^ (6 * d.ell) / d.G), rfl, hell65, h64e, h64b, hb_pow,
         by omega, hfit_a0, Nat.succ_mul _ _ ▸ hm_lt, fun g hg bOff hbOff => ?_⟩
       obtain ⟨_, _, _, hf, hfr⟩ := vbaPageSlicePre_of_fitM (by omega) (Nat.zero_le _) hg hbOff
         hfitM (le_trans hfrM (Memory.frontier_le_clientState _ _))
       exact ⟨hf, hfr⟩)

/-- Unfolding equation for `vbaInsertCoreGenProg`. -/
theorem vbaInsertCoreGenProg_eq (d : VBAInsertInput) :
    vbaInsertCoreGenProg d = (do
      if d.cNew = 0 then
        pure ()
      else
        let e6 ← pure (6 * d.ell)
        if d.cNew ≤ d.b / 16 + 1 ∧ e6 < d.w ∧ 0 < d.G then
          let scPerC ← pure ((1 <<< e6) / d.G)
          if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
            let fc ← pure (d.sc / scPerC)
            let locSc ← pure (d.sc % scPerC)
            let prep ← vbaPrepareInsertSlotGenProg
              ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
                d.numCubbies, d.instIdx, d.maxPages, fc, d.cNew⟩
            let metaAddr ← pure (d.base + d.offMeta)
            let instPageBase ← pure (d.instIdx * d.maxPages)
            vbaCommitSlabGenProg
              ⟨d.base, d.offAux, metaAddr, d.w, d.b, d.ell,
                instPageBase, d.maxPages, d.sc, locSc, d.cNew, prep.newSlot,
                d.delimNew, d.dataNew, prep.targetLocP, prep.targetGOff⟩
          else pure ()
        else pure ()) := by
  rfl

attribute [irreducible] vbaInsertCoreGenProg

/-! ## Section 4: Top-Level `vbaWriteGenProg` -/

/-- Input record for `vbaWriteGenProg`. -/
structure VBAWriteInput where
  /-- Dynamic `VarBitArray` parameter bundle. -/
  vp : VBAParams
  /-- Global logical entry index `idx < vbaNumSc vp * vp.G`. -/
  idx : ℕ
  /-- New entry value to store at `idx`. -/
  newVal : ℕ
deriving Repr, DecidableEq

/-- Explicit `18`-word register encoding of `VBAWriteInput`. -/
word_enc_structure vbaWriteWords : VBAWriteInput where
  vp : vbaParamsWords, idx : wordWords, newVal : wordWords

/-- Frontier-bounded safety domain for `vbaWriteGenProg`. -/
@[expose] def VBAWritePre (w : ℕ) (d : VBAWriteInput) (s : Memory.State) : Prop :=
  VBAPre w d.vp s ∧ d.vp.frp.base + 32 ≤ s.frontier

/-- Swap-compacted Word-RAM dynamic `VarBitArray` write subroutine updating entry `d.idx` of
`d.vp` to `d.newVal` via sub-chunk splicing, size-class removal, and size-class insertion. -/
def vbaWriteGenProg (d : VBAWriteInput) : Memory.Prog Unit := do
  let vp := d.vp
  if 0 < vp.G then
    let sc ← pure (d.idx / vp.G)
    let inSc ← pure (d.idx % vp.G)
    let words ← vbaReadSubChunkWordsGenProg (vp, sc)
    let (delimOld, dataOld) := words
    let wordsNew ← spliceSubChunkGenProg ⟨⟨vp.frp, delimOld, dataOld, inSc⟩, d.newVal⟩
    let (delimNew, dataNew) := wordsNew
    let cNew ← vbaSubChunkClassGenProg ⟨vp.frp, vp.G, delimNew, dataNew⟩
    vbaRemoveCoreGenProg
      ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
        vp.numCubbies, vp.instIdx, vp.maxPages, sc⟩
    vbaInsertCoreGenProg
      ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
        vp.numCubbies, vp.instIdx, vp.maxPages, sc, cNew, delimNew, dataNew⟩
  else pure ()

/-- Uniform width-free `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`vbaWriteGenProg`. -/
theorem realizesBounded_vbaWriteGen :
    RealizesBounded .exact vbaWriteGenProg vbaWriteWords (WordEncoding.encode (α := Unit))
      VBAWritePre (fun _ _ => 0) := by
  unfold vbaWriteGenProg
  realize [realizesBounded_vbaReadSubChunkWordsGen, realizesBounded_spliceSubChunkGen,
    realizesBounded_vbaSubChunkClassGen, realizesBounded_vbaRemoveCoreGen,
    realizesBounded_vbaInsertCoreGen]
  all_goals (
    have hidx_w : Fits w d.idx := hwords 16
    obtain ⟨hpre, hfr32⟩ := h
    obtain ⟨henv, hv, hfrA, hfrM⟩ := hpre
    have hEq := henv.w_eq
    have hg2 := henv.G_ge
    subst hEq
    have hf32 := hmem.frontier_fits.of_le hfr32
    clear hmem hwords
    try unfold Fits at hidx_w ⊢)
  all_goals first
    | omega
    | exact ⟨henv, hv, hfrA, hfrM⟩
    | exact hv.mono (Memory.frontier_le_clientState _ _)
    | exact (hv.mono (Memory.frontier_le_clientState _ _)).mono
        (Memory.frontier_le_clientState _ _)
    | refine ⟨rfl, henv.ell_ge, henv.ell_mul_lt_b, henv.ptrBits_lt_w, henv.b_le_pow_div,
        henv.instIdx_lt, henv.maxPages_succ_lt, henv.cubby_mul_lt_w, hf32,
        henv.dir_le_reg, henv.aux1_le_reg, henv.pgoff_le_reg, henv.fits_aux, henv.fits_meta,
        ?_, ?_, ?_⟩
    | refine ⟨rfl, henv.ell_ge, henv.ell_mul_lt_b, henv.ptrBits_lt_w, henv.b_le_pow_div,
        henv.instIdx_lt, henv.maxPages_succ_lt, henv.cubby_mul_lt_w, hf32,
        henv.dir_le_reg, henv.aux1_le_reg, henv.pgoff_le_reg, henv.fits_aux,
        ?_⟩
  all_goals
    iterate 4
      try refine le_trans ?_ (Memory.frontier_le_clientState _ _)
    first | exact hfr32 | exact hfrA | exact hfrM

/-- Unfolding equation for `vbaWriteGenProg`. -/
theorem vbaWriteGenProg_eq (d : VBAWriteInput) :
    vbaWriteGenProg d = (do
      let vp := d.vp
      if 0 < vp.G then
        let sc ← pure (d.idx / vp.G)
        let inSc ← pure (d.idx % vp.G)
        let words ← vbaReadSubChunkWordsGenProg (vp, sc)
        let (delimOld, dataOld) := words
        let wordsNew ← spliceSubChunkGenProg ⟨⟨vp.frp, delimOld, dataOld, inSc⟩, d.newVal⟩
        let (delimNew, dataNew) := wordsNew
        let cNew ← vbaSubChunkClassGenProg ⟨vp.frp, vp.G, delimNew, dataNew⟩
        vbaRemoveCoreGenProg
          ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
            vp.numCubbies, vp.instIdx, vp.maxPages, sc⟩
        vbaInsertCoreGenProg
          ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G, vp.ell,
            vp.numCubbies, vp.instIdx, vp.maxPages, sc, cNew, delimNew, dataNew⟩
      else pure ()) := by
  rfl

attribute [irreducible] vbaWriteGenProg

/-! ## Section 5: Non-Vacuous Concrete Witness -/

private example : ∃ (d : VBAWriteInput) (s : Memory.State),
    VBAWritePre 266369 d s ∧ Memory.WellFormed 266369 s ∧
    RealizesBounded .exact vbaWriteGenProg vbaWriteWords (WordEncoding.encode (α := Unit))
      VBAWritePre (fun _ _ => 0) := by
  obtain ⟨vp, s, hpre, hwf, h32_aux, _, _, _⟩ := VBAPre.exists_witness
  have hfr32 : vp.frp.base + 32 ≤ s.frontier := by
    have hfrA := hpre.2.2.1
    omega
  exact ⟨⟨vp, 0, 0⟩, s, ⟨hpre, hfr32⟩, hwf, realizesBounded_vbaWriteGen⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
