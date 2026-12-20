/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRead
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Swap-Compacted Dynamic `VarBitArray` Removal and Page-Pool Subroutines

Implements the Word-RAM global/local free-page pool leaf recycling routines
(`vbaFreeGlobalPageGenProg`, `vbaRecycleTailLocalGenProg`) and the full swap-compacted entry
removal pipeline (`vbaReadTailInfoGenProg`, `vbaSwapAndClearScGenProg`,
`vbaFinishRemoveClassGenProg`, `vbaRemoveCoreGenProg`) with `*_eq` unfolding equations and a
frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) compilation certificate for
`vbaRemoveCoreGenProg`.

This module supplies program definitions, unfolding equations, and `RealizesBounded` compilation
certificates only; `ValidHistory`, `Memory.FramedTriple`, `VarBitArrayRep` preservation, and
constant `memoryCost` bounds for `vbaRemoveCoreGenProg` and its five stage subroutines remain
tracked under `#5186`.

## Main definitions

* `VBAFreeGlobalInput`, `vbaFreeGlobalPageGenProg`, `vbaFreeGlobalPageGenProg_eq`,
  `VBARecycleTailInput`, `vbaRecycleTailLocalGenProg`, `vbaRecycleTailLocalGenProg_eq`: global
  and per-cubby local free-page recycling leaves.
* `VBACubbyClassInput`, `vbaCubbyClassWords`, `vbaReadTailInfoGenProg`,
  `vbaReadTailInfoGenProg_eq`, `VBASwapClearInput`, `vbaSwapAndClearScGenProg`,
  `vbaSwapAndClearScGenProg_eq`, `VBAFinishRemoveInput`, `vbaFinishRemoveClassGenProg`,
  `vbaFinishRemoveClassGenProg_eq`: modular swap-compact removal building blocks.
* `VBARemoveInput`, `vbaRemoveWords`, `VBARemovePre`, `vbaRemoveCoreGenProg`,
  `vbaRemoveCoreGenProg_eq`: top-level sub-chunk removal subroutine.

## Main results

* `realizesBounded_vbaRemoveCoreGen`: uniform width-free `RealizesBounded .exact` compilation
  certificate for `vbaRemoveCoreGenProg`.

## Implementation notes

* `vbaFreeGlobalPageGenProg` writes raw bit-`0` links of `vbaPageBits ell`-bit `SlotMeta` pages
  via `BitPackedArray.writePageSliceGenProg`, and `vbaRecycleTailLocalGenProg` packs `prevLoc`
  (`4 * ell` bits) and `nextFreeLoc` (`5 * ell` bits) inside `10 * ell`-bit `Aux1` words, so
  neither maps directly onto `IntrusiveDListPool` or `PagedSlabPool`.
* Shared pool and fit arithmetic helpers (`vbaLocalPool_bounds`, `vbaPool_bounds`,
  `vbaPageSlicePre_of_fitM`, `vbaFit_a1`, `vbaFit_a2`, `vbaFc2_lt`) are exposed for reuse in
  sibling `KickTree` insertion proofs.
* An inline checked `private example` unpacks `VBAPre.exists_witness` at `w = 266369` to
  inhabit `VBARemovePre` and `Memory.WellFormed` alongside `realizesBounded_vbaRemoveCoreGen`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Shared Parameter Bounds -/

/-- Arithmetic and capacity bounds derived from `65 ≤ ell`, `64 * ell < w`, and
`(numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w` for per-cubby local page-pool indexing. -/
theorem vbaLocalPool_bounds {w ell numCubbies : ℕ}
    (hell65 : 65 ≤ ell) (h64e : 64 * ell < w)
    (hcub : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w) :
    10 * ell < w ∧ 2 ^ (4 * ell) < 2 ^ (10 * ell) ∧ 2 ^ (5 * ell) < 2 ^ (10 * ell) ∧
      2 ^ (6 * ell) ≤ 2 ^ (10 * ell) ∧ 2 * 2 ^ (10 * ell) ≤ 2 ^ w ∧
      2 ^ (10 * ell) < 2 ^ w ∧ 2 ^ (6 * ell) < 2 ^ w ∧ 2 * 2 ^ (4 * ell) ≤ 2 ^ (6 * ell) ∧
      numCubbies * (2 * vbaPLocal ell) < 2 ^ w := by
  have h2_4_6 : 2 * 2 ^ (4 * ell) ≤ 2 ^ (6 * ell) := by stride_omega
  have hn1 : numCubbies * (2 * vbaPLocal ell) < 2 ^ w := by
    unfold vbaPLocal
    exact ((Nat.mul_le_mul_left numCubbies h2_4_6).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ numCubbies))).trans_lt hcub
  refine ⟨by omega, by stride_omega, by stride_omega, by stride_omega,
    by stride_omega, by stride_omega, by stride_omega, h2_4_6, hn1⟩

/-- Combined Word-RAM pool capacity, page-size, and `(instIdx + 1) * maxPages` bounds for
global/local `VarBitArray` page-pool operations. -/
theorem vbaPool_bounds {w b ell numCubbies instIdx maxPages base offMeta : ℕ}
    (hell65 : 65 ≤ ell) (h64e : 64 * ell < b) (h64b : 64 * b < w)
    (hb_pow : b ≤ 2 ^ ell / 64) (hiI : instIdx < 3) (hmP : maxPages + 1 < 2 ^ (64 * b))
    (hcub : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w)
    (hfM : Fits w (base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2)) :
    2 ≤ w ∧ vbaPageBits ell < 2 ^ w ∧ 2 * vbaPLocal ell < 2 ^ w ∧
      2 ^ (6 * ell) < 2 ^ w ∧ 2 ^ (6 * ell) ≤ 2 ^ (10 * ell) ∧
      (instIdx + 1) * maxPages < 2 ^ w ∧ numCubbies * (2 * vbaPLocal ell) < 2 ^ w ∧
      numCubbies * vbaPLocal ell < 2 ^ w ∧ 2 * 2 ^ (10 * ell) ≤ 2 ^ w := by
  obtain ⟨_, _, _, h6_10, h2_10, _, h6ell, h2_4_6, hn1⟩ :=
    vbaLocalPool_bounds hell65 (by omega) hcub
  have hpg : vbaPageBits ell < 2 ^ w := by
    unfold vbaPageBits
    stride_omega
  have h2pl : 2 * vbaPLocal ell < 2 ^ w := by
    unfold vbaPLocal
    omega
  have hm_lt := vbaInstMaxPages_lt_two_pow_w (by omega) hell65 hb_pow hiI hmP hfM
  have hn2 : numCubbies * vbaPLocal ell < 2 ^ w := by
    unfold vbaPLocal at hn1 ⊢
    stride_omega
  exact ⟨by omega, hpg, h2pl, h6ell, h6_10, hm_lt, hn1, hn2, h2_10⟩

/-- Derive `PageSlicePre` for page `(instIdx, g)` and bit offset `bOff` from the global
`SlotMeta` fit and frontier bounds. -/
theorem vbaPageSlicePre_of_fitM {w base offMeta instIdx maxPages ell g bOff slabW : ℕ}
    {s : Memory.State} (hw2 : 2 ≤ w) (hslab : slabW ≤ w) (hg : g < maxPages)
    (hbOff : bOff ≤ vbaPageBits ell)
    (hfitM : Fits w (base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2))
    (hfrM : base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2 ≤
      s.frontier) :
    PageSlicePre w
      ⟨base + offMeta, w, vbaPageBits ell, instIdx * maxPages + g, bOff, slabW⟩ s := by
  have hdiv := pageSliceWordOff_page_le (by omega : 0 < w) (instIdx := instIdx) hg hbOff
  refine ⟨rfl, hw2, hslab, ?_, ?_⟩
  · fits
  · dsimp only
    omega

private theorem memFrontier_le_step {s : Memory.State} {α : Type} {p : Memory.Prog α}
    {n : ℕ} (h : n ≤ s.frontier) : n ≤ ((Memory.spec 0).clientState s p).frontier :=
  h.trans (Memory.frontier_le_clientState (w := 0) s p)

private theorem memFrontier_lt_step {s : Memory.State} {α : Type} {p : Memory.Prog α}
    {n : ℕ} (h : n < s.frontier) : n < ((Memory.spec 0).clientState s p).frontier :=
  lt_of_lt_of_le h (Memory.frontier_le_clientState (w := 0) s p)

private theorem vbaFit_a0 {w base offAux regWords numCubbies ell G : ℕ}
    (hr0 : packedWords (numCubbies * (2 ^ (6 * ell) / G)) (8 * ell) w ≤ regWords)
    (hfitA : Fits w (base + offAux + 3 * regWords)) :
    Fits w (base + offAux + packedWords (numCubbies * (2 ^ (6 * ell) / G)) (8 * ell) w) := by
  fits

/-- `Aux1` packed-array fit inherited from `Fits w (base + offAux + 3 * regWords)`. -/
theorem vbaFit_a1 {w base offAux regWords numCubbies ell : ℕ}
    (hr1 : packedWords (numCubbies * (2 * vbaPLocal ell)) (10 * ell) w ≤ regWords)
    (hfitA : Fits w (base + offAux + 3 * regWords)) :
    Fits w (base + (offAux + regWords) +
      packedWords (numCubbies * (2 * 2 ^ (4 * ell))) (10 * ell) w) := by
  unfold vbaPLocal at hr1
  fits

/-- `Aux2` packed-array fit inherited from `Fits w (base + offAux + 3 * regWords)`. -/
theorem vbaFit_a2 {w base offAux regWords numCubbies ell b : ℕ}
    (hr2 : packedWords (numCubbies * vbaPLocal ell) (64 * b) w ≤ regWords)
    (hfitA : Fits w (base + offAux + 3 * regWords)) :
    Fits w (base + (offAux + 2 * regWords) +
      packedWords (numCubbies * 2 ^ (4 * ell)) (64 * b) w) := by
  unfold vbaPLocal at hr2
  fits

/-- Cubby index headroom `fc * (2 * pLocal) + 2 * pLocal ≤ numCubbies * (2 * pLocal)`. -/
theorem vbaFc2_lt {fc numCubbies pLocal : ℕ} (hfc : fc < numCubbies) :
    fc * (2 * pLocal) + 2 * pLocal ≤ numCubbies * (2 * pLocal) := by
  stride_omega

private theorem vbaInstPage_add_lt {instIdx maxPages p w : ℕ}
    (hp : p < maxPages) (hm : (instIdx + 1) * maxPages < 2 ^ w) :
    instIdx * maxPages + p < 2 ^ w := by
  stride_omega

/-! ## Section 2: Global and Per-Cubby Page-Pool Leaf Subroutines -/

/-- Input record for `vbaFreeGlobalPageGenProg`. -/
structure VBAFreeGlobalInput where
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
  /-- Instance-local offset `tailGOff < maxPages` of the global page to free. -/
  tailGOff : ℕ
deriving Repr, DecidableEq

/-- Explicit `8`-word register encoding of `VBAFreeGlobalInput`. -/
private word_enc_structure vbaFreeGlobalWords : VBAFreeGlobalInput where
  hdrFreeAddr : wordWords, metaAddr : wordWords, w : wordWords, sPage : wordWords,
  instPageBase : wordWords, maxPages : wordWords, ptrBits : wordWords, tailGOff : wordWords

private def VBAFreeGlobalPre (w : ℕ) (d : VBAFreeGlobalInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 2 ≤ w ∧ d.ptrBits < w ∧
    Fits w d.hdrFreeAddr ∧ d.hdrFreeAddr < s.frontier ∧ Fits w (d.instPageBase + d.maxPages) ∧
    ∀ g < d.maxPages, Fits w (pageSliceWordOff w d.sPage (d.instPageBase + g) 0) ∧
      d.metaAddr + pageSliceWordOff w d.sPage (d.instPageBase + g) 0 + 1 < s.frontier

/-- Push freed global page offset `d.tailGOff` onto the global `VarBitArray` free list. -/
def vbaFreeGlobalPageGenProg (d : VBAFreeGlobalInput) : Memory.Prog Unit := do
  if d.tailGOff < d.maxPages ∧ d.ptrBits < d.w ∧ d.ptrBits ≤ d.sPage then
    let globHead ← Memory.read d.hdrFreeAddr
    let maskPtr ← pure ((1 <<< d.ptrBits) - 1)
    let headMasked ← pure (globHead &&& maskPtr)
    let gPage ← pure (d.instPageBase + d.tailGOff)
    let z0 ← pure 0
    writePageSliceGenProg (⟨d.metaAddr, d.w, d.sPage, gPage, z0, d.ptrBits⟩, headMasked)
    let nextHead ← pure (d.tailGOff + 1)
    Memory.write d.hdrFreeAddr nextHead
  else pure ()

private theorem realizesBounded_vbaFreeGlobalPageGen :
    RealizesBounded .exact vbaFreeGlobalPageGenProg vbaFreeGlobalWords
      (WordEncoding.encode (α := Unit)) VBAFreeGlobalPre (fun _ _ => 0) := by
  unfold vbaFreeGlobalPageGenProg
  realize [realizesBounded_writePageSliceGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hw2, hpw, hfHdr, hfrHdr, hfPg, hfMeta⟩ := h
    subst hEq
    try simp only [Nat.one_shiftLeft] at *
    have h1_le : 1 ≤ 2 ^ d.ptrBits := Nat.one_le_two_pow
    have hpow : 2 ^ d.ptrBits < 2 ^ d.w := Nat.pow_lt_pow_right Nat.one_lt_two hpw
    have hmask : ∀ x, x &&& (2 ^ d.ptrBits - 1) < 2 ^ d.w := fun x =>
      (Nat.and_two_pow_sub_one_lt x d.ptrBits).trans hpow
    have := hmask (s.mem d.hdrFreeAddr)
    have hfHdr_raw : d.hdrFreeAddr < 2 ^ d.w := hfHdr
    have hfPg_raw : d.instPageBase + d.maxPages < 2 ^ d.w := hfPg
    try unfold Fits)
  all_goals try omega
  · obtain ⟨hfit, hfr⟩ := hfMeta d.tailGOff (by omega)
    exact ⟨rfl, hw2, hpw.le, hfit, hfr⟩

/-- Unfolding equation for `vbaFreeGlobalPageGenProg`. -/
theorem vbaFreeGlobalPageGenProg_eq (d : VBAFreeGlobalInput) :
    vbaFreeGlobalPageGenProg d = (do
      if d.tailGOff < d.maxPages ∧ d.ptrBits < d.w ∧ d.ptrBits ≤ d.sPage then
        let globHead ← Memory.read d.hdrFreeAddr
        let maskPtr ← pure ((1 <<< d.ptrBits) - 1)
        let headMasked ← pure (globHead &&& maskPtr)
        let gPage ← pure (d.instPageBase + d.tailGOff)
        let z0 ← pure 0
        writePageSliceGenProg (⟨d.metaAddr, d.w, d.sPage, gPage, z0, d.ptrBits⟩, headMasked)
        let nextHead ← pure (d.tailGOff + 1)
        Memory.write d.hdrFreeAddr nextHead
      else pure ()) := by
  rfl

attribute [irreducible] vbaFreeGlobalPageGenProg

/-- Input record for `vbaRecycleTailLocalGenProg`. -/
structure VBARecycleTailInput where
  /-- Base word address of the data structure. -/
  base : ℕ
  /-- Word offset of the `Aux1` packed array (`offAux + regWords`). -/
  offA1 : ℕ
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Machine word bit-width `w`. -/
  w : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
  /-- Size class `c`. -/
  c : ℕ
  /-- Decremented active slab count `cnt - 1`. -/
  cntNew : ℕ
  /-- Tail local page ID `tailLoc` to unlink and recycle. -/
  tailLoc : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaRecycleTailWords : VBARecycleTailInput where
  base : wordWords, offA1 : wordWords, ell : wordWords, w : wordWords, numCubbies : wordWords,
  fc : wordWords, c : wordWords, cntNew : wordWords, tailLoc : wordWords

private def VBARecycleTailPre (w : ℕ) (d : VBARecycleTailInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < w ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    Fits w (d.base + d.offA1 +
      packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w) ∧
    d.base + d.offA1 + packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤
      s.frontier

/-- Pop `d.tailLoc` from class `d.c`, push it onto cubby `d.fc`'s local free list, and update
the class count/tail descriptor in `Aux1`. -/
def vbaRecycleTailLocalGenProg (d : VBARecycleTailInput) : Memory.Prog Unit := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies then
    let pLocal ← pure (1 <<< (4 * d.ell))
    if d.c < pLocal ∧ 1 + d.c < pLocal ∧ d.cntNew < 1 <<< (6 * d.ell) ∧
        d.tailLoc < pLocal then
      let mask5 ← pure ((1 <<< (5 * d.ell)) - 1)
      let hdrIdx ← pure (d.fc * (2 * pLocal))
      let clsIdx ← pure (hdrIdx + (1 + d.c))
      let metaIdx ← pure (hdrIdx + pLocal + d.tailLoc)
      let metaEntry ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), metaIdx)
      let hdr ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), hdrIdx)
      let prevLoc ← pure (metaEntry &&& (pLocal - 1))
      let newMeta ← pure (prevLoc + ((hdr &&& mask5) <<< (4 * d.ell)))
      let newHdr ← pure ((d.tailLoc + 1) + (((hdr >>> (5 * d.ell)) &&& mask5) <<< (5 * d.ell)))
      writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), metaIdx), newMeta)
      writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
      if d.cntNew = 0 then
        let z0 ← pure 0
        writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), clsIdx), z0)
      else
        let newCls ← pure (d.cntNew + (prevLoc <<< (6 * d.ell)))
        writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), clsIdx), newCls)
    else pure ()
  else pure ()

private theorem realizesBounded_vbaRecycleTailLocalGen :
    RealizesBounded .exact vbaRecycleTailLocalGenProg vbaRecycleTailWords
      (WordEncoding.encode (α := Unit)) VBARecycleTailPre (fun _ _ => 0) := by
  unfold vbaRecycleTailLocalGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, hcub_lt, hfit, hfr⟩ := h
    subst hEq
    obtain ⟨he10_w, h4_10, h5_10, h6_10, h2_10, h10_w, h6_w, h2_4_6, hn1⟩ :=
      vbaLocalPool_bounds hell65 h64e hcub_lt
    simp only [Nat.one_shiftLeft] at *
    unfold vbaPLocal at *
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_5 : 1 ≤ 2 ^ (5 * d.ell) := Nat.one_le_two_pow
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hfit_raw : d.base + d.offA1 +
        packedWords (d.numCubbies * (2 * 2 ^ (4 * d.ell))) (10 * d.ell) d.w < 2 ^ d.w := hfit
    have h_sh4 : ∀ x, (x &&& (2 ^ (5 * d.ell) - 1)) <<< (4 * d.ell) < 2 ^ (10 * d.ell) :=
      fun x => shiftLeft_lt_two_pow_of_lt (Nat.and_two_pow_sub_one_lt _ _) (by omega)
    have h_sh5 : ∀ x, ((x >>> (5 * d.ell)) &&& (2 ^ (5 * d.ell) - 1)) <<< (5 * d.ell) <
        2 ^ (10 * d.ell) :=
      fun x => shiftLeft_lt_two_pow_of_lt (Nat.and_two_pow_sub_one_lt _ _) (by omega)
    have h_sh6 : ∀ x, (x &&& (2 ^ (4 * d.ell) - 1)) <<< (6 * d.ell) < 2 ^ (10 * d.ell) :=
      fun x => shiftLeft_lt_two_pow_of_lt (Nat.and_two_pow_sub_one_lt _ _) (by omega)
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have h4_10_w : 2 ^ (4 * d.ell) + 2 ^ (10 * d.ell) ≤ 2 ^ d.w := by omega
    have h6_10_w : 2 ^ (6 * d.ell) + 2 ^ (10 * d.ell) ≤ 2 ^ d.w := by omega
    try unfold Fits)
  all_goals try omega
  all_goals first
    | (have hfc2 := vbaFc2_lt (fc := d.fc) (numCubbies := d.numCubbies) (pLocal := 2 ^ (4 * d.ell))
         (by omega)
       omega)
    | (have hfc2 := vbaFc2_lt (fc := d.fc) (numCubbies := d.numCubbies) (pLocal := 2 ^ (4 * d.ell))
         (by omega)
       exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial, by omega, by omega, by omega, hfit⟩)
    | exact Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.and_two_pow_sub_one_lt _ _) (h_sh4 _)) h4_10_w
    | exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt
        (by omega : d.tailLoc + 1 ≤ 2 ^ (4 * d.ell)) (h_sh5 _)) h4_10_w
    | exact Nat.lt_of_lt_of_le (Nat.add_lt_add (by omega : d.cntNew < 2 ^ (6 * d.ell)) (h_sh6 _))
        h6_10_w

/-- Unfolding equation for `vbaRecycleTailLocalGenProg`. -/
theorem vbaRecycleTailLocalGenProg_eq (d : VBARecycleTailInput) :
    vbaRecycleTailLocalGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies then
        let pLocal ← pure (1 <<< (4 * d.ell))
        if d.c < pLocal ∧ 1 + d.c < pLocal ∧ d.cntNew < 1 <<< (6 * d.ell) ∧
            d.tailLoc < pLocal then
          let mask5 ← pure ((1 <<< (5 * d.ell)) - 1)
          let hdrIdx ← pure (d.fc * (2 * pLocal))
          let clsIdx ← pure (hdrIdx + (1 + d.c))
          let metaIdx ← pure (hdrIdx + pLocal + d.tailLoc)
          let metaEntry ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), metaIdx)
          let hdr ← readPackedGenProg (((d.base, d.offA1), (e10, d.w)), hdrIdx)
          let prevLoc ← pure (metaEntry &&& (pLocal - 1))
          let newMeta ← pure (prevLoc + ((hdr &&& mask5) <<< (4 * d.ell)))
          let newHdr ← pure ((d.tailLoc + 1) +
            (((hdr >>> (5 * d.ell)) &&& mask5) <<< (5 * d.ell)))
          writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), metaIdx), newMeta)
          writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), hdrIdx), newHdr)
          if d.cntNew = 0 then
            let z0 ← pure 0
            writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), clsIdx), z0)
          else
            let newCls ← pure (d.cntNew + (prevLoc <<< (6 * d.ell)))
            writePackedGenProg ((((d.base, d.offA1), (e10, d.w)), clsIdx), newCls)
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaRecycleTailLocalGenProg

/-! ## Section 3: Swap-Compact `Remove` Pipeline -/

/-- Shared `12`-word `(cubby, class)` input record for `vbaReadTailInfoGenProg`. -/
structure VBACubbyClassInput where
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
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- `VarBitArray` instance index (`< 3`). -/
  instIdx : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
  /-- Target size class `c`. -/
  c : ℕ
deriving Repr, DecidableEq

/-- Explicit `12`-word left-associated encoding of `VBACubbyClassInput`. -/
word_enc_structure vbaCubbyClassWords : VBACubbyClassInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, ell : wordWords, numCubbies : wordWords,
  instIdx : wordWords, maxPages : wordWords, fc : wordWords, c : wordWords

private def VBACubbyClassPre (w : ℕ) (d : VBACubbyClassInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 3 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Read `((cnt, tailLoc), (tailGOff, tailSlab))` for size class `d.c` in cubby `d.fc`. -/
def vbaReadTailInfoGenProg (d : VBACubbyClassInput) :
    Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
    let sPage ← pure (1 <<< (3 * d.ell))
    let offA1 ← pure (d.offAux + d.regWords)
    let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
    let raw ← readPackedGenProg (((d.base, offA1), (e10, d.w)), clsIdx)
    let cnt ← pure (raw &&& ((1 <<< (6 * d.ell)) - 1))
    let tailLoc ← pure ((raw >>> (6 * d.ell)) &&& ((1 <<< (4 * d.ell)) - 1))
    let slabW ← pure (40 * d.c + 6 * d.ell)
    if 0 < cnt ∧ 0 < sPage / slabW then
      let offA2 ← pure (d.offAux + 2 * d.regWords)
      let ptrBits ← pure (64 * d.b)
      let gIdx ← pure (d.fc * (1 <<< (4 * d.ell)) + tailLoc)
      let tailGOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
      let bitOff ← pure (((cnt - 1) % (sPage / slabW)) * slabW)
      if tailGOff < d.maxPages ∧ bitOff + slabW ≤ sPage then
        let metaAddr ← pure (d.base + d.offMeta)
        let gPage ← pure (d.instIdx * d.maxPages + tailGOff)
        let tailSlab ← readPageSliceGenProg ⟨metaAddr, d.w, sPage, gPage, bitOff, slabW⟩
        pure ((cnt, tailLoc), (tailGOff, tailSlab))
      else pure ((0, 0), (0, 0))
    else pure ((0, 0), (0, 0))
  else pure ((0, 0), (0, 0))

private theorem realizesBounded_vbaReadTailInfoGen :
    RealizesBounded .exact vbaReadTailInfoGenProg vbaCubbyClassWords
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ))) VBACubbyClassPre (fun _ _ => 0) := by
  unfold vbaReadTailInfoGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_readPageSliceGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub,
      hr1, hr2, hfitA, hfitM, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, hpg_w, _, h6ell_w, _, hm_lt, hn1, hn2, _⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    simp only [Nat.one_shiftLeft] at *
    unfold vbaPageBits at hpg_w
    unfold vbaPLocal at hn1 hn2
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hfit_a1 := vbaFit_a1 hr1 hfitA
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    have hfitM_raw : d.base + d.offMeta +
        (((d.instIdx + 1) * d.maxPages) * 2 ^ (3 * d.ell)) / d.w + 2 < 2 ^ d.w := hfitM
    try unfold Fits)
  all_goals try omega
  all_goals try exact (vbaAux1_cls_idx_lt (c := d.c) hell65 hb_pow (by omega) (by
    unfold vbaCMax
    omega)).trans hn1
  all_goals try
    refine vbaInstPage_add_lt ?_ hm_lt
    omega
  all_goals first
    | exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial, by omega, by omega,
        vbaAux1_cls_idx_lt (c := d.c) hell65 hb_pow (by omega) (by
          unfold vbaCMax
          omega), hfit_a1⟩
    | (refine ⟨d.numCubbies * 2 ^ (4 * d.ell), trivial, by omega, by omega, ?_,
         vbaFit_a2 hr2 hfitA⟩
       rw [Nat.mul_comm _ (2 ^ (4 * d.ell))]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (Nat.and_two_pow_sub_one_lt _ _))
    | (refine (Nat.le_add_right _ _).trans_lt (vbaSlotInP_mul_le hell65 hb_pow h6ell_w ?_ ?_)
       · unfold vbaCMax
         omega
       · exact (Nat.mod_lt _ (by omega)).trans_le (Nat.div_le_self _ _))
    | (refine vbaSlotInP_mul_le hell65 hb_pow h6ell_w ?_ ?_
       · unfold vbaCMax
         omega
       · exact (Nat.mod_lt _ (by omega)).trans_le (Nat.div_le_self _ _))
    | (refine vbaPageSlicePre_of_fitM hw2 ?_ ?_ ?_ hfitM ?_
       · omega
       · omega
       · unfold vbaPageBits
         omega
       · iterate 6
           try refine memFrontier_le_step ?_
         exact hfrM)
    | fits

/-- Unfolding equation for `vbaReadTailInfoGenProg`. -/
theorem vbaReadTailInfoGenProg_eq (d : VBACubbyClassInput) :
    vbaReadTailInfoGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * d.ell))
        let offA1 ← pure (d.offAux + d.regWords)
        let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
        let raw ← readPackedGenProg (((d.base, offA1), (e10, d.w)), clsIdx)
        let cnt ← pure (raw &&& ((1 <<< (6 * d.ell)) - 1))
        let tailLoc ← pure ((raw >>> (6 * d.ell)) &&& ((1 <<< (4 * d.ell)) - 1))
        let slabW ← pure (40 * d.c + 6 * d.ell)
        if 0 < cnt ∧ 0 < sPage / slabW then
          let offA2 ← pure (d.offAux + 2 * d.regWords)
          let ptrBits ← pure (64 * d.b)
          let gIdx ← pure (d.fc * (1 <<< (4 * d.ell)) + tailLoc)
          let tailGOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
          let bitOff ← pure (((cnt - 1) % (sPage / slabW)) * slabW)
          if tailGOff < d.maxPages ∧ bitOff + slabW ≤ sPage then
            let metaAddr ← pure (d.base + d.offMeta)
            let gPage ← pure (d.instIdx * d.maxPages + tailGOff)
            let tailSlab ← readPageSliceGenProg ⟨metaAddr, d.w, sPage, gPage, bitOff, slabW⟩
            pure ((cnt, tailLoc), (tailGOff, tailSlab))
          else pure ((0, 0), (0, 0))
        else pure ((0, 0), (0, 0))
      else pure ((0, 0), (0, 0))) := by
  rfl

attribute [irreducible] vbaReadTailInfoGenProg

/-- Input record for `vbaSwapAndClearScGenProg`. -/
structure VBASwapClearInput where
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
  /-- Global sub-chunk index `sc` being vacated. -/
  sc : ℕ
  /-- Previous `3`-part header word `hOld` at `sc`. -/
  hOld : ℕ
  /-- Raw tail slab bits read from the tail slot of class `c`. -/
  tailSlab : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaSwapClearWords : VBASwapClearInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, G : wordWords, ell : wordWords,
  numCubbies : wordWords, instIdx : wordWords, maxPages : wordWords, sc : wordWords,
  hOld : wordWords, tailSlab : wordWords

private def VBASwapClearPre (w : ℕ) (d : VBASwapClearInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 3 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧
    packedWords (d.numCubbies * (2 ^ (6 * d.ell) / d.G)) (8 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Swap `d.tailSlab` into `d.sc`'s vacated slab slot (when `d.sc` is non-tail) and clear header
`d.sc` to `0`. -/
def vbaSwapAndClearScGenProg (d : VBASwapClearInput) : Memory.Prog Unit := do
  let e8 ← pure (8 * d.ell)
  if e8 < d.w ∧ 0 < d.G then
    let scPerC ← pure ((1 <<< (6 * d.ell)) / d.G)
    if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
      let fc ← pure (d.sc / scPerC)
      let c ← pure (d.hOld &&& ((1 <<< d.ell) - 1))
      if fc < d.numCubbies ∧ 1 ≤ c ∧ c ≤ d.b / 16 + 1 then
        let tailOwnerLoc ← pure (d.tailSlab >>> (40 * c))
        if tailOwnerLoc ≠ d.sc % scPerC ∧ tailOwnerLoc < scPerC then
          let sPage ← pure (1 <<< (3 * d.ell))
          let offA2 ← pure (d.offAux + 2 * d.regWords)
          let ptrBits ← pure (64 * d.b)
          let gIdx ← pure (fc * (1 <<< (4 * d.ell)) +
            ((d.hOld >>> d.ell) &&& ((1 <<< (4 * d.ell)) - 1)))
          let gOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
          let slabW ← pure (40 * c + 6 * d.ell)
          let bitOff ← pure (((d.hOld >>> (5 * d.ell)) &&& (sPage - 1)) * slabW)
          if gOff < d.maxPages ∧ bitOff + slabW ≤ sPage then
            let metaAddr ← pure (d.base + d.offMeta)
            let gPage ← pure (d.instIdx * d.maxPages + gOff)
            writePageSliceGenProg (⟨metaAddr, d.w, sPage, gPage, bitOff, slabW⟩, d.tailSlab)
            let tailSc ← pure (fc * scPerC + tailOwnerLoc)
            let hMasked ← pure (d.hOld &&& ((1 <<< e8) - 1))
            writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), tailSc), hMasked)
          else pure ()
        else pure ()
      else pure ()
      let z0 ← pure 0
      writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), d.sc), z0)
    else pure ()
  else pure ()

private theorem realizesBounded_vbaSwapAndClearScGen :
    RealizesBounded .exact vbaSwapAndClearScGenProg vbaSwapClearWords
      (WordEncoding.encode (α := Unit)) VBASwapClearPre (fun _ _ => 0) := by
  unfold vbaSwapAndClearScGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_writePageSliceGen,
    realizesBounded_writePackedGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub,
      hr0, hr2, hfitA, hfitM, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, hpg_w, _, h6ell_w, _, hm_lt, _, hn2, _⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    simp only [Nat.one_shiftLeft] at *
    have h1_1 : 1 ≤ 2 ^ d.ell := Nat.one_le_two_pow
    have h1_3 : 1 ≤ 2 ^ (3 * d.ell) := Nat.one_le_two_pow
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_8 : 1 ≤ 2 ^ (8 * d.ell) := Nat.one_le_two_pow
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hnSc := vbaNumSc_lt_two_pow_w (G := d.G) hcub
    have h1_w : 2 ^ d.ell < 2 ^ d.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have he8_w : 2 ^ (8 * d.ell) < 2 ^ d.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hfit_a0 := vbaFit_a0 hr0 hfitA
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    unfold vbaPageBits at hpg_w
    unfold vbaPLocal at hn2
    try unfold Fits)
  all_goals try omega
  all_goals try
    refine Nat.lt_trans ?_ hnSc
    rw [Nat.mul_comm _ (2 ^ (6 * d.ell) / d.G)]
    exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega)
  all_goals try exact vbaInstPage_add_lt (by omega) hm_lt
  all_goals first
    | (refine ⟨d.numCubbies * 2 ^ (4 * d.ell), trivial, by omega, by omega, ?_,
         vbaFit_a2 hr2 hfitA⟩
       rw [Nat.mul_comm _ (2 ^ (4 * d.ell))]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (Nat.and_two_pow_sub_one_lt _ _))
    | (refine (Nat.le_add_right _ _).trans_lt (vbaSlotInP_mul_le hell65 hb_pow h6ell_w ?_
         (Nat.and_two_pow_sub_one_lt _ (3 * d.ell)))
       unfold vbaCMax
       omega)
    | (refine vbaSlotInP_mul_le hell65 hb_pow h6ell_w ?_
         (Nat.and_two_pow_sub_one_lt _ (3 * d.ell))
       unfold vbaCMax
       omega)
    | (refine vbaPageSlicePre_of_fitM hw2 (by omega) (by omega) ?_ hfitM ?_
       · unfold vbaPageBits
         omega
       · iterate 6
           try refine memFrontier_le_step ?_
         exact hfrM)
    | (refine ⟨d.numCubbies * (2 ^ (6 * d.ell) / d.G), trivial, by omega, by omega, ?_, hfit_a0⟩
       rw [Nat.mul_comm _ (2 ^ (6 * d.ell) / d.G)]
       exact Nat.mul_add_lt_mul_of_lt_of_lt (by omega) (by omega))
    | exact ⟨d.numCubbies * (2 ^ (6 * d.ell) / d.G), trivial, by omega, by omega,
        (by omega : d.sc < d.numCubbies * (2 ^ (6 * d.ell) / d.G)), hfit_a0⟩
    | fits

/-- Unfolding equation for `vbaSwapAndClearScGenProg`. -/
theorem vbaSwapAndClearScGenProg_eq (d : VBASwapClearInput) :
    vbaSwapAndClearScGenProg d = (do
      let e8 ← pure (8 * d.ell)
      if e8 < d.w ∧ 0 < d.G then
        let scPerC ← pure ((1 <<< (6 * d.ell)) / d.G)
        if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
          let fc ← pure (d.sc / scPerC)
          let c ← pure (d.hOld &&& ((1 <<< d.ell) - 1))
          if fc < d.numCubbies ∧ 1 ≤ c ∧ c ≤ d.b / 16 + 1 then
            let tailOwnerLoc ← pure (d.tailSlab >>> (40 * c))
            if tailOwnerLoc ≠ d.sc % scPerC ∧ tailOwnerLoc < scPerC then
              let sPage ← pure (1 <<< (3 * d.ell))
              let offA2 ← pure (d.offAux + 2 * d.regWords)
              let ptrBits ← pure (64 * d.b)
              let gIdx ← pure (fc * (1 <<< (4 * d.ell)) +
                ((d.hOld >>> d.ell) &&& ((1 <<< (4 * d.ell)) - 1)))
              let gOff ← readPackedGenProg (((d.base, offA2), (ptrBits, d.w)), gIdx)
              let slabW ← pure (40 * c + 6 * d.ell)
              let bitOff ← pure (((d.hOld >>> (5 * d.ell)) &&& (sPage - 1)) * slabW)
              if gOff < d.maxPages ∧ bitOff + slabW ≤ sPage then
                let metaAddr ← pure (d.base + d.offMeta)
                let gPage ← pure (d.instIdx * d.maxPages + gOff)
                writePageSliceGenProg (⟨metaAddr, d.w, sPage, gPage, bitOff, slabW⟩, d.tailSlab)
                let tailSc ← pure (fc * scPerC + tailOwnerLoc)
                let hMasked ← pure (d.hOld &&& ((1 <<< e8) - 1))
                writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), tailSc), hMasked)
              else pure ()
            else pure ()
          else pure ()
          let z0 ← pure 0
          writePackedGenProg ((((d.base, d.offAux), (e8, d.w)), d.sc), z0)
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaSwapAndClearScGenProg

/-- Input record for `vbaFinishRemoveClassGenProg`. -/
structure VBAFinishRemoveInput where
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
  /-- Scale exponent `ell`. -/
  ell : ℕ
  /-- Total number of cubbies. -/
  numCubbies : ℕ
  /-- `VarBitArray` instance index (`< 3`). -/
  instIdx : ℕ
  /-- Global page budget per `VarBitArray` instance. -/
  maxPages : ℕ
  /-- Target cubby index `fc`. -/
  fc : ℕ
  /-- Size class `c`. -/
  c : ℕ
  /-- Decremented active slab count `cnt - 1`. -/
  cntNew : ℕ
  /-- Tail local page ID `tailLoc`. -/
  tailLoc : ℕ
  /-- Tail global page offset `tailGOff`. -/
  tailGOff : ℕ
deriving Repr, DecidableEq

private word_enc_structure vbaFinishRemoveWords : VBAFinishRemoveInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, ell : wordWords, numCubbies : wordWords,
  instIdx : wordWords, maxPages : wordWords, fc : wordWords, c : wordWords,
  cntNew : wordWords, tailLoc : wordWords, tailGOff : wordWords

private def VBAFinishRemovePre (w : ℕ) (d : VBAFinishRemoveInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 3 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧ Fits w (d.base + 32) ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + 32 ≤ s.frontier ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Update class `(d.fc, d.c)`'s tail count/page descriptor in `Aux1` and recycle the vacated
tail page if the per-page slab capacity `sPage / slabW` divides `d.cntNew`. -/
def vbaFinishRemoveClassGenProg (d : VBAFinishRemoveInput) : Memory.Prog Unit := do
  let e10 ← pure (10 * d.ell)
  if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
    let sPage ← pure (1 <<< (3 * d.ell))
    let slabW ← pure (40 * d.c + 6 * d.ell)
    if 0 < sPage / slabW ∧ d.cntNew < 1 <<< (6 * d.ell) ∧ d.tailLoc < 1 <<< (4 * d.ell) then
      let cap ← pure (sPage / slabW)
      let offA1 ← pure (d.offAux + d.regWords)
      if d.cntNew % cap = 0 then
        vbaRecycleTailLocalGenProg
          ⟨d.base, offA1, d.ell, d.w, d.numCubbies, d.fc, d.c, d.cntNew, d.tailLoc⟩
        if d.tailGOff < d.maxPages then
          let hdrFreeAddr ← pure (d.base + 16 + 2 * d.instIdx)
          let metaAddr ← pure (d.base + d.offMeta)
          let instPageBase ← pure (d.instIdx * d.maxPages)
          let ptrBits ← pure (64 * d.b)
          vbaFreeGlobalPageGenProg
            ⟨hdrFreeAddr, metaAddr, d.w, sPage, instPageBase, d.maxPages, ptrBits, d.tailGOff⟩
        else pure ()
      else
        let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
        let newCls ← pure (d.cntNew + (d.tailLoc <<< (6 * d.ell)))
        writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
    else pure ()
  else pure ()

private theorem realizesBounded_vbaFinishRemoveClassGen :
    RealizesBounded .exact vbaFinishRemoveClassGenProg vbaFinishRemoveWords
      (WordEncoding.encode (α := Unit)) VBAFinishRemovePre (fun _ _ => 0) := by
  unfold vbaFinishRemoveClassGenProg
  realize [realizesBounded_writePackedGen, realizesBounded_vbaRecycleTailLocalGen,
    realizesBounded_vbaFreeGlobalPageGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32,
      hr1, hfitA, hfitM, hfr32, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, hpg_w, h2pl_w, h6ell_w, h6_10, hm_lt, hn1, _, h10w⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    simp only [Nat.one_shiftLeft] at *
    unfold vbaPageBits at hpg_w
    unfold vbaPLocal at h2pl_w hn1
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have hzM : 0 ≤ (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / d.w := Nat.zero_le _
    have him : d.instIdx * d.maxPages + d.maxPages < 2 ^ d.w :=
      (Nat.succ_mul d.instIdx d.maxPages) ▸ hm_lt
    have hfit_a1 := vbaFit_a1 hr1 hfitA
    have hf32_raw : d.base + 32 < 2 ^ d.w := hf32
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    have hfitM_raw : d.base + d.offMeta +
        (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / d.w + 2 < 2 ^ d.w := hfitM
    try unfold Fits)
  all_goals try omega
  all_goals try exact (vbaAux1_cls_idx_lt (c := d.c) hell65 hb_pow (by omega) (by
    unfold vbaCMax
    omega)).trans hn1
  all_goals try
    have hsh6 := shiftLeft_lt_two_pow_of_lt (by omega : d.tailLoc < 2 ^ (4 * d.ell))
      (by omega : 4 * d.ell + 6 * d.ell ≤ 10 * d.ell)
    omega
  all_goals first
    | (refine ⟨rfl, hell65, ?_, hcub, ?_, ?_⟩
       · dsimp only
         omega
       · dsimp only
         fits [hr1]
       · dsimp only
         unfold vbaPLocal at hr1 ⊢
         omega)
    | (refine ⟨rfl, hw2, h64b, ?_, memFrontier_lt_step (by
         dsimp only
         omega), him, fun g hg => ?_⟩
       · dsimp only
         fits [hiI]
       · exact (vbaPageSlicePre_of_fitM hw2 h64b.le hg (Nat.zero_le _) hfitM
           (memFrontier_le_step hfrM)).2.2.2)
    | exact ⟨d.numCubbies * (2 * 2 ^ (4 * d.ell)), trivial, by omega, by omega,
        vbaAux1_cls_idx_lt (c := d.c) hell65 hb_pow (by omega) (by
          unfold vbaCMax
          omega), hfit_a1⟩

/-- Unfolding equation for `vbaFinishRemoveClassGenProg`. -/
theorem vbaFinishRemoveClassGenProg_eq (d : VBAFinishRemoveInput) :
    vbaFinishRemoveClassGenProg d = (do
      let e10 ← pure (10 * d.ell)
      if e10 < d.w ∧ d.fc < d.numCubbies ∧ 1 ≤ d.c ∧ d.c ≤ d.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * d.ell))
        let slabW ← pure (40 * d.c + 6 * d.ell)
        if 0 < sPage / slabW ∧ d.cntNew < 1 <<< (6 * d.ell) ∧
            d.tailLoc < 1 <<< (4 * d.ell) then
          let cap ← pure (sPage / slabW)
          let offA1 ← pure (d.offAux + d.regWords)
          if d.cntNew % cap = 0 then
            vbaRecycleTailLocalGenProg
              ⟨d.base, offA1, d.ell, d.w, d.numCubbies, d.fc, d.c, d.cntNew, d.tailLoc⟩
            if d.tailGOff < d.maxPages then
              let hdrFreeAddr ← pure (d.base + 16 + 2 * d.instIdx)
              let metaAddr ← pure (d.base + d.offMeta)
              let instPageBase ← pure (d.instIdx * d.maxPages)
              let ptrBits ← pure (64 * d.b)
              vbaFreeGlobalPageGenProg
                ⟨hdrFreeAddr, metaAddr, d.w, sPage, instPageBase, d.maxPages, ptrBits, d.tailGOff⟩
            else pure ()
          else
            let clsIdx ← pure (d.fc * (2 * (1 <<< (4 * d.ell))) + 1 + d.c)
            let newCls ← pure (d.cntNew + (d.tailLoc <<< (6 * d.ell)))
            writePackedGenProg ((((d.base, offA1), (e10, d.w)), clsIdx), newCls)
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaFinishRemoveClassGenProg

/-- Input record for `vbaRemoveCoreGenProg`. -/
structure VBARemoveInput where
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
  /-- Global sub-chunk index `sc` to remove from its current size class. -/
  sc : ℕ
deriving Repr, DecidableEq

/-- Explicit `12`-word register encoding of `VBARemoveInput`. -/
word_enc_structure vbaRemoveWords : VBARemoveInput where
  base : wordWords, offAux : wordWords, regWords : wordWords, offMeta : wordWords,
  w : wordWords, b : wordWords, G : wordWords, ell : wordWords,
  numCubbies : wordWords, instIdx : wordWords, maxPages : wordWords, sc : wordWords

/-- Frontier-bounded safety domain for `vbaRemoveCoreGenProg`. -/
@[expose] def VBARemovePre (w : ℕ) (d : VBARemoveInput) (s : Memory.State) : Prop :=
  d.w = w ∧ 65 ≤ d.ell ∧ 64 * d.ell < d.b ∧ 64 * d.b < w ∧
    d.b ≤ 2 ^ d.ell / 64 ∧ d.instIdx < 3 ∧ d.maxPages + 1 < 2 ^ (64 * d.b) ∧
    (d.numCubbies + 1) * 2 ^ (6 * d.ell) < 2 ^ w ∧ Fits w (d.base + 32) ∧
    packedWords (d.numCubbies * (2 ^ (6 * d.ell) / d.G)) (8 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * (2 * vbaPLocal d.ell)) (10 * d.ell) w ≤ d.regWords ∧
    packedWords (d.numCubbies * vbaPLocal d.ell) (64 * d.b) w ≤ d.regWords ∧
    Fits w (d.base + d.offAux + 3 * d.regWords) ∧
    Fits w (d.base + d.offMeta +
      (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2) ∧
    d.base + 32 ≤ s.frontier ∧
    d.base + d.offAux + 3 * d.regWords ≤ s.frontier ∧
    d.base + d.offMeta + (((d.instIdx + 1) * d.maxPages) * vbaPageBits d.ell) / w + 2 ≤
      s.frontier

/-- Swap-compact removal of sub-chunk `d.sc` from its current `VarBitArray` size class. -/
def vbaRemoveCoreGenProg (d : VBARemoveInput) : Memory.Prog Unit := do
  let e8 ← pure (8 * d.ell)
  if 10 * d.ell < d.w ∧ 0 < d.G then
    let scPerC ← pure ((1 <<< (6 * d.ell)) / d.G)
    if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
      let hOld ← readPackedGenProg (((d.base, d.offAux), (e8, d.w)), d.sc)
      let c ← pure (hOld &&& ((1 <<< d.ell) - 1))
      if c = 0 then
        pure ()
      else if c ≤ d.b / 16 + 1 then
        let fc ← pure (d.sc / scPerC)
        if fc < d.numCubbies ∧ 0 < (1 <<< (3 * d.ell)) / (40 * c + 6 * d.ell) then
          let info ← vbaReadTailInfoGenProg
            ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
              d.numCubbies, d.instIdx, d.maxPages, fc, c⟩
          let ((cnt, tailLoc), (tailGOff, tailSlab)) := info
          if 0 < cnt ∧ cnt ≤ (1 <<< (6 * d.ell)) ∧ tailLoc < (1 <<< (4 * d.ell)) then
            vbaSwapAndClearScGenProg
              ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.G, d.ell,
                d.numCubbies, d.instIdx, d.maxPages, d.sc, hOld, tailSlab⟩
            let cntNew ← pure (cnt - 1)
            vbaFinishRemoveClassGenProg
              ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
                d.numCubbies, d.instIdx, d.maxPages, fc, c, cntNew, tailLoc, tailGOff⟩
          else pure ()
        else pure ()
      else pure ()
    else pure ()
  else pure ()

/-- Uniform width-free `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`vbaRemoveCoreGenProg`. -/
theorem realizesBounded_vbaRemoveCoreGen :
    RealizesBounded .exact vbaRemoveCoreGenProg vbaRemoveWords (WordEncoding.encode (α := Unit))
      VBARemovePre (fun _ _ => 0) := by
  unfold vbaRemoveCoreGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_vbaReadTailInfoGen,
    realizesBounded_vbaSwapAndClearScGen, realizesBounded_vbaFinishRemoveClassGen]
  all_goals (
    clear hmem hwords
    obtain ⟨hEq, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32,
      hr0, hr1, hr2, hfitA, hfitM, hfr32, hfrA, hfrM⟩ := h
    subst hEq
    obtain ⟨hw2, hpg_w, h2pl_w, h6ell_w, _, hm_lt, _, _, _⟩ :=
      vbaPool_bounds hell65 h64e h64b hb_pow hiI hmP hcub hfitM
    simp only [Nat.one_shiftLeft] at *
    have hnSc := vbaNumSc_lt_two_pow_w (G := d.G) hcub
    have hw_lt : d.w < 2 ^ d.w := Nat.lt_two_pow_self
    have h1_1 : 1 ≤ 2 ^ d.ell := Nat.one_le_two_pow
    have h1_3 : 1 ≤ 2 ^ (3 * d.ell) := Nat.one_le_two_pow
    have h1_4 : 1 ≤ 2 ^ (4 * d.ell) := Nat.one_le_two_pow
    have h1_6 : 1 ≤ 2 ^ (6 * d.ell) := Nat.one_le_two_pow
    have h1_w : 2 ^ d.ell < 2 ^ d.w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    have hfit_a0 := vbaFit_a0 hr0 hfitA
    have hfitA_raw : d.base + d.offAux + 3 * d.regWords < 2 ^ d.w := hfitA
    have hfitM_raw : d.base + d.offMeta +
        (((d.instIdx + 1) * d.maxPages) * 2 ^ (3 * d.ell)) / d.w + 2 < 2 ^ d.w := hfitM
    unfold vbaPLocal vbaPageBits at *
    try unfold Fits)
  all_goals try omega
  all_goals try
    refine ⟨rfl, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hr1, hr2, hfitA, hfitM, ?_, ?_⟩
  all_goals try
    refine ⟨rfl, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hr0, hr2, hfitA, hfitM, ?_, ?_⟩
  all_goals try
    refine ⟨rfl, hell65, h64e, h64b, hb_pow, hiI, hmP, hcub, hf32, hr1, hfitA, hfitM,
      ?_, ?_, ?_⟩
  all_goals try
    exact ⟨d.numCubbies * (2 ^ (6 * d.ell) / d.G), trivial, by omega, by omega, by omega, hfit_a0⟩
  all_goals
    iterate 6
      try refine memFrontier_le_step ?_
    first | exact hfr32 | exact hfrA | exact hfrM

/-- Unfolding equation for `vbaRemoveCoreGenProg`. -/
theorem vbaRemoveCoreGenProg_eq (d : VBARemoveInput) :
    vbaRemoveCoreGenProg d = (do
      let e8 ← pure (8 * d.ell)
      if 10 * d.ell < d.w ∧ 0 < d.G then
        let scPerC ← pure ((1 <<< (6 * d.ell)) / d.G)
        if 0 < scPerC ∧ d.sc < d.numCubbies * scPerC then
          let hOld ← readPackedGenProg (((d.base, d.offAux), (e8, d.w)), d.sc)
          let c ← pure (hOld &&& ((1 <<< d.ell) - 1))
          if c = 0 then
            pure ()
          else if c ≤ d.b / 16 + 1 then
            let fc ← pure (d.sc / scPerC)
            if fc < d.numCubbies ∧ 0 < (1 <<< (3 * d.ell)) / (40 * c + 6 * d.ell) then
              let info ← vbaReadTailInfoGenProg
                ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
                  d.numCubbies, d.instIdx, d.maxPages, fc, c⟩
              let ((cnt, tailLoc), (tailGOff, tailSlab)) := info
              if 0 < cnt ∧ cnt ≤ (1 <<< (6 * d.ell)) ∧ tailLoc < (1 <<< (4 * d.ell)) then
                vbaSwapAndClearScGenProg
                  ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.G, d.ell,
                    d.numCubbies, d.instIdx, d.maxPages, d.sc, hOld, tailSlab⟩
                let cntNew ← pure (cnt - 1)
                vbaFinishRemoveClassGenProg
                  ⟨d.base, d.offAux, d.regWords, d.offMeta, d.w, d.b, d.ell,
                    d.numCubbies, d.instIdx, d.maxPages, fc, c, cntNew, tailLoc, tailGOff⟩
              else pure ()
            else pure ()
          else pure ()
        else pure ()
      else pure ()) := by
  rfl

attribute [irreducible] vbaRemoveCoreGenProg

/-! ## Section 4: Non-Vacuous Concrete Witness -/

private example : ∃ (d : VBARemoveInput) (s : Memory.State),
    VBARemovePre 266369 d s ∧ Memory.WellFormed 266369 s ∧
    RealizesBounded .exact vbaRemoveCoreGenProg vbaRemoveWords (WordEncoding.encode (α := Unit))
      VBARemovePre (fun _ _ => 0) := by
  obtain ⟨vp, s, ⟨henv, _, hfrA, hfrM⟩, hwf, h32_aux, _, _, _⟩ := VBAPre.exists_witness
  have h32_fit : Fits 266369 (vp.frp.base + 32) := by fits [henv.fits_aux]
  have h32_fr : vp.frp.base + 32 ≤ s.frontier := by omega
  refine ⟨⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.G,
      vp.ell, vp.numCubbies, vp.instIdx, vp.maxPages, 0⟩,
    s, ⟨henv.w_eq, henv.ell_ge, henv.ell_mul_lt_b, henv.ptrBits_lt_w, henv.b_le_pow_div,
      henv.instIdx_lt, henv.maxPages_succ_lt, henv.cubby_mul_lt_w, h32_fit,
      henv.dir_le_reg, henv.aux1_le_reg, henv.pgoff_le_reg,
      henv.fits_aux, henv.fits_meta, h32_fr, hfrA, hfrM⟩,
    hwf, realizesBounded_vbaRemoveCoreGen⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
