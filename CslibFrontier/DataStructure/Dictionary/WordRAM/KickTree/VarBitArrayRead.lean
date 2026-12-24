/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.RouterGeomProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.MiniArraySlice
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.Fields
import Mathlib.Tactic.Ring

/-!
# Swap-Compacted Dynamic `VarBitArray` Read Layer and Capacity Bounds

Defines `VBAParams` (`word_enc_structure vbaParamsWords`), `VBAEnv`, `VBAPre`, `VarBitArrayRep`,
`O(1)` read routines (`vbaReadSubChunkWordsGenProg`, `vbaReadGenProg`) with `RealizesBounded .exact`
and `∅`-frame `Memory.FramedTriple` specs, and capacity bounds toward `#5186`.

## Main definitions
* `VBAParams`, `vbaParamsWords`, `vbaSlabBits`, `vbaPLocal`, `vbaCMax`, `vbaScPerCubby`, `vbaNumSc`,
  `vbaPtrBits`, `VBAParams.toQuotaCtx`, `vbaScDir`, `vbaAux1`, `vbaPageGOff`, `vbaReadPageSlice`:
  16-word layout (`instIdx < 3`) and packed/page-slice readers over `vbaPageBits`.
* `VBAEnv`, `VBAPre`, `ClassPageChain`, `VBAFwdSpec`, `VBACubbyClsSpec`, `VBACubbySpec`,
  `VarBitArrayRep`, `vbaReadSubChunkWordsGenProg`, `vbaReadGenProg`, `vbaOwnerOf`,
  `vbaActivePageCount`: safety envelope, `PoolInv`/`vbaGlobNext` rep, `O(1)` readers, owner map.

## Main results
* `VBAPre.mono`, `VarBitArrayRep.congr_mem`, `vbaRep_of_zero`,
  `realizesBounded_vbaReadSubChunkWordsGen`, `realizesBounded_vbaReadGen`,
  `framedTriple_vbaReadSubChunkWordsGen`, `framedTriple_vbaReadGen`, `vbaReadGenProg_spec`,
  `vbaOwnerFn_inj_and_mod`, `vbaCubby_capacity_bounds`, `vbaActivePageCount_congr`,
  `vbaActiveGlob_bound`: frontier monotonicity, frame/zero-init, `RealizesBounded .exact`,
  `FramedTriple`/`FRQuerySpec`, owner injectivity, `< vbaPLocal vp.ell`, and bit-budget bound.

## Implementation notes
* `ClassPageChain.getD_last`, `ClassPageChain.snoc`, `VBAFwdSpec.preserve_at`,
  `VBACubbyClsSpec.congr_of_eq`: chain, forward-map, and per-class invariant preservation helpers.
* `vbaSlabBits_lt_two_pow_ell`, `vbaInstMaxPages_lt_two_pow_w`, `vbaNumSc_lt_two_pow_w`,
  `vbaSc_lt_numSc`, `vbaCMax_lt_two_pow_ell`, `vbaOneAddC_lt_pL`, `vbaAux1_cls_idx_lt`,
  `vbaAux1_meta_idx_lt`, `vbaSlabBit_le_pageBits`, `vbaSlotInP_mul_le`,
  `vbaActivePageCount_eq_cardGlob`, `vbaPageCountSum_add_one`: shared arithmetic, index, and
  page-count helpers for dynamic `VarBitArray` directories and slabs.
* `VBAPre.exists_witness`, `VBAPre.exists_init_witness`: concrete non-vacuity witnesses for
  `VBAPre`, `Memory.WellFormed`, `FRTablesRep`, and zero-initialized `VarBitArrayRep`. -/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory Finset
open Cslib.DataStructure.Dictionary.KickTree BitPackedArray FourRussians IntrusiveDListPool
  MiniArraySlice

/-! ## Section 1: `VBAParams`, `VBAEnv`, `VBAPre`, and `VarBitArrayRep` -/

/-- Sixteen-word runtime bundle for one dynamic `VarBitArray` instance (`instIdx < 3`). -/
structure VBAParams where
  /-- Precomputed Four-Russians table parameters. -/
  frp : FRTablesParams
  /-- Power-of-two sub-chunk entry count (`2 ≤ G`, `G ∣ 2 ^ (6 * ell)`). -/
  G : ℕ
  /-- Scale exponent `ell = Dynamic.logLogFactor n_max`. -/
  ell : ℕ
  /-- Total cubby count `totalCubbies n_max`. -/
  numCubbies : ℕ
  /-- Word offset of the three `AuxRegion`s relative to `frp.base`. -/
  offAux : ℕ
  /-- Word stride per `AuxRegion`. -/
  regWords : ℕ
  /-- Word offset of the slot-metadata pool relative to `frp.base`. -/
  offMeta : ℕ
  /-- Instance index (`instIdx < 3`). -/
  instIdx : ℕ
  /-- Global page capacity allocated to this instance in slot metadata. -/
  maxPages : ℕ
deriving Repr, DecidableEq

/-- Explicit 16-word balanced encoding of `VBAParams`. -/
word_enc_structure vbaParamsWords : VBAParams where
  frp : frTablesParamsWords, G : wordWords, ell : wordWords, numCubbies : wordWords,
  offAux : wordWords, regWords : wordWords, offMeta : wordWords, instIdx : wordWords,
  maxPages : wordWords

/-- Bit width `40 * c + 6 * ell` of a size-class-`c` slab. -/
@[expose] def vbaSlabBits (ell c : ℕ) : ℕ := 40 * c + 6 * ell

/-- Maximum local pages `2 ^ (4 * ell)` per cubby. -/
@[expose] def vbaPLocal (ell : ℕ) : ℕ := 2 ^ (4 * ell)

/-- Maximum size class `b / 16 + 1` for Four-Russians block width `b`. -/
@[expose] def vbaCMax (b : ℕ) : ℕ := b / 16 + 1

/-- Number of sub-chunks per cubby `2 ^ (6 * ell) / G`. -/
@[expose] def vbaScPerCubby (vp : VBAParams) : ℕ := 2 ^ (6 * vp.ell) / vp.G

/-- Total number of logical sub-chunks `vp.numCubbies * vbaScPerCubby vp`. -/
@[expose] def vbaNumSc (vp : VBAParams) : ℕ := vp.numCubbies * vbaScPerCubby vp

/-- Bit width `64 * vp.frp.b` of global page pointers and free-page headers. -/
@[expose] def vbaPtrBits (vp : VBAParams) : ℕ := 64 * vp.frp.b

/-- Project `vp : VBAParams` to a 7-word `VBAQuotaCtx` for `RouterGeomProg.vbaGlobNext`. -/
abbrev VBAParams.toQuotaCtx (vp : VBAParams) : VBAQuotaCtx :=
  ⟨vp.frp.base, vp.frp.w, vp.ell, vp.frp.b, vp.offMeta, vp.instIdx, vp.maxPages⟩

/-- Read sub-chunk directory entry `sc` from `AuxRegion offAux`. -/
abbrev vbaScDir (vp : VBAParams) (mem : ℕ → ℕ) (sc : ℕ) : ℕ :=
  readPacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w mem sc

/-- Read per-cubby allocator / class / page-chain entry `idx` from `AuxRegion (offAux + 1)`. -/
abbrev vbaAux1 (vp : VBAParams) (mem : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readPacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w mem idx

/-- Read global page offset `gOff < vp.maxPages` of `(fc, locP)` from `AuxRegion (offAux + 2)`. -/
abbrev vbaPageGOff (vp : VBAParams) (mem : ℕ → ℕ) (fc locP : ℕ) : ℕ :=
  readPacked (vp.frp.base + vp.offAux + 2 * vp.regWords) (vbaPtrBits vp) vp.frp.w mem
    (fc * vbaPLocal vp.ell + locP)

/-- Read `len`-bit slice at bit offset `bitInPage` of global slot-metadata page `gPage`. -/
abbrev vbaReadPageSlice (vp : VBAParams) (mem : ℕ → ℕ) (gPage bitInPage len : ℕ) : ℕ :=
  readBitSlice (vp.frp.base + vp.offMeta)
    (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) gPage bitInPage)
    (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) gPage bitInPage) len vp.frp.w mem

/-- Word-size safety envelope for `VBAParams` on a `w`-bit Word RAM. -/
structure VBAEnv (w : ℕ) (vp : VBAParams) : Prop where
  /-- Embedded Four-Russians word width matches `w`. -/
  w_eq : vp.frp.w = w
  /-- Scale exponent is at least `65`. -/
  ell_ge : 65 ≤ vp.ell
  /-- Four-Russians block width exceeds `64 * ell`. -/
  ell_mul_lt_b : 64 * vp.ell < vp.frp.b
  /-- Global page pointer width fits strictly in `w`. -/
  ptrBits_lt_w : 64 * vp.frp.b < w
  /-- Four-Russians block width fits inside `2 ^ ell / 64`. -/
  b_le_pow_div : vp.frp.b ≤ 2 ^ vp.ell / 64
  /-- Sub-chunks contain at least two entries. -/
  G_ge : 2 ≤ vp.G
  /-- Sub-chunk size permits empty nibble encoding inside `vp.frp.b / 2`. -/
  G_le_half_b : vp.G ≤ vp.frp.b / 2
  /-- Sub-chunk size divides cubby size `2 ^ (6 * ell)`. -/
  G_dvd : vp.G ∣ 2 ^ (6 * vp.ell)
  /-- Instance index lies in `{0, 1, 2}`. -/
  instIdx_lt : vp.instIdx < 3
  /-- Global page capacity plus sentinel fits in `vbaPtrBits vp`. -/
  maxPages_succ_lt : vp.maxPages + 1 < 2 ^ (vbaPtrBits vp)
  /-- Total cubby capacity plus one fits in a machine word. -/
  cubby_mul_lt_w : (vp.numCubbies + 1) * 2 ^ (6 * vp.ell) < 2 ^ w
  /-- Sub-chunk directory fits inside one `AuxRegion`. -/
  dir_le_reg : packedWords (vbaNumSc vp) (8 * vp.ell) w ≤ vp.regWords
  /-- Per-cubby allocator metadata fits inside one `AuxRegion`. -/
  aux1_le_reg : packedWords (vp.numCubbies * (2 * vbaPLocal vp.ell)) (10 * vp.ell) w ≤ vp.regWords
  /-- Global page map fits inside one `AuxRegion`. -/
  pgoff_le_reg : packedWords (vp.numCubbies * vbaPLocal vp.ell) (vbaPtrBits vp) w ≤ vp.regWords
  /-- Three `AuxRegion`s fit in `w`-bit addresses. -/
  fits_aux : Fits w (vp.frp.base + vp.offAux + 3 * vp.regWords)
  /-- Instance's slice of slot metadata fits in `w`-bit addresses. -/
  fits_meta : Fits w (vp.frp.base + vp.offMeta +
    (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / w + 2)

/-- Combined `VBAEnv`, Four-Russians validity, and frontier precondition for read routines. -/
@[expose] def VBAPre (w : ℕ) (vp : VBAParams) (s : Memory.State) : Prop :=
  VBAEnv w vp ∧ vp.frp.Valid s.frontier ∧
    vp.frp.base + vp.offAux + 3 * vp.regWords ≤ s.frontier ∧
    vp.frp.base + vp.offMeta +
      (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / w + 2 ≤ s.frontier

/-- Frontier monotonicity for `VBAPre`. -/
theorem VBAPre.mono {w : ℕ} {vp : VBAParams} {s t : Memory.State}
    (h : VBAPre w vp s) (hle : s.frontier ≤ t.frontier) : VBAPre w vp t :=
  let ⟨henv, hv, hA, hM⟩ := h
  ⟨henv, hv.mono hle, hA.trans hle, hM.trans hle⟩

private theorem twentyFour_mul_lt_two_pow (x : ℕ) (hx : 10 ≤ x) : 24 * x < 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ _ _ ih =>
    rw [Nat.pow_succ]
    omega

/-- Size-class-`c` slab width is strictly below `2 ^ ell`. -/
theorem vbaSlabBits_lt_two_pow_ell {ell b c : ℕ} (hell65 : 65 ≤ ell)
    (hb_pow : b ≤ 2 ^ ell / 64) (hc : c ≤ vbaCMax b) :
    vbaSlabBits ell c < 2 ^ ell := by
  unfold vbaSlabBits vbaCMax at *
  have h24 := twentyFour_mul_lt_two_pow ell (by omega)
  have hpow65 := Nat.pow_le_pow_right Nat.two_pos hell65
  have : 4096 ≤ 2 ^ 65 := by decide
  omega

/-- Total logical sub-chunks `numCubbies * (2 ^ (6 * ell) / G)` fits strictly in `2 ^ w`. -/
theorem vbaNumSc_lt_two_pow_w {numCubbies ell G w : ℕ}
    (hcub : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w) :
    numCubbies * (2 ^ (6 * ell) / G) < 2 ^ w :=
  (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans_lt
    ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hcub)

/-- `(instIdx + 1) * maxPages` fits strictly inside `2 ^ w`. -/
theorem vbaInstMaxPages_lt_two_pow_w {w ell b instIdx maxPages base offMeta : ℕ}
    (hw : 0 < w) (hell65 : 65 ≤ ell) (hb_pow : b ≤ 2 ^ ell / 64) (hiI : instIdx < 3)
    (hmP : maxPages + 1 < 2 ^ (64 * b))
    (hfM : Fits w (base + offMeta + (((instIdx + 1) * maxPages) * vbaPageBits ell) / w + 2)) :
    (instIdx + 1) * maxPages < 2 ^ w := by
  rcases le_or_gt w (vbaPageBits ell) with hws | hsw
  · have h1 := (Nat.le_div_iff_mul_le hw).mpr
      (Nat.mul_le_mul_left ((instIdx + 1) * maxPages) hws)
    have hfit : _ < 2 ^ w := hfM
    omega
  · have h3m : (instIdx + 1) * maxPages < 2 ^ (64 * b + 2) :=
      ((Nat.mul_le_mul_right _ hiI).trans_lt
        (by omega : 3 * maxPages < 4 * 2 ^ (64 * b))).trans_eq
        (by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, add_comm])
    have h4 : 4 ≤ 2 ^ ell :=
      (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have h2e : 2 * 2 ^ ell ≤ 2 ^ (3 * ell) :=
      ((Nat.mul_comm ..).trans (Nat.pow_succ ..).symm) ▸
        Nat.pow_le_pow_right Nat.two_pos (by omega)
    unfold vbaPageBits at hsw
    exact h3m.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))

section EnvArith

variable {w : ℕ} {vp : VBAParams}

private theorem VBAEnv.two_le_w (h : VBAEnv w vp) : 2 ≤ vp.frp.w :=
  h.w_eq ▸ (Nat.le_trans (by decide : 2 ≤ 64 * (64 * 65)) ((Nat.mul_le_mul_left 64
    ((Nat.mul_le_mul_left 64 h.ell_ge).trans h.ell_mul_lt_b.le)).trans h.ptrBits_lt_w.le))

/-- Word width `w` is positive under `VBAEnv w vp`. -/
theorem VBAEnv.w_pos (h : VBAEnv w vp) : 0 < vp.frp.w := lt_of_lt_of_le (by decide) h.two_le_w

/-- Cubby size `2 ^ (6 * vp.ell)` fits strictly in `2 ^ w`. -/
theorem VBAEnv.sixEll_lt_two_pow_w (h : VBAEnv w vp) : 2 ^ (6 * vp.ell) < 2 ^ w :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt h.cubby_mul_lt_w

/-- Page bit capacity `vbaPageBits vp.ell` fits strictly in `2 ^ w`. -/
theorem VBAEnv.pageBits_lt_two_pow_w (h : VBAEnv w vp) : vbaPageBits vp.ell < 2 ^ w :=
  (Nat.pow_le_pow_right Nat.two_pos (by omega : 3 * vp.ell ≤ 6 * vp.ell)).trans_lt
    h.sixEll_lt_two_pow_w

/-- Local page bound `vbaPLocal vp.ell` fits strictly in `2 ^ w`. -/
theorem VBAEnv.pLocal_lt_two_pow_w (h : VBAEnv w vp) : vbaPLocal vp.ell < 2 ^ w :=
  (Nat.pow_le_pow_right Nat.two_pos (by omega : 4 * vp.ell ≤ 6 * vp.ell)).trans_lt
    h.sixEll_lt_two_pow_w

/-- Number of cubbies fits strictly in `2 ^ w`. -/
theorem VBAEnv.numCubbies_lt_two_pow_w (h : VBAEnv w vp) : vp.numCubbies < 2 ^ w :=
  lt_of_lt_of_le (Nat.lt_succ_self _)
    ((Nat.le_mul_of_pos_right _ Nat.one_le_two_pow).trans h.cubby_mul_lt_w.le)

/-- Block width scaled by `64` fits in `2 ^ vp.ell`. -/
theorem VBAEnv.sixtyFour_mul_b_le_two_pow_ell (h : VBAEnv w vp) : 64 * vp.frp.b ≤ 2 ^ vp.ell := by
  have := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp h.b_le_pow_div
  omega

/-- Number of sub-chunks per cubby is positive. -/
theorem VBAEnv.scPerCubby_pos (h : VBAEnv w vp) : 0 < vbaScPerCubby vp :=
  Nat.div_pos (Nat.le_of_dvd (Nat.two_pow_pos _) h.G_dvd) ((by decide : 0 < 2).trans_le h.G_ge)

/-- `(vp.instIdx + 1) * vp.maxPages` fits inside `2 ^ w`. -/
theorem VBAEnv.instMaxPages_le_two_pow_w (h : VBAEnv w vp) :
    (vp.instIdx + 1) * vp.maxPages ≤ 2 ^ w :=
  (vbaInstMaxPages_lt_two_pow_w (h.w_eq ▸ h.w_pos) h.ell_ge h.b_le_pow_div h.instIdx_lt
    h.maxPages_succ_lt h.fits_meta).le

end EnvArith

/-- Reverse-linked 0-based page chain for one size class inside a cubby. -/
@[expose] def ClassPageChain (prevOf : ℕ → ℕ) : List ℕ → ℕ → Prop
  | [], _ => True
  | [p₀], tailLoc => tailLoc = p₀
  | p₀ :: p₁ :: ps, tailLoc => ClassPageChain prevOf (p₁ :: ps) tailLoc ∧ prevOf p₁ = p₀

/-- Frame congruence of `ClassPageChain` under agreement of `prevOf` on `L`. -/
theorem ClassPageChain.congr_prev {f₁ f₂ : ℕ → ℕ} :
    ∀ {L : List ℕ} {tailLoc : ℕ}, (∀ x ∈ L, f₁ x = f₂ x) →
      ClassPageChain f₁ L tailLoc → ClassPageChain f₂ L tailLoc
  | [], _, _, _ => trivial
  | [_], _, _, hch => hch
  | p₀ :: p₁ :: _, _, heq, ⟨hch, hprev⟩ =>
    ⟨ClassPageChain.congr_prev (fun x hx => heq x (List.mem_cons_of_mem p₀ hx)) hch,
      (heq p₁ (List.mem_cons_of_mem p₀ List.mem_cons_self)).symm.trans hprev⟩

/-- The last element of a nonempty `ClassPageChain` equals its tail pointer `tailLoc`. -/
theorem ClassPageChain.getD_last {prevOf : ℕ → ℕ} :
    ∀ {L : List ℕ} {tailLoc : ℕ}, L ≠ [] → ClassPageChain prevOf L tailLoc →
      L.getD (L.length - 1) 0 = tailLoc
  | [], _, hne, _ => (hne rfl).elim
  | [_], _, _, hch => hch.symm
  | _ :: p₁ :: ps, _, _, ⟨hch, _⟩ =>
    ClassPageChain.getD_last (L := p₁ :: ps) (List.cons_ne_nil _ _) hch

/-- Appending a new tail page `pNew` whose predecessor (when `L` is nonempty) is `oldTail`
preserves `ClassPageChain`. -/
theorem ClassPageChain.snoc {prevOf : ℕ → ℕ} :
    ∀ {L : List ℕ} {oldTail pNew : ℕ}, ClassPageChain prevOf L oldTail →
      (L ≠ [] → prevOf pNew = oldTail) → ClassPageChain prevOf (L ++ [pNew]) pNew
  | [], _, _, _, _ => rfl
  | [_], _, _, hch, hprev => ⟨rfl, (hprev (List.cons_ne_nil _ _)).trans hch⟩
  | _ :: p₁ :: ps, _, _, ⟨hch, hprev₀⟩, hprev =>
    ⟨ClassPageChain.snoc (L := p₁ :: ps) hch (fun _ => hprev (List.cons_ne_nil _ _)), hprev₀⟩

/-- Forward `scDir` directory map invariant for `VarBitArrayRep`. -/
@[expose] def VBAFwdSpec (vp : VBAParams) (arr : ℕ → MiniArray ℕ vp.G)
    (locPagesOf : ℕ → ℕ → List ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ fc < vp.numCubbies, ∀ locSc < vbaScPerCubby vp,
    let sc := fc * vbaScPerCubby vp + locSc
    let h := vbaScDir vp mem sc
    let c := h % 2 ^ vp.ell
    let locP := (h / 2 ^ vp.ell) % vbaPLocal vp.ell
    let slotInP := (h / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
    h < 2 ^ (8 * vp.ell) ∧ (c = 0 ↔ arr sc = MiniArray.init 0) ∧ (c = 0 → h = 0) ∧
    (c ≠ 0 → 1 ≤ c ∧ c ≤ vbaCMax vp.frp.b ∧ 8 * (c - 1) ≤ vp.G + nibblePref (arr sc) vp.G ∧
      let slabW := vbaSlabBits vp.ell c
      let cap := vbaPageBits vp.ell / slabW
      let cnt := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)
      ∃ k < cnt, locP = (locPagesOf fc c).getD (k / cap) 0 ∧ slotInP = k % cap ∧
        h = c + locP * 2 ^ vp.ell + slotInP * 2 ^ (5 * vp.ell) ∧
        let slab := vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + vbaPageGOff vp mem fc locP)
          (slotInP * slabW) slabW
        slab % 2 ^ (8 * c) = packDelim4 (arr sc) ∧
        (slab / 2 ^ (8 * c)) % 2 ^ (32 * c) = packData4 (arr sc) ∧ slab / 2 ^ (40 * c) = locSc)

/-- Preserves the `VBAFwdSpec` clause at `(fc, locSc)` when the logical sub-chunk `arr sc`, its
directory entry `vbaScDir vp mem sc`, and every active slab witness `(c, k)` remain unchanged. -/
theorem VBAFwdSpec.preserve_at {vp : VBAParams} {arr arr' : ℕ → MiniArray ℕ vp.G}
    {L L' : ℕ → ℕ → List ℕ} {m m' : ℕ → ℕ} {fc locSc : ℕ}
    (hfwd : VBAFwdSpec vp arr L m) (hfc : fc < vp.numCubbies) (hloc : locSc < vbaScPerCubby vp)
    (harr : arr' (fc * vbaScPerCubby vp + locSc) = arr (fc * vbaScPerCubby vp + locSc))
    (hdir : vbaScDir vp m' (fc * vbaScPerCubby vp + locSc) =
      vbaScDir vp m (fc * vbaScPerCubby vp + locSc))
    (hslab :
      let sc := fc * vbaScPerCubby vp + locSc
      let c := vbaScDir vp m sc % 2 ^ vp.ell
      c ∈ Finset.Icc 1 (vbaCMax vp.frp.b) →
      ∀ k < vbaAux1 vp m (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell),
        let slabW := vbaSlabBits vp.ell c
        let cap := vbaPageBits vp.ell / slabW
        let lp := (L fc c).getD (k / cap) 0
        (vbaScDir vp m sc / 2 ^ vp.ell) % vbaPLocal vp.ell = lp →
        (vbaScDir vp m sc / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell = k % cap →
        vbaReadPageSlice vp m (vp.instIdx * vp.maxPages + vbaPageGOff vp m fc lp)
          ((k % cap) * slabW) slabW / 2 ^ (40 * c) = locSc →
        k < vbaAux1 vp m' (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell) ∧
          (L' fc c).getD (k / cap) 0 = lp ∧
          vbaPageGOff vp m' fc lp = vbaPageGOff vp m fc lp ∧
          vbaReadPageSlice vp m' (vp.instIdx * vp.maxPages + vbaPageGOff vp m fc lp)
              ((k % cap) * slabW) slabW =
            vbaReadPageSlice vp m (vp.instIdx * vp.maxPages + vbaPageGOff vp m fc lp)
              ((k % cap) * slabW) slabW) :
    let sc := fc * vbaScPerCubby vp + locSc
    let h := vbaScDir vp m' sc
    let c := h % 2 ^ vp.ell
    let locP := (h / 2 ^ vp.ell) % vbaPLocal vp.ell
    let slotInP := (h / 2 ^ (5 * vp.ell)) % vbaPageBits vp.ell
    h < 2 ^ (8 * vp.ell) ∧ (c = 0 ↔ arr' sc = MiniArray.init 0) ∧ (c = 0 → h = 0) ∧
    (c ≠ 0 → 1 ≤ c ∧ c ≤ vbaCMax vp.frp.b ∧ 8 * (c - 1) ≤ vp.G + nibblePref (arr' sc) vp.G ∧
      let slabW := vbaSlabBits vp.ell c
      let cap := vbaPageBits vp.ell / slabW
      let cnt := vbaAux1 vp m' (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)
      ∃ k < cnt, locP = (L' fc c).getD (k / cap) 0 ∧ slotInP = k % cap ∧
        h = c + locP * 2 ^ vp.ell + slotInP * 2 ^ (5 * vp.ell) ∧
        let slab := vbaReadPageSlice vp m' (vp.instIdx * vp.maxPages + vbaPageGOff vp m' fc locP)
          (slotInP * slabW) slabW
        slab % 2 ^ (8 * c) = packDelim4 (arr' sc) ∧
        (slab / 2 ^ (8 * c)) % 2 ^ (32 * c) = packData4 (arr' sc) ∧
        slab / 2 ^ (40 * c) = locSc) := by
  obtain ⟨hh_lt, hc0_iff, hc0_h, hcne⟩ := hfwd fc hfc locSc hloc
  dsimp only at hh_lt hc0_iff hc0_h hcne ⊢
  rw [harr, hdir]
  refine ⟨hh_lt, hc0_iff, hc0_h, fun hne => ?_⟩
  obtain ⟨hc1, hcM, hlb, k, hk, hlp, hsl, hpk, hdel, hdat, hown⟩ := hcne hne
  have hown' := hown
  rw [hlp, hsl] at hown'
  obtain ⟨hk', hgetD, hpg, hslab_eq⟩ := hslab (Finset.mem_Icc.mpr ⟨hc1, hcM⟩) k hk hlp hsl hown'
  refine ⟨hc1, hcM, hlb, k, hk', hlp.trans hgetD.symm, hsl, hpk, ?_⟩
  rw [hlp, hsl, hpg, hslab_eq, ← hlp, ← hsl]
  exact ⟨hdel, hdat, hown⟩

/-- Per-class local page chain and reverse slab-owner invariant inside cubby `fc`. -/
@[expose] def VBACubbyClsSpec (vp : VBAParams) (locPagesOf : ℕ → ℕ → List ℕ)
    (mem : ℕ → ℕ) (fc c : ℕ) : Prop :=
  let prevLoc (lp : ℕ) :=
    vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell
  let raw := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c)
  let cnt := raw % 2 ^ (6 * vp.ell)
  let tailLoc := raw / 2 ^ (6 * vp.ell)
  let slabW := vbaSlabBits vp.ell c
  let cap := vbaPageBits vp.ell / slabW
  0 < cap ∧ raw < 2 ^ (10 * vp.ell) ∧ cnt < 2 ^ (6 * vp.ell) ∧ tailLoc < vbaPLocal vp.ell ∧
  (locPagesOf fc c).Nodup ∧ (locPagesOf fc c).length = (cnt + cap - 1) / cap ∧
  (cnt = 0 → tailLoc = 0) ∧ ClassPageChain prevLoc (locPagesOf fc c) tailLoc ∧
  (∀ k < cnt,
    let lp := (locPagesOf fc c).getD (k / cap) 0
    let sl := k % cap
    let gOff := vbaPageGOff vp mem fc lp
    let slab := vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + gOff) (sl * slabW) slabW
    let ownerLoc := slab / 2 ^ (40 * c)
    ownerLoc < vbaScPerCubby vp ∧
    vbaScDir vp mem (fc * vbaScPerCubby vp + ownerLoc) =
      c + lp * 2 ^ vp.ell + sl * 2 ^ (5 * vp.ell))

/-- Preserves `VBACubbyClsSpec` for an unchanged class `(fc, c)` whose page list, class counter,
predecessor pointers on `L fc c`, and active-slab owners are preserved. -/
theorem VBACubbyClsSpec.congr_of_eq {vp : VBAParams} {L L' : ℕ → ℕ → List ℕ}
    {m m' : ℕ → ℕ} {fc c : ℕ} (hcls : VBACubbyClsSpec vp L m fc c) (hL : L' fc c = L fc c)
    (hraw : vbaAux1 vp m' (fc * (2 * vbaPLocal vp.ell) + 1 + c) =
      vbaAux1 vp m (fc * (2 * vbaPLocal vp.ell) + 1 + c))
    (hprev : ∀ lp ∈ L fc c,
      vbaAux1 vp m' (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell =
        vbaAux1 vp m (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) % vbaPLocal vp.ell)
    (hown : ∀ k < vbaAux1 vp m (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell),
      let slabW := vbaSlabBits vp.ell c
      let cap := vbaPageBits vp.ell / slabW
      let lp := (L' fc c).getD (k / cap) 0
      let ownerLoc := vbaReadPageSlice vp m'
        (vp.instIdx * vp.maxPages + vbaPageGOff vp m' fc lp) ((k % cap) * slabW) slabW /
        2 ^ (40 * c)
      ownerLoc < vbaScPerCubby vp ∧
        vbaScDir vp m' (fc * vbaScPerCubby vp + ownerLoc) =
          c + lp * 2 ^ vp.ell + (k % cap) * 2 ^ (5 * vp.ell)) :
    VBACubbyClsSpec vp L' m' fc c := by
  obtain ⟨hcp, hraw_lt, hcnt, htl, hnd, hlen, hz, hch, _⟩ := hcls
  dsimp only [VBACubbyClsSpec]
  rw [hraw]
  exact ⟨hcp, hraw_lt, hcnt, htl, hL ▸ hnd, hL ▸ hlen, hz,
    hL ▸ ClassPageChain.congr_prev (fun lp hlp => (hprev lp hlp).symm) hch, hown⟩

/-- Per-cubby local pool, global-page embedding, and class-page invariant for cubby `fc`. -/
@[expose] def VBACubbySpec (vp : VBAParams) (locPagesOf : ℕ → ℕ → List ℕ)
    (activeGlob : Finset ℕ) (mem : ℕ → ℕ) (fc : ℕ) : Prop :=
  let hdr := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell))
  let locHead := hdr % 2 ^ (5 * vp.ell)
  let locBump := hdr / 2 ^ (5 * vp.ell)
  let nextFreeLoc (lp : ℕ) :=
    vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) / vbaPLocal vp.ell
  let activeLoc : Finset ℕ :=
    (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c => (locPagesOf fc c).toFinset)
  hdr < 2 ^ (10 * vp.ell) ∧
  (∀ lp < vbaPLocal vp.ell,
    vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp) < 2 ^ (10 * vp.ell)) ∧
  PoolInv (vbaPLocal vp.ell) activeLoc locHead locBump nextFreeLoc ∧
  (∀ c₁ ∈ Finset.Icc 1 (vbaCMax vp.frp.b), ∀ c₂ ∈ Finset.Icc 1 (vbaCMax vp.frp.b), c₁ ≠ c₂ →
    Disjoint (locPagesOf fc c₁).toFinset (locPagesOf fc c₂).toFinset) ∧
  (∀ lp ∈ activeLoc, vbaPageGOff vp mem fc lp ∈ activeGlob) ∧
  (∀ lp₁ ∈ activeLoc, ∀ lp₂ ∈ activeLoc,
    vbaPageGOff vp mem fc lp₁ = vbaPageGOff vp mem fc lp₂ → lp₁ = lp₂) ∧
  (∀ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b), VBACubbyClsSpec vp locPagesOf mem fc c)

/-- Full representation invariant `VarBitArrayRep vp arr mem` relating `PoolInv`, the three
`AuxRegion`s, and slot-metadata pages `[instIdx * maxPages, (instIdx + 1) * maxPages)` to
`arr : ℕ → MiniArray ℕ vp.G`. -/
@[expose] def VarBitArrayRep (vp : VBAParams) (arr : ℕ → MiniArray ℕ vp.G) (mem : ℕ → ℕ) : Prop :=
  ∃ (locPagesOf : ℕ → ℕ → List ℕ) (activeGlob : Finset ℕ),
    (∀ sc < vbaNumSc vp, vp.G + nibblePref (arr sc) vp.G ≤ vp.frp.b / 2) ∧
    VBAFwdSpec vp arr locPagesOf mem ∧
    PoolInv vp.maxPages activeGlob (mem (vp.frp.base + 16 + 2 * vp.instIdx))
      (mem (vp.frp.base + 16 + 2 * vp.instIdx + 1)) (vbaGlobNext vp.toQuotaCtx mem) ∧
    (∀ fc < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob mem fc) ∧
    (∀ fc₁ < vp.numCubbies, ∀ fc₂ < vp.numCubbies, fc₁ ≠ fc₂ →
      ∀ lp₁ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c => (locPagesOf fc₁ c).toFinset),
      ∀ lp₂ ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion (fun c => (locPagesOf fc₂ c).toFinset),
        vbaPageGOff vp mem fc₁ lp₁ ≠ vbaPageGOff vp mem fc₂ lp₂) ∧
    #activeGlob = ∑ fc ∈ Finset.range vp.numCubbies,
      ∑ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b), (locPagesOf fc c).length

/-! ## Section 2: Heap-Frame Congruence and Zero-Initialization -/

/-- Sub-chunk index `fc * vbaScPerCubby vp + locSc` lies below `vbaNumSc vp`. -/
theorem vbaSc_lt_numSc {vp : VBAParams} {fc locSc : ℕ}
    (hfc : fc < vp.numCubbies) (hloc : locSc < vbaScPerCubby vp) :
    fc * vbaScPerCubby vp + locSc < vbaNumSc vp := by
  rw [vbaNumSc, Nat.mul_comm fc]
  exact Nat.mul_add_lt_mul_of_lt_of_lt hfc hloc

/-- Maximum size class `vbaCMax b` lies strictly below `2 ^ ell`. -/
theorem vbaCMax_lt_two_pow_ell {ell b : ℕ} (hell65 : 65 ≤ ell)
    (hb_pow : b ≤ 2 ^ ell / 64) : vbaCMax b < 2 ^ ell := by
  have h4 := (by decide : 4 ≤ 2 ^ 2).trans
    (Nat.pow_le_pow_right Nat.two_pos ((by decide : 2 ≤ 65).trans hell65))
  unfold vbaCMax
  omega

/-- Class-descriptor index `fc * (2 * vbaPLocal ell) + 1 + c` lies in `Aux1`. -/
theorem vbaAux1_cls_idx_lt {ell b fc numCubbies c : ℕ} (hell65 : 65 ≤ ell)
    (hb_pow : b ≤ 2 ^ ell / 64) (hfc : fc < numCubbies) (hc : c ≤ vbaCMax b) :
    fc * (2 * vbaPLocal ell) + 1 + c < numCubbies * (2 * vbaPLocal ell) := by
  have h1 := (hc.trans_lt (vbaCMax_lt_two_pow_ell hell65 hb_pow)).trans_le
    (Nat.pow_le_pow_right Nat.two_pos (by omega : ell ≤ 4 * ell))
  unfold vbaPLocal at *
  exact ((by omega : fc * (2 * 2 ^ (4 * ell)) + 1 + c < _).trans_eq
    (Nat.succ_mul fc _).symm).trans_le (Nat.mul_le_mul_right _ hfc)

/-- Local-page metadata index `fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp` lies in
`Aux1`. -/
theorem vbaAux1_meta_idx_lt {vp : VBAParams} {fc lp : ℕ}
    (hfc : fc < vp.numCubbies) (hlp : lp < vbaPLocal vp.ell) :
    fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp <
      vp.numCubbies * (2 * vbaPLocal vp.ell) := by
  have h1 : fc * (2 * vbaPLocal vp.ell) + vbaPLocal vp.ell + lp <
      (fc + 1) * (2 * vbaPLocal vp.ell) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact h1.trans_le (Nat.mul_le_mul_right _ hfc)

/-- Class offset `1 + c` lies strictly below `vbaPLocal vp.ell` for `c ≤ vbaCMax vp.frp.b`. -/
theorem vbaOneAddC_lt_pL {w : ℕ} {vp : VBAParams} (henv : VBAEnv w vp) {c : ℕ}
    (hcM : c ≤ vbaCMax vp.frp.b) : 1 + c < vbaPLocal vp.ell := by
  have h1 : 1 + c ≤ 2 ^ vp.ell :=
    Nat.add_comm 1 c ▸ Nat.succ_le_of_lt
      (hcM.trans_lt (vbaCMax_lt_two_pow_ell henv.ell_ge henv.b_le_pow_div))
  have hell := henv.ell_ge
  exact h1.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

private theorem vbaPageGOff_idx_lt {vp : VBAParams} {fc lp : ℕ}
    (hfc : fc < vp.numCubbies) (hlp : lp < vbaPLocal vp.ell) :
    fc * vbaPLocal vp.ell + lp < vp.numCubbies * vbaPLocal vp.ell := by
  rw [Nat.mul_comm fc]
  exact Nat.mul_add_lt_mul_of_lt_of_lt hfc hlp

/-- Any slot index `k % cap` occupies bit range `[sl * slabW, (sl + 1) * slabW) ⊆ [0, pageBits)`.
-/
theorem vbaSlabBit_le_pageBits {vp : VBAParams} {c k : ℕ}
    (hk : k % (vbaPageBits vp.ell / vbaSlabBits vp.ell c) <
      vbaPageBits vp.ell / vbaSlabBits vp.ell c) :
    (k % (vbaPageBits vp.ell / vbaSlabBits vp.ell c)) * vbaSlabBits vp.ell c +
        vbaSlabBits vp.ell c ≤ vbaPageBits vp.ell :=
  ((Nat.succ_mul _ (vbaSlabBits vp.ell c)).symm ▸
    (Nat.mul_le_mul_right _ hk).trans (Nat.div_mul_le_self _ _))

private theorem vbaSlabBits_le_w {w : ℕ} {vp : VBAParams} (henv : VBAEnv w vp) {c : ℕ}
    (hc : c ≤ vbaCMax vp.frp.b) : vbaSlabBits vp.ell c ≤ vp.frp.w := by
  have := And.intro henv.ell_ge
    (And.intro henv.ell_mul_lt_b (And.intro henv.ptrBits_lt_w henv.w_eq))
  unfold vbaSlabBits vbaCMax at *
  omega

/-- Bit-level congruence of `vbaReadPageSlice` over `[instIdx * maxPages * vbaPageBits ell,
(instIdx + 1) * maxPages * vbaPageBits ell)`. -/
theorem vbaReadPageSlice_congr {vp : VBAParams} {m₁ m₂ : ℕ → ℕ} (hw : 0 < vp.frp.w)
    (hmeta : ∀ p, vp.instIdx * vp.maxPages * vbaPageBits vp.ell ≤ p ∧
      p < (vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell →
      (m₂ (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w) =
        (m₁ (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w))
    {gOff bitOff len : ℕ} (hg : gOff < vp.maxPages) (hlen : len ≤ vp.frp.w)
    (hbit : bitOff + len ≤ vbaPageBits vp.ell) :
    vbaReadPageSlice vp m₂ (vp.instIdx * vp.maxPages + gOff) bitOff len =
      vbaReadPageSlice vp m₁ (vp.instIdx * vp.maxPages + gOff) bitOff len := by
  unfold vbaReadPageSlice
  have hbOff := (pageSliceBitOff_eq_mod hw (vbaPageBits vp.ell)
    (vp.instIdx * vp.maxPages + gOff) bitOff).symm ▸ Nat.mod_lt _ hw
  have hmul := pageSliceWordOff_mul_add_bitOff vp.frp.w (vbaPageBits vp.ell)
    (vp.instIdx * vp.maxPages + gOff) bitOff
  refine Nat.eq_of_testBit_eq fun t => ?_
  by_cases ht : t < len
  · have hlo := (Nat.mul_le_mul_right (vbaPageBits vp.ell)
        (Nat.le_add_right (vp.instIdx * vp.maxPages) gOff)).trans
      ((Nat.le_add_right _ bitOff).trans (Nat.le_add_right _ t))
    have hhi : (vp.instIdx * vp.maxPages + gOff) * vbaPageBits vp.ell + bitOff + t <
        (vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell := by
      have h2 := Nat.mul_le_mul_right (vbaPageBits vp.ell) ((Nat.add_le_add_left hg _).trans_eq
        (Nat.succ_mul vp.instIdx vp.maxPages).symm)
      simp only [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at h2 ⊢
      omega
    rw [testBit_readBitSlice hbOff hlen m₂ ht, testBit_readBitSlice hbOff hlen m₁ ht, hmul]
    exact hmeta _ ⟨hlo, hhi⟩
  · have hge := Nat.pow_le_pow_right Nat.two_pos (not_lt.mp ht)
    rw [Nat.testBit_lt_two_pow ((readBitSlice_lt ..).trans_le hge),
      Nat.testBit_lt_two_pow ((readBitSlice_lt ..).trans_le hge)]

private theorem congr_mem_fwd {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G} {m₁ m₂ : ℕ → ℕ}
    {locPagesOf : ℕ → ℕ → List ℕ} {ag : Finset ℕ} (henv : VBAEnv vp.frp.w vp)
    (hactG_lt : ∀ g ∈ ag, g < vp.maxPages)
    (hrp0 : ∀ sc < vbaNumSc vp, vbaScDir vp m₂ sc = vbaScDir vp m₁ sc)
    (hrp1 : ∀ i < vp.numCubbies * (2 * vbaPLocal vp.ell), vbaAux1 vp m₂ i = vbaAux1 vp m₁ i)
    (hrp2 : ∀ fc < vp.numCubbies, ∀ lp < vbaPLocal vp.ell,
      vbaPageGOff vp m₂ fc lp = vbaPageGOff vp m₁ fc lp)
    (hmeta : ∀ p, vp.instIdx * vp.maxPages * vbaPageBits vp.ell ≤ p ∧
      p < (vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell →
      (m₂ (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w) =
        (m₁ (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w))
    (hfwd : VBAFwdSpec vp arr locPagesOf m₁)
    (hcub : ∀ fc < vp.numCubbies, VBACubbySpec vp locPagesOf ag m₁ fc) :
    VBAFwdSpec vp arr locPagesOf m₂ := fun fc hfc locSc hloc =>
  hfwd.preserve_at hfc hloc rfl (hrp0 _ (vbaSc_lt_numSc hfc hloc)) fun hc_in k hk _ _ _ => by
    set c := vbaScDir vp m₁ (fc * vbaScPerCubby vp + locSc) % 2 ^ vp.ell
    have hcM := (Finset.mem_Icc.mp hc_in).2
    obtain ⟨_, _, hpoolL, _, hact_inG, _, hcls⟩ := hcub fc hfc
    obtain ⟨hcap_pos, _, _, _, _, hlen_c, _, _, _⟩ := hcls c hc_in
    set lp := (locPagesOf fc c).getD (k / (vbaPageBits vp.ell / vbaSlabBits vp.ell c)) 0
    have hlp_mem : lp ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
        (fun c => (locPagesOf fc c).toFinset) := Finset.mem_biUnion.mpr ⟨c, hc_in,
      List.mem_toFinset.mpr
        (List.getD_mem 0 (hlen_c.symm ▸ Nat.div_lt_add_sub_one_div hk hcap_pos))⟩
    refine ⟨?_, rfl, hrp2 fc hfc lp (hpoolL.mem_lt hlp_mem),
      vbaReadPageSlice_congr henv.w_pos hmeta (hactG_lt _ (hact_inG lp hlp_mem))
        (vbaSlabBits_le_w henv hcM) (vbaSlabBit_le_pageBits (Nat.mod_lt k hcap_pos))⟩
    rw [hrp1 _ (vbaAux1_cls_idx_lt henv.ell_ge henv.b_le_pow_div hfc hcM)]
    exact hk

private theorem congr_mem_cubby {vp : VBAParams} {m₁ m₂ : ℕ → ℕ} {locPagesOf : ℕ → ℕ → List ℕ}
    {ag : Finset ℕ} (henv : VBAEnv vp.frp.w vp) (hactG_lt : ∀ g ∈ ag, g < vp.maxPages)
    (hrp0 : ∀ sc < vbaNumSc vp, vbaScDir vp m₂ sc = vbaScDir vp m₁ sc)
    (hrp1 : ∀ i < vp.numCubbies * (2 * vbaPLocal vp.ell), vbaAux1 vp m₂ i = vbaAux1 vp m₁ i)
    (hrp2 : ∀ fc < vp.numCubbies, ∀ lp < vbaPLocal vp.ell,
      vbaPageGOff vp m₂ fc lp = vbaPageGOff vp m₁ fc lp)
    (hmeta : ∀ p, vp.instIdx * vp.maxPages * vbaPageBits vp.ell ≤ p ∧
      p < (vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell →
      (m₂ (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w) =
        (m₁ (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w))
    {fc : ℕ} (hfc : fc < vp.numCubbies) (hcub : VBACubbySpec vp locPagesOf ag m₁ fc) :
    VBACubbySpec vp locPagesOf ag m₂ fc := by
  obtain ⟨hhdr_lt, hmeta_lt, hpoolL, hdisjL, hact_inG, hinjG, hcls⟩ := hcub
  dsimp only [VBACubbySpec]
  rw [hrp1 _ (Nat.mul_lt_mul_of_pos_right hfc (Nat.mul_pos Nat.two_pos (Nat.two_pow_pos _)))]
  refine ⟨hhdr_lt, fun lp hlp => (hrp1 _ (vbaAux1_meta_idx_lt hfc hlp)).symm ▸ hmeta_lt lp hlp,
    hpoolL.congr_next fun lp hlp _ => congrArg (· / vbaPLocal vp.ell)
      (hrp1 _ (vbaAux1_meta_idx_lt hfc (hlp.trans_le hpoolL.bp_le))).symm,
    hdisjL, fun lp hlp => (hrp2 fc hfc lp (hpoolL.mem_lt hlp)).symm ▸ hact_inG lp hlp,
    fun lp₁ h1 lp₂ h2 heq => hinjG lp₁ h1 lp₂ h2
      (by rwa [hrp2 fc hfc lp₁ (hpoolL.mem_lt h1), hrp2 fc hfc lp₂ (hpoolL.mem_lt h2)] at heq),
    fun c hc => ?_⟩
  have hcM := (Finset.mem_Icc.mp hc).2
  obtain ⟨hcap_pos, hraw_lt, hcnt_lt, htail_lt, hnd, hlen, hcnt0, hch, hown⟩ := hcls c hc
  dsimp only [VBACubbyClsSpec]
  rw [hrp1 _ (vbaAux1_cls_idx_lt henv.ell_ge henv.b_le_pow_div hfc hcM)]
  refine ⟨hcap_pos, hraw_lt, hcnt_lt, htail_lt, hnd, hlen, hcnt0,
    ClassPageChain.congr_prev (fun lp hlp => congrArg (· % vbaPLocal vp.ell)
      (hrp1 _ (vbaAux1_meta_idx_lt hfc (hpoolL.mem_lt (Finset.mem_biUnion.mpr
        ⟨c, hc, List.mem_toFinset.mpr hlp⟩)))).symm) hch, fun k hk => ?_⟩
  set cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
  set lp := (locPagesOf fc c).getD (k / cap) 0
  have hlp_mem : lp ∈ (Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion
      (fun c => (locPagesOf fc c).toFinset) := Finset.mem_biUnion.mpr ⟨c, hc,
    List.mem_toFinset.mpr
      (List.getD_mem 0 (hlen.symm ▸ Nat.div_lt_add_sub_one_div hk hcap_pos))⟩
  obtain ⟨hown_lt, hsc_eq⟩ := hown k hk
  rw [hrp2 fc hfc lp (hpoolL.mem_lt hlp_mem), vbaReadPageSlice_congr henv.w_pos hmeta
    (hactG_lt _ (hact_inG lp hlp_mem)) (vbaSlabBits_le_w henv hcM)
    (vbaSlabBit_le_pageBits (Nat.mod_lt k hcap_pos)), hrp0 _ (vbaSc_lt_numSc hfc hown_lt)]
  exact ⟨hown_lt, hsc_eq⟩

/-- **Cross-instance heap-frame congruence (`VarBitArrayRep.congr_mem`)**: `VarBitArrayRep vp arr`
depends only on header words, `AuxRegion`s, and `vp`'s `[instIdx * maxPages, ...)` metadata. -/
theorem VarBitArrayRep.congr_mem {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G}
    {m₁ m₂ : ℕ → ℕ} (henv : VBAEnv vp.frp.w vp) (hrep : VarBitArrayRep vp arr m₁)
    (hhdr : m₂ (vp.frp.base + 16 + 2 * vp.instIdx) = m₁ (vp.frp.base + 16 + 2 * vp.instIdx) ∧
      m₂ (vp.frp.base + 16 + 2 * vp.instIdx + 1) = m₁ (vp.frp.base + 16 + 2 * vp.instIdx + 1))
    (haux : ∀ a, vp.frp.base + vp.offAux ≤ a ∧ a < vp.frp.base + vp.offAux + 3 * vp.regWords →
      m₂ a = m₁ a)
    (hmeta : ∀ p, vp.instIdx * vp.maxPages * vbaPageBits vp.ell ≤ p ∧
      p < (vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell →
      (m₂ (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w) =
        (m₁ (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w)) :
    VarBitArrayRep vp arr m₂ := by
  have hw := henv.w_pos
  have hrp0 : ∀ sc < vbaNumSc vp, vbaScDir vp m₂ sc = vbaScDir vp m₁ sc := fun _ hsc =>
    have := henv.w_eq ▸ henv.dir_le_reg
    readPacked_congr hw (fun _ _ => haux _ ⟨by omega, by omega⟩) hsc
  have hrp1 : ∀ idx < vp.numCubbies * (2 * vbaPLocal vp.ell), vbaAux1 vp m₂ idx =
      vbaAux1 vp m₁ idx := fun _ hidx =>
    have := henv.w_eq ▸ henv.aux1_le_reg
    readPacked_congr hw (fun _ _ => haux _ ⟨by omega, by omega⟩) hidx
  have hrp2 : ∀ fc < vp.numCubbies, ∀ lp < vbaPLocal vp.ell, vbaPageGOff vp m₂ fc lp =
      vbaPageGOff vp m₁ fc lp := fun _ hfc _ hlp =>
    have := henv.w_eq ▸ henv.pgoff_le_reg
    readPacked_congr hw (fun _ _ => haux _ ⟨by omega, by omega⟩) (vbaPageGOff_idx_lt hfc hlp)
  obtain ⟨locPagesOf, activeGlob, hsz, hfwd, hpoolG, hcub, hdisjG, hcardG⟩ := hrep
  have hptr_s := henv.sixtyFour_mul_b_le_two_pow_ell.trans
    (Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)))
  refine ⟨locPagesOf, activeGlob, hsz, congr_mem_fwd henv (fun _ hg => hpoolG.mem_lt hg) hrp0 hrp1
    hrp2 hmeta hfwd hcub, hhdr.1 ▸ hhdr.2 ▸ hpoolG.congr_next (fun g hg _ => (vbaReadPageSlice_congr
      hw hmeta (hg.trans_le hpoolG.bp_le) henv.ptrBits_lt_w.le (by rwa [zero_add])).symm),
    fun fc hfc => congr_mem_cubby henv (fun _ hg => hpoolG.mem_lt hg) hrp0 hrp1 hrp2 hmeta hfc
      (hcub fc hfc), fun fc₁ h1 fc₂ h2 hn l₁ hl₁ l₂ hl₂ => (hrp2 fc₁ h1 l₁ ((hcub fc₁ h1
        ).2.2.1.mem_lt hl₁)).symm ▸ (hrp2 fc₂ h2 l₂ ((hcub fc₂ h2).2.2.1.mem_lt hl₂)).symm ▸
        hdisjG fc₁ h1 fc₂ h2 hn l₁ hl₁ l₂ hl₂, hcardG⟩

private theorem vbaAux_readPacked_zero {vp : VBAParams} {mem : ℕ → ℕ}
    (hw : 0 < vp.frp.w) (haux0 : ∀ a, vp.frp.base + vp.offAux ≤ a ∧
      a < vp.frp.base + vp.offAux + 3 * vp.regWords → mem a = 0)
    {off N b idx : ℕ} (hpw : packedWords N b vp.frp.w ≤ vp.regWords) (hoff : off ≤ 2)
    (hidx : idx < N) :
    readPacked (vp.frp.base + vp.offAux + off * vp.regWords) b vp.frp.w mem idx = 0 :=
  have hwOff_lt := (wordOffset_add_one_lt_packedWords hw hidx).trans_le hpw
  have hle3 : off * vp.regWords + vp.regWords ≤ 3 * vp.regWords :=
    (by ring : off * vp.regWords + vp.regWords = (off + 1) * vp.regWords) ▸
      Nat.mul_le_mul_right _ (by omega)
  readPacked_zero (haux0 _ ⟨by omega, by omega⟩) (haux0 _ ⟨by omega, by omega⟩)

/-- **Zero-initialization theorem for `VarBitArrayRep`**: on zeroed header and `AuxRegion` words,
`VarBitArrayRep vp (fun _ => MiniArray.init 0) mem` holds immediately. -/
theorem vbaRep_of_zero {vp : VBAParams} {mem : ℕ → ℕ}
    (henv : VBAEnv vp.frp.w vp)
    (hhdr0 : mem (vp.frp.base + 16 + 2 * vp.instIdx) = 0 ∧
      mem (vp.frp.base + 16 + 2 * vp.instIdx + 1) = 0)
    (haux0 : ∀ a, vp.frp.base + vp.offAux ≤ a ∧ a < vp.frp.base + vp.offAux + 3 * vp.regWords →
      mem a = 0) :
    VarBitArrayRep vp (fun _ => MiniArray.init 0) mem := by
  have hw := henv.w_pos
  have hr0 := henv.w_eq ▸ henv.dir_le_reg
  have hr1 := henv.w_eq ▸ henv.aux1_le_reg
  have hemp_loc :
      ((Finset.Icc 1 (vbaCMax vp.frp.b)).biUnion fun _ => ([] : List ℕ).toFinset) = ∅ := by
    ext x
    simp only [Finset.mem_biUnion, List.toFinset_nil, Finset.notMem_empty, and_false, exists_false]
  refine ⟨fun _ _ => [], ∅, fun _ _ => ?_, fun fc hfc locSc hloc => ?_,
    hhdr0.1 ▸ hhdr0.2 ▸ PoolInv.empty vp.maxPages _, fun fc hfc => ?_,
    fun _ _ _ _ _ _ h => (Finset.notMem_empty _ (hemp_loc ▸ h)).elim,
    by simp only [Finset.card_empty, List.length_nil, Finset.sum_const_zero]⟩
  · rw [nibblePref_init_zero, Nat.add_zero]
    exact henv.G_le_half_b
  · have h0 := Nat.zero_mul vp.regWords ▸ Nat.add_zero (vp.frp.base + vp.offAux) ▸
      vbaAux_readPacked_zero hw haux0 hr0 (off := 0) (by decide) (vbaSc_lt_numSc hfc hloc)
    dsimp only
    rw [show vbaScDir vp mem (fc * vbaScPerCubby vp + locSc) = 0 from h0, Nat.zero_mod]
    exact ⟨Nat.two_pow_pos _, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun h => (h rfl).elim⟩
  · have hhdr_fc := one_mul vp.regWords ▸ vbaAux_readPacked_zero hw haux0 hr1 (off := 1)
      (by decide) (Nat.mul_lt_mul_of_pos_right hfc (Nat.mul_pos Nat.two_pos (Nat.two_pow_pos _)))
    dsimp only [VBACubbySpec]
    rw [show vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell)) = 0 from hhdr_fc, hemp_loc,
      Nat.zero_mod, Nat.zero_div]
    have h0 (lp : ℕ) (hlp : lp < vbaPLocal vp.ell) := one_mul vp.regWords ▸
      vbaAux_readPacked_zero hw haux0 hr1 (off := 1) (by decide) (vbaAux1_meta_idx_lt hfc hlp)
    refine ⟨Nat.two_pow_pos _, fun lp hlp => lt_of_eq_of_lt (h0 lp hlp) (Nat.two_pow_pos _),
      PoolInv.empty _ _, fun _ _ _ _ _ => Finset.disjoint_empty_left _,
      fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim,
      fun c hc => ?_⟩
    have hc_le := (Finset.mem_Icc.mp hc).2
    have h := one_mul vp.regWords ▸ vbaAux_readPacked_zero hw haux0 hr1 (off := 1)
      (by decide) (vbaAux1_cls_idx_lt henv.ell_ge henv.b_le_pow_div hfc hc_le)
    dsimp only [VBACubbyClsSpec]
    rw [show vbaAux1 vp mem _ = 0 from h, Nat.zero_mod, Nat.zero_div]
    have hcap_pos : 0 < vbaPageBits vp.ell / vbaSlabBits vp.ell c := Nat.div_pos
      ((vbaSlabBits_lt_two_pow_ell henv.ell_ge henv.b_le_pow_div hc_le).le.trans
        (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      (Nat.add_pos_right _ (Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide : 0 < 65)
        henv.ell_ge)))
    exact ⟨hcap_pos, Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _, List.nodup_nil,
      (Nat.div_eq_of_lt (by omega)).symm, fun _ => rfl, trivial,
      fun _ hk => (Nat.not_lt_zero _ hk).elim⟩

/-! ## Section 3: `O(1)` Word-RAM Read Subroutines and Certificates -/

/-- `O(1)` Word-RAM subroutine reading `(delimWord, dataWord)` of sub-chunk `d.2` from `d.1`. -/
def vbaReadSubChunkWordsGenProg (d : VBAParams × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let vp := d.1
  let sc := d.2
  let b8 ← pure (8 * vp.ell)
  if b8 < vp.frp.w then
    let scPerC ← pure ((1 <<< (6 * vp.ell)) / vp.G)
    let numSc ← pure (vp.numCubbies * scPerC)
    if sc < numSc then
      let h ← readPackedGenProg (((vp.frp.base, vp.offAux), (b8, vp.frp.w)), sc)
      let c ← pure (h &&& ((1 <<< vp.ell) - 1))
      if c = 0 then
        if vp.G < vp.frp.w then pure ((1 <<< vp.G) - 1, 0) else pure (0, 0)
      else if c ≤ vp.frp.b / 16 + 1 then
        let sPage ← pure (1 <<< (3 * vp.ell))
        let pLocal ← pure (1 <<< (4 * vp.ell))
        let locP ← pure ((h >>> vp.ell) &&& (pLocal - 1))
        let slotInP ← pure ((h >>> (5 * vp.ell)) &&& (sPage - 1))
        if 0 < scPerC then
          let fc ← pure (sc / scPerC)
          if fc < vp.numCubbies then
            let gOff ← readPackedGenProg
              (((vp.frp.base, vp.offAux + 2 * vp.regWords), (64 * vp.frp.b, vp.frp.w)),
                fc * pLocal + locP)
            if gOff < vp.maxPages then
              let slabW ← pure (40 * c + 6 * vp.ell)
              let bitOff ← pure (slotInP * slabW)
              if bitOff + slabW ≤ sPage then
                let slab ← readPageSliceGenProg
                  ⟨vp.frp.base + vp.offMeta, vp.frp.w, sPage,
                    vp.instIdx * vp.maxPages + gOff, bitOff, slabW⟩
                pure (slab &&& ((1 <<< (8 * c)) - 1), (slab >>> (8 * c)) &&& ((1 <<< (32 * c)) - 1))
              else pure (0, 0)
            else pure (0, 0)
          else pure (0, 0)
        else pure (0, 0)
      else pure (0, 0)
    else pure (0, 0)
  else pure (0, 0)

/-- Page-slice end bit offset `slotInP * (40 * c + 6 * ell) + (40 * c + 6 * ell)` fits in `w`
bits whenever `slotInP < vbaPageBits ell` and `2 ^ (6 * ell) < 2 ^ w`. -/
theorem vbaSlotInP_mul_le {ell b w c slotInP : ℕ} (hell65 : 65 ≤ ell)
    (hb_pow : b ≤ 2 ^ ell / 64) (h6ell_w : 2 ^ (6 * ell) < 2 ^ w) (hc : c ≤ vbaCMax b)
    (hsl : slotInP < vbaPageBits ell) :
    slotInP * (40 * c + 6 * ell) + (40 * c + 6 * ell) < 2 ^ w :=
  have hslab_lt := vbaSlabBits_lt_two_pow_ell hell65 hb_pow hc
  have h2 := (Nat.pow_add 2 (3 * ell) ell).symm.trans_le
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 3 * ell + ell ≤ 6 * ell))
  ((Nat.succ_mul ..).symm.trans_le (Nat.mul_le_mul hsl hslab_lt.le)).trans_lt
    (h2.trans_lt h6ell_w)

private theorem pageSlicePre_vbaRead {w : ℕ} {vp : VBAParams} {s s' : Memory.State}
    (hpre : VBAPre w vp s) (hfr_le : s.frontier ≤ s'.frontier) {gOff bitOff width : ℕ}
    (hg : gOff < vp.maxPages) (hb : bitOff ≤ vbaPageBits vp.ell) (hwi : width ≤ vp.frp.w) :
    PageSlicePre w ⟨vp.frp.base + vp.offMeta, vp.frp.w, vbaPageBits vp.ell,
      vp.instIdx * vp.maxPages + gOff, bitOff, width⟩ s' := by
  obtain ⟨henv, _, _, haM⟩ := hpre
  have hwo := pageSliceWordOff_page_le (henv.w_eq ▸ henv.w_pos) (instIdx := vp.instIdx) hg hb
  have hEq := henv.w_eq
  subst hEq
  have hfitM := henv.fits_meta
  refine ⟨rfl, henv.two_le_w, hwi, by wram_omega, ?_⟩
  dsimp only
  omega

private theorem vbaReadWords_gIdx_lt_w {w : ℕ} {vp : VBAParams} (henv : VBAEnv w vp)
    {fc lp : ℕ} (hfc : fc < vp.numCubbies) (hlp : lp < vbaPLocal vp.ell) :
    fc * vbaPLocal vp.ell + lp < 2 ^ vp.frp.w :=
  henv.w_eq ▸ (vbaPageGOff_idx_lt hfc hlp).trans ((Nat.mul_le_mul_left vp.numCubbies
    (Nat.pow_le_pow_right Nat.two_pos (by omega : 4 * vp.ell ≤ 6 * vp.ell))).trans_lt
    ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self vp.numCubbies) (Nat.two_pow_pos _)).trans
      henv.cubby_mul_lt_w))

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`vbaReadSubChunkWordsGenProg`. -/
theorem realizesBounded_vbaReadSubChunkWordsGen :
    RealizesBounded .exact vbaReadSubChunkWordsGenProg
      (appendWords vbaParamsWords wordWords) (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => VBAPre w d.1 s) (fun _ _ => 0) := by
  unfold vbaReadSubChunkWordsGenProg
  realize [realizesBounded_readPackedGen, realizesBounded_readPageSliceGen]
  all_goals
    rcases d with ⟨vp, sc⟩
    dsimp only at *
    have hwEq := h.1.w_eq
    subst hwEq
    have henv := h.1
    have hw := henv.w_pos
    have hw_lt := Nat.lt_two_pow_self (n := vp.frp.w)
    obtain ⟨h6ell, hpg, hpl, hnc, him, hfm⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
      ⟨henv.sixEll_lt_two_pow_w, henv.pageBits_lt_two_pow_w, henv.pLocal_lt_two_pow_w,
        henv.numCubbies_lt_two_pow_w, henv.instMaxPages_le_two_pow_w, henv.fits_meta⟩
    have hvns_lt : vbaNumSc vp < 2 ^ vp.frp.w := vbaNumSc_lt_two_pow_w henv.cubby_mul_lt_w
    have hzM := Nat.zero_le (((vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell) / vp.frp.w)
    have ⟨_, _, _, _⟩ := id h
    have ⟨_, h1, h2, h3, _, h4, h5, _, _, _, _, h6, _, hpgoff, h7, _⟩ := id henv
    unfold vbaPtrBits at hpgoff
    unfold vbaPageBits at hpg
    simp only [Nat.one_shiftLeft] at *
    try
      have hsc_lt : sc < vbaNumSc vp := by
        dsimp only [vbaNumSc, vbaScPerCubby]
        omega
    try have hfc_lt : sc / (2 ^ (6 * vp.ell) / vp.G) < vp.numCubbies :=
      Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hsc_lt)
    have ⟨h8e, h64b⟩ : 8 * vp.ell ≤ vp.frp.w ∧ 64 * vp.frp.b ≤ vp.frp.w := ⟨by omega, by omega⟩
  all_goals first
    | exact hvns_lt
    | exact ⟨vbaNumSc vp, trivial, hw, h8e, hsc_lt, henv.fits_aux.of_le (by omega)⟩
    | exact ⟨vp.numCubbies * vbaPLocal vp.ell, trivial, hw, h64b,
        vbaPageGOff_idx_lt hfc_lt (Nat.and_two_pow_sub_one_lt _ _),
        henv.fits_aux.of_le (by omega)⟩
    | exact vbaReadWords_gIdx_lt_w henv hfc_lt (Nat.and_two_pow_sub_one_lt _ _)
    | exact (Nat.add_lt_add_left ‹_› _).trans_le ((Nat.succ_mul ..) ▸ him)
    | (refine pageSlicePre_vbaRead h ?_ ?_ ?_ ?_
       · iterate 2 refine le_trans ?_ (Memory.frontier_le_clientState (w := 0) _ _)
         exact le_rfl
       · omega
       · unfold vbaPageBits
         omega
       · omega)
    | exact Nat.one_le_two_pow
    | exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    | (simp only [Fits]
       exact vbaSlotInP_mul_le henv.ell_ge henv.b_le_pow_div henv.sixEll_lt_two_pow_w
         (by
           unfold vbaCMax
           omega)
         (Nat.and_two_pow_sub_one_lt _ _))
    | (simp only [Fits]
       exact (Nat.le_add_right _ _).trans_lt
         (vbaSlotInP_mul_le henv.ell_ge henv.b_le_pow_div henv.sixEll_lt_two_pow_w
           (by
             unfold vbaCMax
             omega)
           (Nat.and_two_pow_sub_one_lt _ _)))
    | (simp only [Fits] at *
       omega)

private theorem vbaReadSliceTail_ft {w : ℕ} {vp : VBAParams} {s : Memory.State}
    (hpre : VBAPre w vp s) {fc locP bitOff c : ℕ} (hfc : fc < vp.numCubbies)
    (hlp : locP < vbaPLocal vp.ell) (hgOff : vbaPageGOff vp s.mem fc locP < vp.maxPages)
    (hbit : bitOff + vbaSlabBits vp.ell c ≤ vbaPageBits vp.ell) (hcM : c ≤ vbaCMax vp.frp.b) :
    let slab := vbaReadPageSlice vp s.mem (vp.instIdx * vp.maxPages + vbaPageGOff vp s.mem fc locP)
      bitOff (vbaSlabBits vp.ell c)
    Memory.FramedTriple vp.frp.w s (do
        let gOff ← readPackedGenProg (((vp.frp.base, vp.offAux + 2 * vp.regWords),
            (64 * vp.frp.b, vp.frp.w)), fc * vbaPLocal vp.ell + locP)
        if gOff < vp.maxPages then
          if bitOff + vbaSlabBits vp.ell c ≤ vbaPageBits vp.ell then
            let slab ← readPageSliceGenProg ⟨vp.frp.base + vp.offMeta, vp.frp.w,
              vbaPageBits vp.ell, vp.instIdx * vp.maxPages + gOff, bitOff, vbaSlabBits vp.ell c⟩
            pure (slab &&& ((1 <<< (8 * c)) - 1), (slab >>> (8 * c)) &&& ((1 <<< (32 * c)) - 1))
          else pure (0, 0) else pure (0, 0))
      4 ∅ fun res t => t = s ∧ res = (slab % 2 ^ (8 * c), (slab / 2 ^ (8 * c)) % 2 ^ (32 * c)) := by
  obtain ⟨henv, _, haA, haM⟩ := hpre
  have hr2 : packedWords (vp.numCubbies * vbaPLocal vp.ell) (64 * vp.frp.b) vp.frp.w ≤
      vp.regWords := henv.w_eq ▸ henv.pgoff_le_reg
  have hsl_w := vbaSlabBits_le_w henv hcM
  have hwo := pageSliceWordOff_page_le henv.w_pos (instIdx := vp.instIdx) hgOff
    (Nat.le_trans (Nat.le_add_right _ _) hbit)
  rw [← henv.w_eq] at haM
  refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen (s := s) (base := vp.frp.base)
    (offset := vp.offAux + 2 * vp.regWords) (N := vp.numCubbies * vbaPLocal vp.ell)
    (k := 64 * vp.frp.b) henv.w_pos (vbaPageGOff_idx_lt hfc hlp) (by omega))
    (Set.empty_subset _) (c₂ := 2) ?_
  simp only [show readPacked (vp.frp.base + (vp.offAux + 2 * vp.regWords)) (64 * vp.frp.b)
    vp.frp.w s.mem (fc * vbaPLocal vp.ell + locP) = vbaPageGOff vp s.mem fc locP from congrArg
      (fun b => readPacked b (64 * vp.frp.b) vp.frp.w s.mem _) (Nat.add_assoc ..).symm,
    hgOff, hbit, ↓reduceIte]
  refine Memory.FramedTriple.call_eq ((framedTriple_readPageSliceGen (s := s) rfl
    (by
      dsimp only
      omega)).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 0) ?_
  framed_triple
  simp only [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact ⟨trivial, trivial⟩

/-- **Read-only `Memory.FramedTriple` specification of `vbaReadSubChunkWordsGenProg`**: returns
`(packDelim4 (arr sc), packData4 (arr sc))` in at most `6` memory ops with frame `∅`. -/
theorem framedTriple_vbaReadSubChunkWordsGen {w : ℕ} {vp : VBAParams} {s : Memory.State}
    (hpre : VBAPre w vp s) {arr : ℕ → MiniArray ℕ vp.G}
    (hrep : VarBitArrayRep vp arr s.mem) {sc : ℕ} (hsc : sc < vbaNumSc vp) :
    Memory.FramedTriple w s (vbaReadSubChunkWordsGenProg (vp, sc)) 6 ∅ fun res t =>
      t = s ∧ res = (packDelim4 (arr sc), packData4 (arr sc)) := by
  obtain ⟨henv, _, haA, _⟩ := id hpre
  have hr0 := henv.w_eq ▸ henv.dir_le_reg
  have hb8_lt : 8 * vp.ell < vp.frp.w := (Nat.mul_le_mul_right vp.ell (by decide : 8 ≤ 64)).trans_lt
    (henv.ell_mul_lt_b.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans_lt (henv.w_eq ▸
      henv.ptrBits_lt_w)))
  rw [← henv.w_eq]
  unfold vbaReadSubChunkWordsGenProg
  dsimp only
  simp only [pure_bind, hb8_lt, Nat.one_shiftLeft, show vp.numCubbies * (2 ^ (6 * vp.ell) / vp.G) =
    vbaNumSc vp from rfl, hsc, ↓reduceIte]
  refine Memory.FramedTriple.call_eq (framedTriple_readPackedGen (s := s) (base := vp.frp.base)
    (offset := vp.offAux) (N := vbaNumSc vp) (k := 8 * vp.ell) henv.w_pos hsc (by omega))
    (Set.empty_subset _) (c₂ := 4) ?_
  simp only [show readPacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w s.mem sc =
    vbaScDir vp s.mem sc from rfl, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨locPagesOf, _, _, hfwd, hpoolG, hcub, _, _⟩ := hrep
  have hscPerC := henv.scPerCubby_pos
  have hfc_lt := Nat.div_lt_of_lt_mul (Nat.mul_comm vp.numCubbies (vbaScPerCubby vp) ▸
    (show sc < vp.numCubbies * vbaScPerCubby vp from hsc))
  obtain ⟨_, hc0_iff, _, hcne⟩ := hfwd _ hfc_lt (sc % vbaScPerCubby vp) (Nat.mod_lt sc hscPerC)
  dsimp only at hc0_iff hcne
  rw [Nat.mul_comm (sc / vbaScPerCubby vp), Nat.div_add_mod] at hc0_iff hcne
  by_cases hc0 : vbaScDir vp s.mem sc % 2 ^ vp.ell = 0
  · have hG_lt := ((henv.G_le_half_b.trans (Nat.div_le_self _ _)).trans (Nat.le_mul_of_pos_left _
      (by decide : 0 < 64))).trans_lt (henv.w_eq ▸ henv.ptrBits_lt_w)
    simp only [hc0, hG_lt, ↓reduceIte]
    framed_triple
    exact ⟨rfl, Prod.ext ((hc0_iff.mp hc0) ▸ packDelim4_init_zero vp.G).symm
      ((hc0_iff.mp hc0) ▸ packData4_init_zero vp.G).symm⟩
  · obtain ⟨hc1, hcM, _, k, hk_lt, hlp_eq, hsl_eq, _, hdel, hdat, _⟩ := hcne hc0
    set c := vbaScDir vp s.mem sc % 2 ^ vp.ell
    have hc_in := Finset.mem_Icc.mpr ⟨hc1, hcM⟩
    have hcls := (hcub (sc / vbaScPerCubby vp) hfc_lt).2.2.2.2.2.2 c hc_in
    have hlp_mem := (Finset.mem_biUnion (t := fun c =>
        (locPagesOf (sc / vbaScPerCubby vp) c).toFinset)).mpr ⟨c, hc_in, List.mem_toFinset.mpr
      (List.getD_mem 0 (hcls.2.2.2.2.2.1.symm ▸ Nat.div_lt_add_sub_one_div hk_lt hcls.1))⟩
    rw [← hlp_eq] at hlp_mem
    dsimp only [vbaScPerCubby] at hscPerC hfc_lt
    simp only [hc0, show c ≤ vp.frp.b / 16 + 1 from hcM, Nat.shiftRight_eq_div_pow,
      hscPerC, hfc_lt, ↓reduceIte]
    have htail := vbaReadSliceTail_ft hpre hfc_lt ((hcub _ hfc_lt).2.2.1.mem_lt hlp_mem)
      (hpoolG.mem_lt ((hcub _ hfc_lt).2.2.2.2.1 _ hlp_mem))
      (hsl_eq ▸ vbaSlabBit_le_pageBits (Nat.mod_lt k hcls.1)) hcM
    dsimp only [vbaPLocal, vbaSlabBits, vbaPageBits] at htail
    simp only [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod] at htail
    exact htail.mono le_rfl fun _ _ ⟨ht, hres⟩ => ⟨ht, hres.trans (Prod.ext hdel hdat)⟩

/-- `O(1)` Word-RAM subroutine reading entry `d.2` (`idx < vbaNumSc vp * vp.G`) from `d.1`. -/
def vbaReadGenProg (d : VBAParams × ℕ) : Memory.Prog ℕ := do
  let vp := d.1
  if 0 < vp.G then
    let words ← vbaReadSubChunkWordsGenProg (vp, d.2 / vp.G)
    readSubChunkGenProg ⟨vp.frp, words.1, words.2, d.2 % vp.G⟩
  else pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for `vbaReadGenProg`. -/
theorem realizesBounded_vbaReadGen :
    RealizesBounded .exact vbaReadGenProg
      (appendWords vbaParamsWords wordWords) wordWords
      (fun w d s => VBAPre w d.1 s) (fun _ _ => 0) := by
  unfold vbaReadGenProg
  realize [realizesBounded_vbaReadSubChunkWordsGen, realizesBounded_readSubChunkGen]
  all_goals
    rcases d with ⟨vp, idx⟩
    dsimp only at *
    have hEq := h.1.w_eq
    subst hEq
    have hv_frp := h.2.1
    have hw_lt := Nat.lt_two_pow_self (n := vp.frp.w)
    have hG_lt : vp.G < vp.frp.w :=
      ((h.1.G_le_half_b.trans (Nat.div_le_self _ _)).trans
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))).trans_lt h.1.ptrBits_lt_w
    simp only [Fits] at *
  all_goals first
    | exact h
    | (refine hv_frp.mono ?_
       iterate 5 try refine le_trans ?_ (Memory.frontier_le_clientState (w := 0) _ _)
       exact le_rfl)
    | omega

/-- **Read-only `Memory.FramedTriple` specification of `vbaReadGenProg`**: reads
`(arr (idx / vp.G)).read ⟨idx % vp.G, _⟩` in at most `10` memory ops with frame `∅`. -/
theorem framedTriple_vbaReadGen {w : ℕ} {vp : VBAParams} {s : Memory.State}
    (hpre : VBAPre w vp s) (hfr_rep : FRTablesRep vp.frp s.mem)
    {arr : ℕ → MiniArray ℕ vp.G} (hrep : VarBitArrayRep vp arr s.mem)
    {idx : ℕ} (hidx : idx < vbaNumSc vp * vp.G) :
    Memory.FramedTriple w s (vbaReadGenProg (vp, idx)) 10 ∅ fun res t =>
      t = s ∧ res = (arr (idx / vp.G)).read ⟨idx % vp.G,
        Nat.mod_lt _ ((by decide : 0 < 2).trans_le hpre.1.G_ge)⟩ := by
  have ⟨henv, hv_frp, _, _⟩ := hpre
  have hG_pos : 0 < vp.G := (by decide : 0 < 2).trans_le henv.G_ge
  have hsc_lt : idx / vp.G < vbaNumSc vp := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ⟨_, _, hsz, _, _, _, _, _⟩ := id hrep
  have hft_r := framedTriple_readSubChunkGen hv_frp hfr_rep (arr (idx / vp.G))
    ((hsz _ hsc_lt).trans (Nat.div_le_self _ _)) ⟨idx % vp.G, Nat.mod_lt idx hG_pos⟩
  have hEq := henv.w_eq
  subst hEq
  unfold vbaReadGenProg
  dsimp only
  simp only [hG_pos, ↓reduceIte]
  exact Memory.FramedTriple.call_eq ((framedTriple_vbaReadSubChunkWordsGen hpre hrep hsc_lt).mono
    le_rfl fun _ _ h => ⟨h.2, h.1⟩) (Set.empty_subset _) (c₂ := 4) (by simpa only using hft_r)

/-- Pure `FRQuerySpec` corollary of `framedTriple_vbaReadGen`. -/
theorem vbaReadGenProg_spec {w : ℕ} {vp : VBAParams} {s : Memory.State}
    (hpre : VBAPre w vp s) (hfr_rep : FRTablesRep vp.frp s.mem)
    {arr : ℕ → MiniArray ℕ vp.G} (hrep : VarBitArrayRep vp arr s.mem)
    {idx : ℕ} (hidx : idx < vbaNumSc vp * vp.G) :
    FRQuerySpec w s (vbaReadGenProg (vp, idx)) ((arr (idx / vp.G)).read ⟨idx % vp.G,
      Nat.mod_lt _ ((by decide : 0 < 2).trans_le hpre.1.G_ge)⟩) :=
  let hft := framedTriple_vbaReadGen hpre hfr_rep hrep hidx
  ⟨hft.validHistory, (clientResult_width w _ _).symm.trans hft.post.2,
    (clientState_width w _ _).symm.trans hft.post.1⟩

/-! ## Section 4: Capacity and Owner-Injectivity Bounds -/

/-- Cubby-local sub-chunk owner index stored in the top `6 * ell` bits of slab `(c, k)` in
cubby `fc`. -/
@[expose] def vbaOwnerOf (vp : VBAParams) (mem : ℕ → ℕ) (locPagesOf : ℕ → ℕ → List ℕ)
    (fc : ℕ) (p : (_ : ℕ) × ℕ) : ℕ :=
  let slabW := vbaSlabBits vp.ell p.1
  let cap := vbaPageBits vp.ell / slabW
  vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages +
      vbaPageGOff vp mem fc ((locPagesOf fc p.1).getD (p.2 / cap) 0))
    ((p.2 % cap) * slabW) slabW / 2 ^ (40 * p.1)

/-- The low two fields `c + lp * 2 ^ ell` of a packed `scDir` entry fit in `5 * ell` bits. -/
theorem vbaScDir_low_lt {ell c lp : ℕ} (hc : c < 2 ^ ell) (hlp : lp < vbaPLocal ell) :
    c + lp * 2 ^ ell < 2 ^ (5 * ell) := by
  rw [Nat.mul_comm lp, show 5 * ell = ell + 4 * ell by omega]
  exact Nat.add_two_pow_mul_lt hc hlp

/-- Euclidean unpacking of a packed `scDir` entry `c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)`. -/
theorem vbaScDir_unpack_eq {ell c lp sl : ℕ} (hc : c < 2 ^ ell) (hlp : lp < vbaPLocal ell) :
    (c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)) / 2 ^ ell % vbaPLocal ell = lp ∧
      (c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)) / 2 ^ (5 * ell) = sl := by
  have hrew : c + lp * 2 ^ ell + sl * 2 ^ (5 * ell) = c + (lp + sl * vbaPLocal ell) * 2 ^ ell := by
    unfold vbaPLocal
    rw [show 5 * ell = ell + 4 * ell by omega, Nat.pow_add]
    ring
  have hq1 : (c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)) / 2 ^ ell = lp + sl * vbaPLocal ell := by
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, zero_add]
  have hlt5 : c + lp * 2 ^ ell < 2 ^ (5 * ell) := vbaScDir_low_lt hc hlp
  exact ⟨hq1.symm ▸ (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlp]),
    by rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt5, zero_add]⟩

/-- Shared slab-owner decode and injectivity lemma inside cubby `fc`. -/
theorem vbaOwnerFn_inj_and_mod {vp : VBAParams} {mem : ℕ → ℕ}
    {locPagesOf : ℕ → ℕ → List ℕ} {fc : ℕ}
    (hcMax_lt_ell : vbaCMax vp.frp.b < 2 ^ vp.ell)
    (hactL_lt : ∀ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b), ∀ lp ∈ locPagesOf fc c,
      lp < vbaPLocal vp.ell)
    (hcls_sub : ∀ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      let cnt := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)
      let slabW := vbaSlabBits vp.ell c
      let cap := vbaPageBits vp.ell / slabW
      0 < cap ∧ (locPagesOf fc c).Nodup ∧ (locPagesOf fc c).length = (cnt + cap - 1) / cap ∧
      ∀ k < cnt,
        let lp := (locPagesOf fc c).getD (k / cap) 0
        let ownerLoc := vbaReadPageSlice vp mem
          (vp.instIdx * vp.maxPages + vbaPageGOff vp mem fc lp)
          ((k % cap) * slabW) slabW / 2 ^ (40 * c)
        ownerLoc < vbaScPerCubby vp ∧
        vbaScDir vp mem (fc * vbaScPerCubby vp + ownerLoc) =
          c + lp * 2 ^ vp.ell + (k % cap) * 2 ^ (5 * vp.ell)) :
    let cntOf (c : ℕ) := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)
    let S := (Finset.Icc 1 (vbaCMax vp.frp.b)).sigma (fun c => Finset.range (cntOf c))
    (∀ p ∈ S, vbaOwnerOf vp mem locPagesOf fc p < vbaScPerCubby vp ∧
      vbaScDir vp mem (fc * vbaScPerCubby vp + vbaOwnerOf vp mem locPagesOf fc p) %
        2 ^ vp.ell = p.1) ∧
    Set.InjOn (vbaOwnerOf vp mem locPagesOf fc) S := by
  intro cntOf S
  have hprop : ∀ p ∈ S, vbaOwnerOf vp mem locPagesOf fc p < vbaScPerCubby vp ∧
      vbaScDir vp mem (fc * vbaScPerCubby vp + vbaOwnerOf vp mem locPagesOf fc p) % 2 ^ vp.ell =
        p.1 := fun ⟨c, k⟩ hp => by
    rw [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hown_lt, hsc_eq⟩ := (hcls_sub c hp.1).2.2.2 k hp.2
    refine ⟨hown_lt, ?_⟩
    dsimp only [vbaOwnerOf]
    set cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
    rw [hsc_eq, show c + (locPagesOf fc c).getD (k / cap) 0 * 2 ^ vp.ell + (k % cap) * 2 ^ (5 *
        vp.ell) = c + ((locPagesOf fc c).getD (k / cap) 0 + (k % cap) * 2 ^ (4 * vp.ell)) *
          2 ^ vp.ell by
      rw [show 5 * vp.ell = 4 * vp.ell + vp.ell by omega, Nat.pow_add]
      ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ((Finset.mem_Icc.mp hp.1).2.trans_lt
        hcMax_lt_ell)]
  refine ⟨hprop, fun ⟨c₁, k₁⟩ hp₁ ⟨c₂, k₂⟩ hp₂ heq => ?_⟩
  have hc_eq : c₁ = c₂ := (heq ▸ (hprop _ hp₁).2).symm.trans (hprop _ hp₂).2
  subst hc_eq
  rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
  obtain ⟨hcap_pos, hnd, hlen_c, hown⟩ := hcls_sub c₁ hp₁.1
  set cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c₁
  have hpack_eq := (hown k₁ hp₁.2).2.symm.trans ((congrArg (fun x => vbaScDir vp mem
    (fc * vbaScPerCubby vp + x)) heq).trans (hown k₂ hp₂.2).2)
  have hc1_lt := (Finset.mem_Icc.mp hp₁.1).2.trans_lt hcMax_lt_ell
  have hk1_div := hlen_c.symm ▸ Nat.div_lt_add_sub_one_div hp₁.2 hcap_pos
  have hk2_div := hlen_c.symm ▸ Nat.div_lt_add_sub_one_div hp₂.2 hcap_pos
  obtain ⟨hl1, hs1⟩ := vbaScDir_unpack_eq hc1_lt
    (hactL_lt c₁ hp₁.1 _ (List.getD_mem 0 hk1_div)) (sl := k₁ % cap)
  obtain ⟨hl2, hs2⟩ := vbaScDir_unpack_eq hc1_lt
    (hactL_lt c₁ hp₁.1 _ (List.getD_mem 0 hk2_div)) (sl := k₂ % cap)
  have hq_eq := List.getD_inj_of_nodup hnd 0 hk1_div hk2_div
    (hl1.symm.trans ((congrArg (· / 2 ^ vp.ell % vbaPLocal vp.ell) hpack_eq).trans hl2))
  have hs_eq := hs1.symm.trans ((congrArg (· / 2 ^ (5 * vp.ell)) hpack_eq).trans hs2)
  exact Sigma.ext rfl (heq_of_eq ((Nat.div_add_mod k₁ cap).symm.trans ((congrArg (cap * · + _)
    hq_eq).trans ((congrArg (cap * (k₂ / cap) + ·) hs_eq).trans (Nat.div_add_mod k₂ cap)))))

private theorem vbaCubby_activePages_lt_aux {vp : VBAParams} {mem : ℕ → ℕ}
    {fc : ℕ} (henv : VBAEnv vp.frp.w vp)
    (hsum_cnt : ∑ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell) ≤
        vbaScPerCubby vp)
    (hcap_pos : ∀ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      0 < vbaPageBits vp.ell / vbaSlabBits vp.ell c) :
    (∑ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
      ((vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) + cap - 1) /
        cap) < vbaPLocal vp.ell := by
  classical
  set cMax := vbaCMax vp.frp.b
  set scPerC := vbaScPerCubby vp
  let cntOf (c : ℕ) := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)
  have hcap_ge : ∀ c ∈ Finset.Icc 1 cMax,
      2 ^ (2 * vp.ell) ≤ vbaPageBits vp.ell / vbaSlabBits vp.ell c := fun c hc =>
    (Nat.le_div_iff_mul_le (Nat.add_pos_right _ (Nat.mul_pos (by decide)
      (lt_of_lt_of_le (by decide : 0 < 65) henv.ell_ge)))).mpr
      ((Nat.mul_le_mul_left (2 ^ (2 * vp.ell)) (vbaSlabBits_lt_two_pow_ell henv.ell_ge
        henv.b_le_pow_div (Finset.mem_Icc.mp hc).2).le).trans_eq
        ((Nat.pow_add 2 (2 * vp.ell) vp.ell).symm.trans (congrArg (2 ^ ·) (by ring))))
  have hell65 := henv.ell_ge
  have hscPerC_half : scPerC ≤ 2 ^ (6 * vp.ell - 1) := (Nat.div_le_div_left henv.G_ge
    Nat.two_pos).trans_eq ((congrArg (· / 2) (((Nat.pow_succ 2 (6 * vp.ell - 1)).symm.trans
      (congrArg (2 ^ ·) (by omega))).symm)).trans (Nat.mul_div_cancel _ Nat.two_pos))
  have hdiv_ub : ∑ c ∈ Finset.Icc 1 cMax, (cntOf c / 2 ^ (2 * vp.ell)) ≤ 2 ^ (4 * vp.ell - 1) :=
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ((Finset.sum_mul (Finset.Icc 1 cMax)
      (fun c => cntOf c / 2 ^ (2 * vp.ell)) (2 ^ (2 * vp.ell))).trans_le
      ((Finset.sum_le_sum fun c _ => Nat.div_mul_le_self (cntOf c) (2 ^ (2 * vp.ell))).trans
        hsum_cnt))).trans ((Nat.div_le_div_right hscPerC_half).trans_eq ((congrArg
      (· / 2 ^ (2 * vp.ell)) ((Nat.pow_add 2 (4 * vp.ell - 1) (2 * vp.ell)).symm.trans
      (congrArg (2 ^ ·) (by omega)))).symm.trans (Nat.mul_div_cancel _ (Nat.two_pow_pos _))))
  have hsum_len : (∑ c ∈ Finset.Icc 1 cMax, ((cntOf c + vbaPageBits vp.ell / vbaSlabBits vp.ell c
      - 1) / (vbaPageBits vp.ell / vbaSlabBits vp.ell c))) ≤ 2 ^ (4 * vp.ell - 1) + cMax := by
    refine (Finset.sum_le_sum fun c hc => ((Nat.div_le_div_right (Nat.sub_le _ _)).trans_eq
      (Nat.add_div_right _ (hcap_pos c hc))).trans (Nat.add_le_add_right (Nat.div_le_div_left
      (hcap_ge c hc) (Nat.two_pow_pos _)) 1)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, show cMax + 1 - 1 = cMax by omega,
      smul_eq_mul, mul_one]
    exact Nat.add_le_add_right hdiv_ub _
  have hcMax_lt := (vbaCMax_lt_two_pow_ell henv.ell_ge henv.b_le_pow_div).trans_le
    (Nat.pow_le_pow_right Nat.two_pos (by omega : vp.ell ≤ 4 * vp.ell - 1))
  dsimp only [cMax, cntOf] at hsum_len
  unfold vbaPLocal
  refine (hsum_len.trans_lt (Nat.add_lt_add_left hcMax_lt _)).trans_eq ?_
  rw [← Nat.mul_two, ← Nat.pow_succ, Nat.succ_eq_add_one,
    show 4 * vp.ell - 1 + 1 = 4 * vp.ell by omega]

/-- Under `VarBitArrayRep`, active local pages in cubby `fc` stay `< vbaPLocal vp.ell`, and any
unused sub-chunk implies every size class has `< vbaScPerCubby vp` active slabs. -/
theorem vbaCubby_capacity_bounds {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G} {mem : ℕ → ℕ}
    (henv : VBAEnv vp.frp.w vp) (hrep : VarBitArrayRep vp arr mem)
    {fc : ℕ} (hfc : fc < vp.numCubbies) :
    (∑ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
      ((vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) + cap - 1) /
        cap) < vbaPLocal vp.ell ∧
      (∀ locSc₀ < vbaScPerCubby vp,
        vbaScDir vp mem (fc * vbaScPerCubby vp + locSc₀) % 2 ^ vp.ell = 0 →
        ∀ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
          vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell) <
            vbaScPerCubby vp) := by
  obtain ⟨locPagesOf, _, _, _, _, hcub, _, _⟩ := hrep
  obtain ⟨_, _, hpoolL, _, _, _, hcls⟩ := hcub fc hfc
  obtain ⟨hown_prop, hown_inj⟩ := vbaOwnerFn_inj_and_mod
    (vbaCMax_lt_two_pow_ell henv.ell_ge henv.b_le_pow_div)
    (fun c hc lp hlp => hpoolL.mem_lt (Finset.mem_biUnion.mpr ⟨c, hc, List.mem_toFinset.mpr hlp⟩))
    fun c hc => ⟨(hcls c hc).1, (hcls c hc).2.2.2.2.1, (hcls c hc).2.2.2.2.2.1,
      (hcls c hc).2.2.2.2.2.2.2.2⟩
  have hcard := (Finset.card_le_card_of_injOn (vbaOwnerOf vp mem locPagesOf fc)
    (fun _ hp => Finset.mem_coe.mpr (Finset.mem_range.mpr (hown_prop _
      (Finset.mem_coe.mp hp)).1)) hown_inj).trans_eq (Finset.card_range _)
  simp only [Finset.card_sigma, Finset.card_range] at hcard
  refine ⟨vbaCubby_activePages_lt_aux henv hcard (fun c hc => (hcls c hc).1),
    fun locSc₀ hloc₀ hz c hc => ?_⟩
  let er := (range (vbaScPerCubby vp)).erase locSc₀
  have hcard_c : (range (vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) %
      2 ^ (6 * vp.ell))).card ≤ er.card := by
    refine card_le_card_of_injOn (fun k => vbaOwnerOf vp mem locPagesOf fc ⟨c, k⟩)
      (fun k hk => ?_) fun k₁ h₁ k₂ h₂ h => ?_
    · obtain ⟨hlt, hmod⟩ := hown_prop ⟨c, k⟩ (mem_sigma.mpr ⟨hc, mem_coe.mp hk⟩)
      refine mem_coe.mpr (mem_erase.mpr ⟨fun h => ?_, mem_range.mpr hlt⟩)
      dsimp only at h
      rw [h, hz] at hmod
      exact Nat.ne_of_gt (mem_Icc.mp hc).1 hmod.symm
    · dsimp only at h
      exact congrArg Sigma.snd (@hown_inj ⟨c, k₁⟩
        (mem_coe.mpr (mem_sigma.mpr ⟨hc, mem_coe.mp h₁⟩))
        ⟨c, k₂⟩ (mem_coe.mpr (mem_sigma.mpr ⟨hc, mem_coe.mp h₂⟩)) h)
  have hlt := hcard_c.trans_lt (card_erase_lt_of_mem (mem_range.mpr hloc₀))
  rwa [card_range, card_range] at hlt

/-- Exact number of active slot-metadata pages owned by `vp` in `mem`, computed from the
per-cubby, per-class slab counts in `AuxRegion (offAux + 1)`. -/
@[expose] def vbaActivePageCount (vp : VBAParams) (mem : ℕ → ℕ) : ℕ :=
  ∑ fc ∈ Finset.range vp.numCubbies,
    ∑ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b),
      let cap := vbaPageBits vp.ell / vbaSlabBits vp.ell c
      ((vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)) + cap - 1) / cap

/-- `vbaActivePageCount vp mem` depends only on `AuxRegion (offAux + 1)`. -/
theorem vbaActivePageCount_congr {vp : VBAParams} {m₁ m₂ : ℕ → ℕ}
    (henv : VBAEnv vp.frp.w vp)
    (heq : ∀ a, vp.frp.base + vp.offAux + vp.regWords ≤ a ∧
      a < vp.frp.base + vp.offAux + 2 * vp.regWords → m₁ a = m₂ a) :
    vbaActivePageCount vp m₁ = vbaActivePageCount vp m₂ := by
  have hr1 := henv.w_eq ▸ henv.aux1_le_reg
  unfold vbaActivePageCount
  refine Finset.sum_congr rfl fun fc hfc => Finset.sum_congr rfl fun c hc => ?_
  rw [show vbaAux1 vp m₁ (fc * (2 * vbaPLocal vp.ell) + 1 + c) =
      vbaAux1 vp m₂ (fc * (2 * vbaPLocal vp.ell) + 1 + c) from
    readPacked_congr henv.w_pos (fun a ha => heq a ⟨by omega, by omega⟩)
      (vbaAux1_cls_idx_lt henv.ell_ge henv.b_le_pow_div (Finset.mem_range.mp hfc)
        (Finset.mem_Icc.mp hc).2)]

/-- Under `VBACubbySpec` and `hcardG`, `vbaActivePageCount vp mem` equals `#activeGlob`. -/
theorem vbaActivePageCount_eq_cardGlob {vp : VBAParams}
    {locPagesOf : ℕ → ℕ → List ℕ} {activeGlob : Finset ℕ} {mem : ℕ → ℕ}
    (hcub : ∀ fc < vp.numCubbies, VBACubbySpec vp locPagesOf activeGlob mem fc)
    (hcardG : #activeGlob = ∑ fc ∈ Finset.range vp.numCubbies,
      ∑ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b), (locPagesOf fc c).length) :
    vbaActivePageCount vp mem = #activeGlob := by
  rw [hcardG]
  unfold vbaActivePageCount
  exact Finset.sum_congr rfl fun fc hfc => Finset.sum_congr rfl fun c hc =>
    ((hcub fc (Finset.mem_range.mp hfc)).2.2.2.2.2.2 c hc).2.2.2.2.2.1.symm

/-- Incrementing a single cubby-class entry `(fc, c)` by `1` increases the double sum over
`Finset.range numCubbies × Finset.Icc 1 cMax` by `1`. -/
theorem vbaPageCountSum_add_one {numCubbies cMax fc c : ℕ} {f g : ℕ → ℕ → ℕ}
    (hfc : fc < numCubbies) (hc : c ∈ Finset.Icc 1 cMax) (hpoint : f fc c + 1 = g fc c)
    (hother : ∀ fc' < numCubbies, ∀ c' ∈ Finset.Icc 1 cMax, ¬(fc' = fc ∧ c' = c) →
      f fc' c' = g fc' c') :
    (∑ fc' ∈ Finset.range numCubbies, ∑ c' ∈ Finset.Icc 1 cMax, f fc' c') + 1 =
      ∑ fc' ∈ Finset.range numCubbies, ∑ c' ∈ Finset.Icc 1 cMax, g fc' c' := by
  have hfc_m : fc ∈ Finset.range numCubbies := Finset.mem_range.mpr hfc
  have hinner : (∑ c' ∈ Finset.Icc 1 cMax, f fc c') + 1 = ∑ c' ∈ Finset.Icc 1 cMax, g fc c' := by
    rw [← Finset.add_sum_erase _ (f fc) hc, ← Finset.add_sum_erase _ (g fc) hc,
      Finset.sum_congr rfl fun c' hc' => hother fc hfc c' (Finset.mem_of_mem_erase hc')
        fun h => Finset.ne_of_mem_erase hc' h.2, add_right_comm, hpoint]
  rw [← Finset.add_sum_erase _ _ hfc_m, ← Finset.add_sum_erase _ _ hfc_m,
    Finset.sum_congr rfl fun fc' hfc' => Finset.sum_congr rfl fun c' hc' =>
      hother fc' (Finset.mem_range.mp (Finset.mem_of_mem_erase hfc')) c' hc'
        fun h => Finset.ne_of_mem_erase hfc' h.1, add_right_comm, hinner]

private theorem vbaCubby_pages_bound {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G}
    {mem : ℕ → ℕ} {locPagesOf : ℕ → ℕ → List ℕ} {activeGlob : Finset ℕ}
    (henv : VBAEnv vp.frp.w vp) (hfwd : VBAFwdSpec vp arr locPagesOf mem)
    {fc : ℕ} (hfc : fc < vp.numCubbies) (hcub : VBACubbySpec vp locPagesOf activeGlob mem fc) :
    (∑ c ∈ Finset.Icc 1 (vbaCMax vp.frp.b), (locPagesOf fc c).length) *
        (vbaPageBits vp.ell - 2 ^ vp.ell) ≤
      5 * (∑ locSc ∈ Finset.range (vbaScPerCubby vp),
          nibblePref (arr (fc * vbaScPerCubby vp + locSc)) vp.G) +
        (5 * vp.G + 6 * vp.ell + 40) * vbaScPerCubby vp +
        vbaCMax vp.frp.b * vbaPageBits vp.ell := by
  classical
  set sPage := vbaPageBits vp.ell
  set cMax := vbaCMax vp.frp.b
  set scPerC := vbaScPerCubby vp
  let cntOf (c : ℕ) := vbaAux1 vp mem (fc * (2 * vbaPLocal vp.ell) + 1 + c) % 2 ^ (6 * vp.ell)
  obtain ⟨_, _, hpoolL, _, _, _, hcls⟩ := hcub
  have hell0 : 0 < vp.ell := lt_of_lt_of_le (by decide) henv.ell_ge
  have hcls_page : ∀ c ∈ Finset.Icc 1 cMax, (locPagesOf fc c).length * (sPage - 2 ^ vp.ell) ≤
      cntOf c * vbaSlabBits vp.ell c + sPage := fun c hc => by
    obtain ⟨hcap_pos, _, _, _, _, hlen_c, _, _, _⟩ := hcls c hc
    have hsl := vbaSlabBits_lt_two_pow_ell henv.ell_ge henv.b_le_pow_div (Finset.mem_Icc.mp hc).2
    have hm : sPage % vbaSlabBits vp.ell c < vbaSlabBits vp.ell c :=
      Nat.mod_lt _ (Nat.add_pos_right (40 * c) (Nat.mul_pos (by decide : 0 < 6) hell0))
    have hcap_le := Nat.sub_le_iff_le_add.mpr (((Nat.mul_comm ..) ▸ Nat.div_add_mod sPage
      (vbaSlabBits vp.ell c)).symm.trans_le (Nat.add_le_add_left (hm.le.trans hsl.le) _))
    exact (Nat.mul_le_mul_right _ (hlen_c ▸ (Nat.div_le_div_right (Nat.sub_le _ _)).trans_eq
      (Nat.add_div_right _ hcap_pos))).trans ((Nat.add_mul ..).trans_le (Nat.add_le_add
      ((Nat.mul_le_mul_left _ hcap_le).trans ((Nat.mul_assoc ..).symm.trans_le
        (Nat.mul_le_mul_right _ (Nat.div_mul_le_self (cntOf c) (sPage / vbaSlabBits vp.ell c)))))
      ((one_mul _).trans_le (Nat.sub_le _ _))))
  obtain ⟨hown_prop, hown_inj⟩ := vbaOwnerFn_inj_and_mod
    (vbaCMax_lt_two_pow_ell henv.ell_ge henv.b_le_pow_div)
    (fun c hc lp hlp => hpoolL.mem_lt (Finset.mem_biUnion.mpr ⟨c, hc, List.mem_toFinset.mpr hlp⟩))
    fun c hc => ⟨(hcls c hc).1, (hcls c hc).2.2.2.2.1, (hcls c hc).2.2.2.2.2.1,
      (hcls c hc).2.2.2.2.2.2.2.2⟩
  let S := (Finset.Icc 1 cMax).sigma (fun c => Finset.range (cntOf c))
  let ownerFn := vbaOwnerOf vp mem locPagesOf fc
  let scCost (locSc : ℕ) :=
    5 * nibblePref (arr (fc * scPerC + locSc)) vp.G + (5 * vp.G + 6 * vp.ell + 40)
  have hown_le : ∀ p ∈ S, ownerFn p < scPerC ∧ vbaSlabBits vp.ell p.1 ≤ scCost (ownerFn p) := by
    rintro ⟨c, k⟩ hp
    have hc1 := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    obtain ⟨hown_lt, hmod_c⟩ := hown_prop ⟨c, k⟩ hp
    obtain ⟨_, _, hc_lb⟩ := (hfwd fc hfc _ hown_lt).2.2.2 (hmod_c.symm ▸ Nat.ne_of_gt hc1)
    rw [hmod_c] at hc_lb
    dsimp only [scCost, vbaSlabBits, scPerC, ownerFn] at hc_lb ⊢
    exact ⟨hown_lt, by omega⟩
  have hsum_slab : ∑ c ∈ Finset.Icc 1 cMax, cntOf c * vbaSlabBits vp.ell c ≤
      ∑ locSc ∈ Finset.range scPerC, scCost locSc :=
    (Finset.sum_congr rfl fun _ _ => by simp only [Finset.sum_const, Finset.card_range,
      smul_eq_mul]).symm.trans_le ((Finset.sum_sigma ..).symm.trans_le ((Finset.sum_le_sum
      fun p hp => (hown_le p hp).2).trans ((Finset.sum_image fun _ hp₁ _ hp₂ h =>
      hown_inj hp₁ hp₂ h).symm.le.trans (Finset.sum_le_sum_of_subset fun x hx =>
      Finset.mem_range.mpr ((Finset.mem_image.mp hx).elim fun _ ⟨hp, h⟩ =>
        h ▸ (hown_le _ hp).1)))))
  have hsum_pg := (Finset.sum_le_sum hcls_page).trans_eq (by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, show cMax + 1 - 1 = cMax by omega,
      smul_eq_mul])
  rw [← Finset.sum_mul] at hsum_pg
  refine hsum_pg.trans ((Nat.add_le_add_right hsum_slab _).trans_eq ?_)
  dsimp only [scCost]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_comm scPerC]

/-- **Global page-budget bound (`vbaActiveGlob_bound`)**: under `VarBitArrayRep vp arr mem`, bounds
`vbaActivePageCount vp mem * (vbaPageBits vp.ell - 2 ^ vp.ell)` in terms of `nibblePref`. -/
theorem vbaActiveGlob_bound {vp : VBAParams} {arr : ℕ → MiniArray ℕ vp.G} {mem : ℕ → ℕ}
    (henv : VBAEnv vp.frp.w vp) (hrep : VarBitArrayRep vp arr mem) :
    vbaActivePageCount vp mem * (vbaPageBits vp.ell - 2 ^ vp.ell) ≤
      5 * (∑ sc ∈ Finset.range (vbaNumSc vp), nibblePref (arr sc) vp.G) +
        (5 * vp.G + 6 * vp.ell + 40) * vbaNumSc vp +
        vp.numCubbies * vbaCMax vp.frp.b * vbaPageBits vp.ell := by
  classical
  obtain ⟨locPagesOf, _, _, hfwd, _, hcub, _, _⟩ := hrep
  have hsum_all : (∑ fc ∈ Finset.range vp.numCubbies, ∑ locSc ∈ Finset.range (vbaScPerCubby vp),
      nibblePref (arr (fc * vbaScPerCubby vp + locSc)) vp.G) =
      ∑ sc ∈ Finset.range (vbaNumSc vp), nibblePref (arr sc) vp.G := by
    unfold vbaNumSc
    induction vp.numCubbies with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul]
    | succ n ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
  unfold vbaActivePageCount
  rw [Finset.sum_congr rfl fun fc hfc => Finset.sum_congr rfl fun c hc =>
    ((hcub fc (Finset.mem_range.mp hfc)).2.2.2.2.2.2 c hc).2.2.2.2.2.1.symm, Finset.sum_mul]
  refine (Finset.sum_le_sum fun fc hfc => vbaCubby_pages_bound henv hfwd (Finset.mem_range.mp hfc)
    (hcub fc (Finset.mem_range.mp hfc))).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.sum_const, Finset.card_range, smul_eq_mul, smul_eq_mul, hsum_all, vbaNumSc]
  ring

/-! ## Section 5: Non-Vacuity Example -/

private theorem packedWords_le_pow2 {N k w a c m : ℕ} (hw : 2 ≤ w) (hN : N ≤ 2 ^ a)
    (hk : k ≤ 2 ^ c) (hac : 1 ≤ a + c) (hle : a + c + 1 ≤ m) :
    packedWords N k w ≤ 2 ^ m := by
  have hpw : packedWords N k w ≤ N * k + 2 := by
    unfold packedWords
    by_cases h0 : N * k = 0
    · rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega : w - 1 < w)]
    · have := Nat.pos_of_ne_zero h0
      exact Nat.add_le_add_right (Nat.div_le_of_le_mul (Nat.sub_le_iff_le_add.mpr (by nlinarith))) 2
  exact hpw.trans ((Nat.add_le_add_right ((Nat.mul_le_mul hN hk).trans_eq
    (Nat.pow_add 2 a c).symm) 2).trans (((Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right Nat.two_pos hac)) _).trans_eq
    ((Nat.mul_two _).symm.trans (Nat.pow_succ 2 (a + c)).symm)).trans
    (Nat.pow_le_pow_right Nat.two_pos hle)))

private theorem add_two_pow_lt_big {w a b c m : ℕ} (ha : a ≤ 2 ^ m) (hb : b ≤ 3 * 2 ^ m)
    (hc : c ≤ 2 ^ (m + 2)) (hw : m + 4 ≤ w) : a + b + c < 2 ^ w :=
  (((Nat.add_le_add (Nat.add_le_add ha hb) hc).trans_eq (congrArg (· + 2 ^ (m + 2)) ((show
    2 ^ m + 3 * 2 ^ m = 2 ^ m * 2 ^ 2 by ring).trans (Nat.pow_add 2 m 2).symm))).trans_eq
    ((Nat.mul_two _).symm.trans (Nat.pow_succ 2 (m + 2)).symm)).trans_lt
    (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

private theorem vba_witness_s0_fit {b powB powBH rExp regW offPop ell w : ℕ} (hb : b = 4162)
    (hpowB : powB = 2 ^ b) (hpowBH : powBH = 2 ^ (b / 2)) (hrExp : rExp = 402)
    (hreg : regW = 2 ^ rExp) (hw : w = 266369)
    (hpg_le : 64 + (vbaPageBits ell / w + 3) ≤ 2 ^ rExp)
    (hoff : offPop = 64 + 3 * regW + (vbaPageBits ell / w + 2) + 1)
    (hb_lt : b ≤ 2 ^ 13) (hpw : ∀ {k b' : ℕ}, k ≤ 2 ^ 30 → b' ≤ b →
      packedWords (2 ^ b' * k) b w ≤ 2 ^ (b + 44)) :
    Fits w (offPop + packedWords powB b w + packedWords (powB * b) b w +
      packedWords (powBH * b * b) b w) := by
  subst hreg hpowB hpowBH
  have h1 : 64 + (vbaPageBits ell / w + 3) + 3 * 2 ^ rExp ≤ 2 ^ (b + 44) := (Nat.add_le_add
    hpg_le le_rfl).trans ((by ring : 2 ^ rExp + 3 * 2 ^ rExp = 2 ^ rExp * 2 ^ 2).trans_le
      ((Nat.pow_add 2 rExp 2).symm.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))))
  have hp1 := Nat.mul_one (2 ^ b) ▸ hpw (by decide : 1 ≤ 2 ^ 30) le_rfl
  have hp2 := hpw (hb_lt.trans (by decide : 2 ^ 13 ≤ 2 ^ 30)) le_rfl
  have hp3 := Nat.mul_assoc .. ▸ hpw ((Nat.mul_le_mul hb_lt hb_lt).trans (by decide))
    (Nat.div_le_self b 2)
  have hfr := hoff ▸ (by ring : (64 + 3 * 2 ^ rExp + (vbaPageBits ell / w + 2) + 1) +
    packedWords (2 ^ b) b w + packedWords (2 ^ b * b) b w + packedWords (2 ^ (b / 2) * b * b) b w
    = (64 + (vbaPageBits ell / w + 3) + 3 * 2 ^ rExp) + (packedWords (2 ^ b) b w +
      packedWords (2 ^ b * b) b w + packedWords (2 ^ (b / 2) * b * b) b w) + 0)
  exact hfr ▸ add_two_pow_lt_big h1 ((Nat.add_le_add (Nat.add_le_add hp1 hp2) hp3).trans_eq
    (by ring)) (Nat.zero_le _) (by omega)

private theorem vba_witness_env {b powB powBH rExp regW offPop offSel offKick ell w k389 k390 : ℕ}
    (hb : b = 4162) (hrExp : rExp = 402) (hreg : regW = 2 ^ rExp) (hell : ell = 65)
    (hw : w = 266369) (hk389 : k389 = 389) (hk390 : k390 = 390)
    (hpg_le : 64 + (vbaPageBits ell / w + 3) ≤ 2 ^ rExp) :
    VBAEnv w ⟨⟨0, offPop, offSel, offKick, b, powB, powBH, w⟩, 2, ell, 1, 64,
      regW, 64 + 3 * regW, 0, 1⟩ := by
  subst hreg
  have h4r : 4 * 2 ^ rExp < 2 ^ w := ((by ring : 4 * 2 ^ rExp = 2 ^ rExp * 2 ^ 2).trans
    (Nat.pow_add 2 rExp 2).symm).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  refine ⟨rfl, ?_, ?_, ?_, (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr ((hb ▸ (by decide :
    4162 * 64 ≤ 2 ^ 19)).trans (Nat.pow_le_pow_right Nat.two_pos ?_)), le_rfl, ?_, ⟨2 ^ k389,
    (congrArg (2 ^ ·) (by omega : 6 * ell = k389 + 1)).trans ((Nat.pow_succ 2 k389).trans
    (Nat.mul_comm _ 2))⟩, Nat.zero_lt_succ 2, (by decide : 2 < 2 ^ 2).trans_le
    (Nat.pow_le_pow_right Nat.two_pos ?_), ((congrArg ((1 + 1) * 2 ^ ·) (by omega : 6 * ell =
    k390)).trans ((Nat.mul_comm 2 (2 ^ k390)).trans (Nat.pow_succ 2 k390).symm)).trans_lt
    (Nat.pow_lt_pow_right Nat.one_lt_two ?_), ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only [vbaNumSc, vbaScPerCubby, vbaPLocal, vbaPtrBits]
  all_goals try unfold Fits
  all_goals try simp only [Nat.zero_add, Nat.one_mul]
  all_goals first
    | omega
    | exact ((Nat.add_le_add_right ((Nat.le_add_right 64 _).trans hpg_le) _).trans_eq
        (by ring : 2 ^ rExp + 3 * 2 ^ rExp = 4 * 2 ^ rExp)).trans_lt h4r
    | exact packedWords_le_pow2 (by omega) (Nat.div_le_self _ _)
        (hell ▸ (by decide : 8 * 65 ≤ 2 ^ 10)) (by omega) (by omega)
    | exact packedWords_le_pow2 (by omega) ((Nat.mul_comm 2 _).trans (Nat.pow_succ 2
        (4 * ell)).symm).le (hell ▸ (by decide : 10 * 65 ≤ 2 ^ 10)) (by omega) (by omega)
    | exact packedWords_le_pow2 (by omega) le_rfl (hb ▸ (by decide : 64 * 4162 ≤ 2 ^ 19))
        (by omega) (by omega)

private theorem vba_witness_base {b powB powBH rExp regW offPop ell w k389 k390 : ℕ} (hb : b = 4162)
    (hpowB : powB = 2 ^ b) (hpowBH : powBH = 2 ^ (b / 2)) (hrExp : rExp = 402)
    (hreg : regW = 2 ^ rExp) (hell : ell = 65) (hw : w = 266369) (hk389 : k389 = 389)
    (hk390 : k390 = 390)
    (hoff : offPop = 64 + 3 * regW + (vbaPageBits ell / w + 2) + 1) :
    let p1 := packedWords powB b w
    let p2 := packedWords (powB * b) b w
    let p3 := packedWords (powBH * b * b) b w
    let frp : FRTablesParams := ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, powB, powBH, w⟩
    let vp : VBAParams := ⟨frp, 2, ell, 1, 64, regW, 64 + 3 * regW, 0, 1⟩
    let s₀ : Memory.State := ⟨fun _ => 0, offPop + p1 + p2 + p3⟩
    frp.Valid s₀.frontier ∧ VBAPre w vp s₀ ∧ Memory.WellFormed w s₀ ∧
      64 + (vbaPageBits ell / w + 3) ≤ 2 ^ rExp ∧
      (∀ {k b' : ℕ}, k ≤ 2 ^ 30 → b' ≤ b → packedWords (2 ^ b' * k) b w ≤ 2 ^ (b + 44)) := by
  let p1 := packedWords powB b w
  let p2 := packedWords (powB * b) b w
  let p3 := packedWords (powBH * b * b) b w
  let frp : FRTablesParams := ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, powB, powBH, w⟩
  let vp : VBAParams := ⟨frp, 2, ell, 1, 64, regW, 64 + 3 * regW, 0, 1⟩
  have hb_lt : b ≤ 2 ^ 13 := hb ▸ by decide
  have hpg_le : 64 + (vbaPageBits ell / w + 3) ≤ 2 ^ rExp := (by omega : 64 + (vbaPageBits ell / w +
    3) ≤ vbaPageBits ell / w + 67).trans ((Nat.add_le_add (Nat.div_le_self _ w) ((by decide :
    67 ≤ 2 ^ 7).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))).trans
    ((((Nat.mul_two (2 ^ (3 * ell))).symm.trans (Nat.pow_succ 2 (3 * ell)).symm)).le.trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega))))
  have hv0 : frp.Valid (offPop + p1 + p2 + p3) := by
    refine ⟨?_, ?_, hpowB, hpowBH, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
    all_goals dsimp only [frp]
    all_goals omega
  have henv : VBAEnv w vp := vba_witness_env hb hrExp hreg hell hw hk389 hk390 hpg_le
  have hz_div : 0 ≤ vbaPageBits ell / w := Nat.zero_le _
  have hpre : VBAPre w vp ⟨fun _ => 0, offPop + p1 + p2 + p3⟩ :=
    ⟨henv, hv0,
      by
        dsimp only [vp, frp]
        rw [hoff]
        omega,
      by
        dsimp only [vp, frp]
        rw [hoff]
        simp only [Nat.zero_add, Nat.one_mul]
        omega⟩
  have hpw : ∀ {k b' : ℕ}, k ≤ 2 ^ 30 → b' ≤ b → packedWords (2 ^ b' * k) b w ≤ 2 ^ (b + 44) :=
    fun hk hb' => packedWords_le_pow2 (by omega) ((Nat.mul_le_mul (Nat.pow_le_pow_right
      Nat.two_pos hb') hk).trans_eq (Nat.pow_add 2 b 30).symm) hb_lt (by omega) (by omega)
  refine ⟨hv0, hpre, ⟨vba_witness_s0_fit (w := w) hb hpowB hpowBH hrExp hreg hw hpg_le hoff hb_lt
    hpw, fun _ => Nat.two_pow_pos _⟩, hpg_le, hpw⟩

/-- Non-vacuous witness inhabiting `VBAPre 266369`, `Memory.WellFormed 266369`,
`vp.frp.base + 32 ≤ vp.frp.base + vp.offAux`, `vp.offMeta = vp.offAux + 3 * vp.regWords`,
`0 < vp.maxPages`, and `0 < vp.numCubbies` at `b = 4162`, `ell = 65`, `G = 2`, `numCubbies = 1`,
`maxPages = 1`. -/
theorem VBAPre.exists_witness :
    ∃ (vp : VBAParams) (s : Memory.State),
      VBAPre 266369 vp s ∧ Memory.WellFormed 266369 s ∧
        vp.frp.base + 32 ≤ vp.frp.base + vp.offAux ∧
        vp.offMeta = vp.offAux + 3 * vp.regWords ∧
        0 < vp.maxPages ∧ 0 < vp.numCubbies := by
  obtain ⟨_, hpre, hwf, _⟩ := vba_witness_base rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨_, _, hpre, hwf, by decide, ?_, by decide, by decide⟩
  dsimp only

private theorem vba_witness_init {b powB powBH rExp regW ell w k389 k390 : ℕ} (hb : b = 4162)
    (hpowB : powB = 2 ^ b) (hpowBH : powBH = 2 ^ (b / 2)) (hrExp : rExp = 402)
    (hreg : regW = 2 ^ rExp) (hell : ell = 65) (hw : w = 266369) (hk389 : k389 = 389)
    (hk390 : k390 = 390) :
    ∃ (vp : VBAParams) (t : Memory.State),
      VBAPre w vp t ∧ Memory.WellFormed w t ∧ FRTablesRep vp.frp t.mem ∧
      VarBitArrayRep vp (fun _ => MiniArray.init 0) t.mem ∧
      vp.frp.base + 32 ≤ vp.frp.base + vp.offAux ∧
      vp.offMeta = vp.offAux + 3 * vp.regWords ∧
      vp.G = 2 ∧ 0 < vp.maxPages ∧ 0 < vp.numCubbies ∧ vbaActivePageCount vp t.mem = 0 := by
  let p1 := packedWords powB b w
  let p2 := packedWords (powB * b) b w
  let p3 := packedWords (powBH * b * b) b w
  let offPop := 64 + 3 * regW + (vbaPageBits ell / w + 2) + 1
  let frp : FRTablesParams := ⟨0, offPop, offPop + p1, offPop + p1 + p2, b, powB, powBH, w⟩
  let vp : VBAParams := ⟨frp, 2, ell, 1, 64, regW, 64 + 3 * regW, 0, 1⟩
  have hb_lt : b ≤ 2 ^ 13 := hb ▸ by decide
  obtain ⟨hv0, hpre0, _, hpg_le, hpw⟩ :=
    vba_witness_base hb hpowB hpowBH hrExp hreg hell hw hk389 hk390 rfl
  obtain ⟨_, t, _, _, _, hmod, hpost⟩ := (framedTriple_initFRTablesGen frp
    ⟨fun _ => 0, offPop + p1 + p2 + p3⟩ ⟨vba_witness_s0_fit (w := w) hb hpowB hpowBH hrExp hreg
      hw hpg_le rfl hb_lt hpw, fun _ => Nat.two_pow_pos _⟩ hv0).exists_eq
  have henv := hpre0.1
  have hmem0 : ∀ a < offPop, t.mem a = 0 := fun a ha => hmod.mem_eq_of_not_mem (ha.trans_le
    (((Nat.le_add_right _ p1).trans (Nat.le_add_right _ p2)).trans (Nat.le_add_right _ p3)))
    (by rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩) <;> dsimp only [frp] at h1 <;> omega)
  have hvp : vp.frp.base = 0 ∧ vp.offAux = 64 ∧ vp.regWords = regW ∧ vp.instIdx = 0 ∧
      64 + 3 * regW < offPop := ⟨rfl, rfl, rfl, rfl, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
  have hpre : VBAPre w vp t := hpre0.mono hpost.frontier_eq.symm.le
  have hrep := vbaRep_of_zero (henv.w_eq ▸ henv)
    ⟨hmem0 _ (by
      dsimp only [vp, frp, offPop]
      omega),
    hmem0 _ (by
      dsimp only [vp, frp, offPop]
      omega)⟩
    fun _ ha => hmem0 _ (ha.2.trans_le (by
      dsimp only [vp, frp, offPop]
      omega))
  have hact0 : vbaActivePageCount vp t.mem = 0 := by
    obtain ⟨_, _, _, _, _, hcub, _, _⟩ := hrep
    rw [vbaActivePageCount_congr (henv.w_eq ▸ henv) (m₂ := fun _ => 0) fun a ha =>
      hmem0 a (ha.2.trans_le (by
        dsimp only [vp, frp, offPop]
        omega))]
    unfold vbaActivePageCount
    refine Finset.sum_eq_zero fun fc hfc => Finset.sum_eq_zero fun c hc => ?_
    dsimp only
    have hcap := ((hcub fc (Finset.mem_range.mp hfc)).2.2.2.2.2.2 c hc).1
    rw [show vbaAux1 vp (fun _ => 0) _ = 0 from readPacked_zero rfl rfl, Nat.zero_mod, Nat.zero_add]
    exact Nat.div_eq_of_lt (Nat.sub_lt hcap Nat.one_pos)
  exact ⟨vp, t, hpre, hpost.wellFormed, hpost.rep, hrep, show 0 + 32 ≤ 0 + 64 by decide, rfl, rfl,
    show 0 < 1 by decide, show 0 < 1 by decide, hact0⟩

/-- Non-vacuous initialized witness inhabiting `VBAPre 266369`, `Memory.WellFormed 266369`,
`FRTablesRep`, zero-initialized `VarBitArrayRep`, disjoint offsets (`32 ≤ offAux`,
`offMeta = offAux + 3 * regWords`), `vp.G = 2`, positive page/cubby budgets, and
`vbaActivePageCount vp t.mem = 0`. -/
theorem VBAPre.exists_init_witness :
    ∃ (vp : VBAParams) (t : Memory.State),
      VBAPre 266369 vp t ∧ Memory.WellFormed 266369 t ∧ FRTablesRep vp.frp t.mem ∧
      VarBitArrayRep vp (fun _ => MiniArray.init 0) t.mem ∧
      vp.frp.base + 32 ≤ vp.frp.base + vp.offAux ∧
      vp.offMeta = vp.offAux + 3 * vp.regWords ∧
      vp.G = 2 ∧ 0 < vp.maxPages ∧ 0 < vp.numCubbies ∧ vbaActivePageCount vp t.mem = 0 :=
  vba_witness_init rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Closed non-vacuity check for `VBAPre`, `FRTablesRep`, `VarBitArrayRep`, and read spec. -/
private example : ∃ (vp : VBAParams) (t : Memory.State) (arr : ℕ → MiniArray ℕ vp.G),
    VBAPre 266369 vp t ∧ FRTablesRep vp.frp t.mem ∧ VarBitArrayRep vp arr t.mem ∧
    Memory.FramedTriple 266369 t (vbaReadGenProg (vp, 0)) 10 ∅
      (fun res s' => s' = t ∧ res = 0) := by
  obtain ⟨vp, t, hpre, _, hfr, hrep, _, _, hG, _, hcub, _⟩ := VBAPre.exists_init_witness
  have hpos : 0 < vbaNumSc vp * vp.G :=
    Nat.mul_pos (Nat.mul_pos hcub hpre.1.scPerCubby_pos) (by omega)
  exact ⟨vp, t, _, hpre, hfr, hrep, framedTriple_vbaReadGen hpre hfr hrep hpos⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
