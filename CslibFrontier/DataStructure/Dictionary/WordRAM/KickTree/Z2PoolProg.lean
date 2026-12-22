/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.RouterGeom
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases

/-!
# Zone-2 Spillover Slot Pool and Per-Cubby Doubly-Linked Allocation (`SlotRouterCtx`)

This module defines the compact 8-word `SlotRouterCtx` runtime configuration (`word_enc_structure
slotRouterCtxWords`), its `DListPoolConfig` projection `SlotRouterCtx.z2PoolCfg` over header words
`[base + 2, base + 4)` and `AuxRegions 6, 7, 24, 25`, the safety envelope `SlotRouterEnv` and
frontier precondition `SlotRouterPre`, and the width-free Word-RAM subroutines
`z2HasSlotQuotaGenProg` and `allocPushZ2SlotGenProg` reusing `IntrusiveDListPool.hasQuotaProg` and
`IntrusiveDListPool.allocPushFrontProg` ([BenderFarachColtonKuszmaulKuszmaulLiu2022],
`arXiv:2111.00602v2`, Sections 4.3 and 5.2).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.offAuxRegion`: base word offset of auxiliary
  metadata region `r`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotRouterCtx`, `slotRouterCtxWords`,
  `mkSlotRouterCtx`: compact 8-word slot-router parameter bundle and balanced register encoding.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotRouterCtx.z1Slots`,
  `SlotRouterCtx.z2Cap`, `SlotRouterCtx.offReg`, `SlotRouterCtx.z2PoolCfg`,
  `SlotRouterCtx.sPrefRegion`: derived Zone-1/Zone-2 capacities, auxiliary region offsets, and
  `IntrusiveDListPool.DListPoolConfig` view.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bWrapAt`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.z2SlotFcAt`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.z2SlotSPrefAt`: pure bit-packed readers for
  `AuxRegions 4, 7, 23` storing per-slot wrap flags `bWrap`, Zone-2 owning cubby `fc`, and
  preferred intra-cubby indices `sPref`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotRouterEnv`, `SlotRouterPre`: word-size
  safety envelope and frontier allocation precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.Z2PushInput`, `z2PushInputWords`: compact
  10-word input record and register encoding for `allocPushZ2SlotGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.z2HasSlotQuotaGenProg`,
  `allocPushZ2SlotGenProg`: width-free `O(1)` Zone-2 slot quota check and slot allocation/push
  subroutines.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.slotRouterEnv_mkSlotRouterCtx`: constructs
  `SlotRouterEnv` from `kickThreshold c ≤ n_max`, `n_max < 2 ^ w`, and total-space `Fits`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotRouterCtx.auxReg_disj`: disjointness
  across distinct `AuxRegions`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotRouterEnv.dListPoolEnv`: lifts
  `SlotRouterEnv` to `IntrusiveDListPool.DListPoolEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_z2HasSlotQuotaGen`,
  `realizes_allocPushZ2SlotGen`: uniform parameter-free `Realizes .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.z2HasSlotQuotaGenProg_framedTriple`,
  `allocPushZ2SlotGenProg_framedTriple`: `O(1)` `Memory.FramedTriple` cost-bound and
  `DListPoolRep`-preservation specifications.

## Implementation notes

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SlotRouterEnv.w_pos`,
  `SlotRouterEnv.base64_fits`, `SlotRouterPre.allocated`, `SlotRouterPre.exists_witness`:
  projections recovering `0 < w`, `Fits w (rc.base + 64)`, `DListPoolConfig.Allocated`, and an
  unconditional witness for `SlotRouterPre`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.z2PoolCfgProg`, `realizes_z2PoolCfg`,
  `clientResult_z2PoolCfg`, `framedTriple_z2PoolCfg`, `sPrefRegion_disjoint_z2PoolCfg`:
  reusable runtime `DListPoolConfig` constructor, realization certificate, framed specification,
  and `sPrefRegion` disjointness shared across Zone-2 spillover operations.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.IntrusiveDListPool
open Finset

/-- Base word offset `headerWords + hashTotalWords c w n_max + r * auxRegionWords w n_max` of the
`r`-th auxiliary metadata region relative to `base`. -/
@[expose] def offAuxRegion (c w n_max r : ℕ) : ℕ :=
  headerWords + hashTotalWords c w n_max + r * auxRegionWords w n_max

/-- Compact 8-word runtime parameter bundle for physical-slot metadata and Zone-2 spillover lists.
-/
structure SlotRouterCtx where
  /-- Base word address `base` of the dictionary allocation. -/
  base : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Dictionary capacity `n_max`. -/
  nMax : ℕ
  /-- Scale exponent `ell = Dynamic.logLogFactor n_max`. -/
  ell : ℕ
  /-- Pointer bit-width `ptrBits n_max = ⌊log₂ n_max⌋ + 1`. -/
  ptrB : ℕ
  /-- Base word offset `offAuxRegion c w n_max 0` of `AuxRegion 0`. -/
  offAux0 : ℕ
  /-- Word stride `auxRegionWords w n_max` per `AuxRegion`. -/
  regWords : ℕ
  /-- Total Zone-1 cubbies `totalCubbies n_max`. -/
  numCubbies : ℕ
deriving Repr, DecidableEq

/-- Explicit 8-word balanced register encoding of `SlotRouterCtx`. -/
word_enc_structure slotRouterCtxWords : SlotRouterCtx where
  base : wordWords,
  w : wordWords,
  nMax : wordWords,
  ell : wordWords,
  ptrB : wordWords,
  offAux0 : wordWords,
  regWords : wordWords,
  numCubbies : wordWords

instance : WordEncoding SlotRouterCtx := ⟨8, slotRouterCtxWords⟩

/-- Canonical `SlotRouterCtx` for `(c, w, n_max, base)`. -/
@[expose] def mkSlotRouterCtx (c w n_max base : ℕ) : SlotRouterCtx where
  base := base
  w := w
  nMax := n_max
  ell := Dynamic.logLogFactor n_max
  ptrB := ptrBits n_max
  offAux0 := offAuxRegion c w n_max 0
  regWords := auxRegionWords w n_max
  numCubbies := totalCubbies n_max

/-- Zone-1 primary slot count `numCubbies * 2 ^ (6 * ell)` derived from `rc : SlotRouterCtx`. -/
@[expose] def SlotRouterCtx.z1Slots (rc : SlotRouterCtx) : ℕ :=
  rc.numCubbies * 2 ^ (6 * rc.ell)

/-- Zone-2 spillover slot capacity `nMax - z1Slots` derived from `rc : SlotRouterCtx`. -/
@[expose] def SlotRouterCtx.z2Cap (rc : SlotRouterCtx) : ℕ :=
  rc.nMax - rc.z1Slots

/-- Word offset `offAux0 + j * regWords` of `AuxRegion j`. -/
@[expose] def SlotRouterCtx.offReg (rc : SlotRouterCtx) (j : ℕ) : ℕ :=
  rc.offAux0 + j * rc.regWords

/-- `IntrusiveDListPool.DListPoolConfig` backing the Zone-2 spillover allocator at header words
`[base + 2, base + 4)` and `AuxRegions 6, 7, 24, 25`. -/
@[expose] def SlotRouterCtx.z2PoolCfg (rc : SlotRouterCtx) : DListPoolConfig where
  base := rc.base
  w := rc.w
  ptrBits := rc.ptrB
  numLists := rc.numCubbies
  cap := rc.z2Cap
  freeHeadOff := 2
  bumpOff := 3
  headOff := rc.offReg 6
  ownerOff := rc.offReg 7
  prevOff := rc.offReg 24
  nextOff := rc.offReg 25

/-- Half-open word interval `[lo, hi)` of `AuxRegion 23` storing per-slot `sPref` tags. -/
@[expose] def SlotRouterCtx.sPrefRegion (rc : SlotRouterCtx) : Set ℕ :=
  Set.Ico (rc.base + rc.offReg 23)
    (rc.base + rc.offReg 23 + packedWords rc.z2Cap (6 * rc.ell) rc.w)

/-- Read the 1-bit wrap flag `bWrap` of physical slot `slot` (`AuxRegion 4`). -/
abbrev bWrapAt (rc : SlotRouterCtx) (mem : ℕ → ℕ) (slot : ℕ) : ℕ :=
  readPacked (rc.base + rc.offReg 4) 1 rc.w mem slot

/-- Read the owning cubby index `fc` of Zone-2 slot `z2Idx` (`AuxRegion 7`). -/
abbrev z2SlotFcAt (rc : SlotRouterCtx) (mem : ℕ → ℕ) (z2Idx : ℕ) : ℕ :=
  readPacked (rc.base + rc.offReg 7) rc.ptrB rc.w mem z2Idx

/-- Read the preferred intra-cubby slot `sPref` of Zone-2 slot `z2Idx` (`AuxRegion 23`). -/
abbrev z2SlotSPrefAt (rc : SlotRouterCtx) (mem : ℕ → ℕ) (z2Idx : ℕ) : ℕ :=
  readPacked (rc.base + rc.offReg 23) (6 * rc.ell) rc.w mem z2Idx

/-- Word-size safety envelope for `rc : SlotRouterCtx` on a `w`-bit Word RAM. -/
structure SlotRouterEnv (w : ℕ) (rc : SlotRouterCtx) : Prop where
  /-- Config word width matches `w`. -/
  w_eq : rc.w = w
  /-- Large-regime scale exponent satisfies `65 ≤ rc.ell`. -/
  ell_ge : 65 ≤ rc.ell
  /-- Sixteen scale exponents fit strictly below `w` (ensuring `0 < w`). -/
  ell16_lt : 16 * rc.ell < w
  /-- Pointer bit-width is positive. -/
  ptrB_pos : 0 < rc.ptrB
  /-- Pointer bit-width fits in a machine word. -/
  ptrB_le : rc.ptrB ≤ w
  /-- Capacity `nMax` fits strictly in `ptrB` bits. -/
  nMax_lt : rc.nMax < 2 ^ rc.ptrB
  /-- Zone-1 slots fit within total capacity `nMax`. -/
  z1Slots_le : rc.z1Slots ≤ rc.nMax
  /-- `(numCubbies + 1) * cubbySize` fits strictly in `w` bits. -/
  cubbiesSucc_lt : (rc.numCubbies + 1) * 2 ^ (6 * rc.ell) < 2 ^ w
  /-- Auxiliary regions start after the 64-word scalar header. -/
  offAux0_ge : 64 ≤ rc.offAux0
  /-- Full auxiliary region span `[base + offAux0, base + offAux0 + 32 * regWords)` fits in `w`.
  -/
  auxEnd_fits : Fits w (rc.base + rc.offAux0 + 32 * rc.regWords)
  /-- `bWrap` / `isRoutedZ2` array (`AuxRegions 4, 26`) fits in one region stride. -/
  reg_nMax_1 : packedWords rc.nMax 1 w ≤ rc.regWords
  /-- `cubbyCount` array (`AuxRegion 5`) fits in one region stride. -/
  reg_cubbies_8e : packedWords rc.numCubbies (8 * rc.ell) w ≤ rc.regWords
  /-- `cubbyZ2Head` array (`AuxRegion 6`) fits in one region stride. -/
  reg_cubbies_ptrB : packedWords rc.numCubbies rc.ptrB w ≤ rc.regWords
  /-- `z2SlotFc` / `z2SlotPrev` / `z2SlotNext` arrays (`AuxRegions 7, 24, 25`) fit in one stride.
  -/
  reg_z2Cap_ptrB : packedWords rc.z2Cap rc.ptrB w ≤ rc.regWords
  /-- `z2SlotSPref` array (`AuxRegion 23`) fits in one region stride. -/
  reg_z2Cap_6e : packedWords rc.z2Cap (6 * rc.ell) w ≤ rc.regWords

/-- Positivity `0 < w` recovered from `SlotRouterEnv`. -/
theorem SlotRouterEnv.w_pos {w : ℕ} {rc : SlotRouterCtx} (henv : SlotRouterEnv w rc) : 0 < w := by
  have := henv.ell16_lt
  omega

/-- Fit `Fits w (rc.base + 64)` recovered from `SlotRouterEnv`. -/
theorem SlotRouterEnv.base64_fits {w : ℕ} {rc : SlotRouterCtx} (henv : SlotRouterEnv w rc) :
    Fits w (rc.base + 64) :=
  henv.auxEnd_fits.of_le (by
    have := henv.offAux0_ge
    omega)

/-- Combined `SlotRouterEnv` and frontier safety precondition for framed `SlotRouterCtx` operations.
-/
@[expose] def SlotRouterPre (w : ℕ) (rc : SlotRouterCtx) (s : Memory.State) : Prop :=
  SlotRouterEnv w rc ∧ rc.base + rc.offAux0 + 32 * rc.regWords ≤ s.frontier

/-- Any bit-packed array of `N` entries of width `b` with `N * b ≤ n_max` fits in one auxiliary
region stride `auxRegionWords w n_max`. -/
theorem packedWords_le_auxRegionWords {N b w n_max : ℕ} (hw : 0 < w)
    (hnb : N * b ≤ n_max) :
    packedWords N b w ≤ auxRegionWords w n_max := by
  unfold packedWords auxRegionWords
  have hmod := Nat.mod_lt n_max hw
  have hdm := Nat.div_add_mod n_max w
  have hlt : N * b + w - 1 < w * (n_max / w + 2) := by
    rw [Nat.mul_add]
    omega
  have hdiv : (N * b + w - 1) / w ≤ n_max / w + 2 := (Nat.div_lt_of_lt_mul hlt).le
  omega

private theorem totalCubbies_succ_mul_cubbySize_le_nMax {c n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) :
    (totalCubbies n_max + 1) * cubbySize n_max ≤ n_max := by
  set F := SuccinctWhp.numBucketsWhp n_max
  set L := slabScale n_max
  set K := cubbySize n_max
  set δ := n_max / (F * (8 * L ^ 2))
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hK_eq : K = L ^ 6 := cubbySize_eq_slabScale_pow n_max
  have hFL12 := numFac_mul_scale_pow12_le hth
  have hL_ge : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  have hδ_gt : K ≤ 4 * δ := by
    rw [hK_eq]
    have hq : L ^ 9 ≤ δ := by
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos hF_pos (by positivity))).mpr ?_
      have h8L : 8 * L ^ 11 ≤ L * L ^ 11 := Nat.mul_le_mul_right _ (by omega)
      have hpow : L ^ 9 * (F * (8 * L ^ 2)) = F * (8 * L ^ 11) := by ring
      have hpow12 : F * (L * L ^ 11) = F * L ^ 12 := by ring
      exact hpow.symm ▸ (Nat.mul_le_mul_left F h8L).trans (hpow12 ▸ hFL12)
    have hp : L ^ 6 ≤ L ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have h4δ_le : 4 * δ ≤ n_max / F := by
    rw [show δ = (n_max / F) / (8 * L ^ 2) by
      unfold δ
      rw [Nat.div_div_eq_div_mul]]
    have h8 : 8 ≤ 8 * L ^ 2 := Nat.le_mul_of_pos_right 8 (pow_pos (slabScale_pos n_max) 2)
    have hd1 : (n_max / F) / (8 * L ^ 2) ≤ (n_max / F) / 8 := Nat.div_le_div_left h8 (by decide)
    have hd2 := Nat.mul_div_le (n_max / F) 8
    omega
  have hcap_le : cubbiesPerFac n_max * K ≤ n_max / F - 4 * δ := by
    unfold cubbiesPerFac
    exact Nat.div_mul_le_self _ _
  have hF_sub : totalCubbies n_max * K + F * (4 * δ) ≤ F * (n_max / F) := by
    unfold totalCubbies
    rw [Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.mul_le_mul_left F (by omega)
  have hF_div : F * (n_max / F) ≤ n_max := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hK_le : K ≤ F * (4 * δ) :=
    hδ_gt.trans (Nat.le_mul_of_pos_left (4 * δ) hF_pos)
  rw [Nat.add_mul, one_mul]
  omega

private theorem zone2Slots_eq_sub (n_max : ℕ) :
    n_max - totalCubbies n_max * cubbySize n_max = zone2Slots n_max := by
  unfold zone2Slots totalCubbies
  rw [Nat.mul_assoc]

/-- Constructs `SlotRouterEnv w (mkSlotRouterCtx c w n_max base)` in the large-capacity regime
`kickThreshold c ≤ n_max` when `n_max < 2 ^ w` and the `largeParams` arena fits in `w` bits. -/
theorem slotRouterEnv_mkSlotRouterCtx {c w n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + headerWords + hashTotalWords c w n_max + auxTotalWords w n_max)) :
    SlotRouterEnv w (mkSlotRouterCtx c w n_max base) := by
  have hell := sixtyFive_le_logLogFactor hth
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have hw : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    rw [hw0, pow_zero] at hn
    omega
  have hlog_lt : Nat.log 2 n_max < w := Nat.log_lt_of_lt_pow hn0 hn
  have hcub_sum := totalCubbies_succ_mul_cubbySize_le_nMax hth
  have hz1_le : (mkSlotRouterCtx c w n_max base).z1Slots ≤ n_max := by
    change totalCubbies n_max * cubbySize n_max ≤ n_max
    exact numFac_mul_cubbies_mul_cubbySize_le n_max
  obtain ⟨hcub_8e, hcub_pB, hz2_pB, hz2_6e, _, _⟩ := routerAuxBits_le_nMax hth
  have haux32 : auxTotalWords w n_max = 32 * auxRegionWords w n_max := rfl
  refine
    { w_eq := rfl, ell_ge := hell
      ell16_lt := by
        dsimp only [mkSlotRouterCtx]
        omega
      ptrB_pos := ptrBits_pos n_max, ptrB_le := ptrBits_le_w hw hn
      nMax_lt := nMax_lt_two_pow_ptrBits n_max, z1Slots_le := hz1_le
      cubbiesSucc_lt := hcub_sum.trans_lt hn
      offAux0_ge := by
        dsimp only [mkSlotRouterCtx]
        unfold offAuxRegion headerWords
        omega
      auxEnd_fits := hfit.of_le (by
        dsimp only [mkSlotRouterCtx]
        unfold offAuxRegion
        rw [← haux32]
        omega)
      reg_nMax_1 := packedWords_le_auxRegionWords hw (by
        dsimp only [mkSlotRouterCtx]
        omega)
      reg_cubbies_8e := packedWords_le_auxRegionWords hw hcub_8e
      reg_cubbies_ptrB := packedWords_le_auxRegionWords hw hcub_pB
      reg_z2Cap_ptrB := by
        change packedWords (n_max - totalCubbies n_max * cubbySize n_max) (ptrBits n_max) w ≤
          auxRegionWords w n_max
        rw [zone2Slots_eq_sub]
        exact packedWords_le_auxRegionWords hw hz2_pB
      reg_z2Cap_6e := by
        change packedWords (n_max - totalCubbies n_max * cubbySize n_max)
          (6 * Dynamic.logLogFactor n_max) w ≤ auxRegionWords w n_max
        rw [zone2Slots_eq_sub]
        exact packedWords_le_auxRegionWords hw hz2_6e }

/-- Distinct `AuxRegion` bit-packed arrays are disjoint in word memory. -/
theorem SlotRouterCtx.auxReg_disj {rc : SlotRouterCtx} {j₁ j₂ N₁ b₁ N₂ b₂ a : ℕ}
    (hne : j₁ ≠ j₂)
    (hp₁ : packedWords N₁ b₁ rc.w ≤ rc.regWords)
    (hp₂ : packedWords N₂ b₂ rc.w ≤ rc.regWords)
    (ha₁ : rc.base + rc.offReg j₁ ≤ a ∧ a < rc.base + rc.offReg j₁ + packedWords N₁ b₁ rc.w) :
    ¬(rc.base + rc.offReg j₂ ≤ a ∧ a < rc.base + rc.offReg j₂ + packedWords N₂ b₂ rc.w) := by
  unfold SlotRouterCtx.offReg at ha₁ ⊢
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : (j₁ + 1) * rc.regWords ≤ j₂ * rc.regWords := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, one_mul] at hm
    omega
  · have hm : (j₂ + 1) * rc.regWords ≤ j₁ * rc.regWords := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, one_mul] at hm
    omega

/-- Lifts `SlotRouterEnv w rc` to `IntrusiveDListPool.DListPoolEnv w rc.z2PoolCfg`. -/
theorem SlotRouterEnv.dListPoolEnv {w : ℕ} {rc : SlotRouterCtx} (henv : SlotRouterEnv w rc) :
    DListPoolEnv w rc.z2PoolCfg := by
  have hw := henv.w_pos
  have hz2_le : rc.z2Cap ≤ rc.nMax := Nat.sub_le _ _
  have hcub_le : rc.numCubbies ≤ rc.z1Slots :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hr6 : packedWords rc.numCubbies rc.ptrB rc.w ≤ rc.regWords :=
    henv.w_eq ▸ henv.reg_cubbies_ptrB
  have hr7 : packedWords rc.z2Cap rc.ptrB rc.w ≤ rc.regWords :=
    henv.w_eq ▸ henv.reg_z2Cap_ptrB
  have h64 := henv.offAux0_ge
  refine
    { w_eq := henv.w_eq
      w_pos := hw
      ptrBits_le := henv.ptrB_le
      cap_lt := hz2_le.trans_lt henv.nMax_lt
      numLists_le := (hcub_le.trans henv.z1Slots_le).trans_lt henv.nMax_lt |>.le
      disjoint := RegionsDisjoint.abutting rc.z2PoolCfg.region fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg,
            SlotRouterCtx.offReg] at hij <;>
          dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg, SlotRouterCtx.offReg] <;>
          omega
      fits := fun i => by
        fin_cases i
        · exact henv.base64_fits.of_le (by
            dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg]
            omega)
        · exact henv.base64_fits.of_le (by
            dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg]
            omega)
        · exact henv.auxEnd_fits.of_le (by
            dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg, SlotRouterCtx.offReg]
            omega)
        · exact henv.auxEnd_fits.of_le (by
            dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg, SlotRouterCtx.offReg]
            omega)
        · exact henv.auxEnd_fits.of_le (by
            dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg, SlotRouterCtx.offReg]
            omega)
        · exact henv.auxEnd_fits.of_le (by
            dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg, SlotRouterCtx.offReg]
            omega) }

/-- Recovers `rc.z2PoolCfg.Allocated s` from `SlotRouterPre w rc s`. -/
theorem SlotRouterPre.allocated {w : ℕ} {rc : SlotRouterCtx} {s : Memory.State}
    (hpre : SlotRouterPre w rc s) : rc.z2PoolCfg.Allocated s := by
  intro i
  have henv := hpre.1
  have h64 := henv.offAux0_ge
  have ha2 := hpre.2
  have hr6 := henv.w_eq ▸ henv.reg_cubbies_ptrB
  have hr7 := henv.w_eq ▸ henv.reg_z2Cap_ptrB
  fin_cases i <;>
    dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg, SlotRouterCtx.offReg] <;>
    omega

/-- Word-RAM program computing `rc.z2PoolCfg : DListPoolConfig`. -/
def z2PoolCfgProg (rc : SlotRouterCtx) : Memory.Prog DListPoolConfig := do
  let e6 ← pure (6 * rc.ell)
  let cubSz ← pure (1 <<< e6)
  let z1 ← pure (rc.numCubbies * cubSz)
  let cap ← pure (rc.nMax - z1)
  let o6 ← pure (rc.offAux0 + 6 * rc.regWords)
  let o7 ← pure (rc.offAux0 + 7 * rc.regWords)
  let o24 ← pure (rc.offAux0 + 24 * rc.regWords)
  let o25 ← pure (rc.offAux0 + 25 * rc.regWords)
  pure ⟨rc.base, rc.w, rc.ptrB, rc.numCubbies, cap, 2, 3, o6, o7, o24, o25⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `z2PoolCfgProg`. -/
theorem realizes_z2PoolCfg :
    Realizes .exact z2PoolCfgProg slotRouterCtxWords dListPoolConfigWords
      (fun w rc _ => SlotRouterEnv w rc) (fun _ _ => 0) := by
  unfold z2PoolCfgProg
  realize
  all_goals (
    have hw := h.w_pos
    have hEq := h.w_eq
    have h16e := h.ell16_lt
    have hpBw := h.ptrB_le
    have hn_pB := h.nMax_lt
    have hcub := h.cubbiesSucc_lt
    have h64 := h.offAux0_ge
    have hfit64 := h.base64_fits
    have hfitA := h.auxEnd_fits
    subst hEq
    unfold Fits at hfit64 hfitA
    have hw_pow := @Nat.lt_two_pow_self d.w
    have hn_w : d.nMax < 2 ^ d.w := hn_pB.trans_le (Nat.pow_le_pow_right two_pos hpBw)
    have h1_6e : (1 <<< (6 * d.ell)) = 2 ^ (6 * d.ell) := by rw [Nat.shiftLeft_eq, one_mul]
    have hz1_le : d.numCubbies * (1 <<< (6 * d.ell)) ≤ d.nMax := by
      rw [h1_6e]
      exact h.z1Slots_le
    have hcub_w : 2 ^ (6 * d.ell) < 2 ^ d.w :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt hcub
    have hz1_w : d.numCubbies * (1 <<< (6 * d.ell)) < 2 ^ d.w := by
      rw [h1_6e]
      exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hcub
    have hnum_w : d.numCubbies < 2 ^ d.w :=
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_lt
        ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hcub)
    try unfold Fits)
  all_goals first
    | (rw [h1_6e]
       exact hcub_w)
    | exact hz1_w
    | omega

/-- Client result of `z2PoolCfgProg rc` equals `rc.z2PoolCfg`. -/
theorem clientResult_z2PoolCfg (rc : SlotRouterCtx) (s : Memory.State) :
    (Memory.spec 0).clientResult s (z2PoolCfgProg rc) = rc.z2PoolCfg := by
  have h1_6e : (1 <<< (6 * rc.ell)) = 2 ^ (6 * rc.ell) := by rw [Nat.shiftLeft_eq, one_mul]
  unfold z2PoolCfgProg
  simp only [pure_bind, h1_6e]
  rfl

/-- Zero-cost framed triple for `z2PoolCfgProg rc`. -/
theorem framedTriple_z2PoolCfg {w : ℕ} {rc : SlotRouterCtx} {s : Memory.State} :
    Memory.FramedTriple w s (z2PoolCfgProg rc) 0 ∅ fun res s' =>
      res = rc.z2PoolCfg ∧ s' = s := by
  have h1_6e : (1 <<< (6 * rc.ell)) = 2 ^ (6 * rc.ell) := by rw [Nat.shiftLeft_eq, one_mul]
  unfold z2PoolCfgProg
  simp only [pure_bind, h1_6e]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- `O(1)` Word-RAM check whether `#(activeNodes rc.numCubbies z2Lists) < rc.z2Cap` (`1` = yes,
`0` = full). -/
def z2HasSlotQuotaGenProg (rc : SlotRouterCtx) : Memory.Prog ℕ := do
  let cfg ← z2PoolCfgProg rc
  hasQuotaProg cfg

/-- Uniform parameter-free `Realizes .exact` certificate for `z2HasSlotQuotaGenProg`. -/
theorem realizes_z2HasSlotQuotaGen :
    Realizes .exact z2HasSlotQuotaGenProg slotRouterCtxWords WordEncoding.encode
      (fun w rc _ => SlotRouterEnv w rc) (fun _ _ => 0) := by
  unfold z2HasSlotQuotaGenProg
  realize [realizes_z2PoolCfg, realizes_hasQuotaProg]
  all_goals first
    | exact h
    | (rw [clientResult_z2PoolCfg]
       exact h.dListPoolEnv)

/-- Framed specification of `z2HasSlotQuotaGenProg`: checks free Zone-2 slot quota under
`DListPoolRep rc.z2PoolCfg z2Lists s.mem` in cost at most `2` with empty frame `∅`, returning `1`
iff `#(activeNodes rc.numCubbies z2Lists) < rc.z2Cap` (otherwise `0`). -/
theorem z2HasSlotQuotaGenProg_framedTriple {w : ℕ} {rc : SlotRouterCtx} {z2Lists : ℕ → List ℕ}
    {s : Memory.State} (hpre : SlotRouterPre w rc s)
    (hrep : DListPoolRep rc.z2PoolCfg z2Lists s.mem) :
    Memory.FramedTriple w s (z2HasSlotQuotaGenProg rc) 2 ∅ fun r s' =>
      r = (if #(activeNodes rc.numCubbies z2Lists) < rc.z2Cap then 1 else 0) ∧ s' = s := by
  have hcfg : Memory.FramedTriple w s (z2PoolCfgProg rc) 0 ∅ fun res s' =>
      res = rc.z2PoolCfg ∧ s' = s := framedTriple_z2PoolCfg
  have hq : Memory.FramedTriple w s (hasQuotaProg rc.z2PoolCfg) 2 ∅ fun r s' =>
      r = (if #(activeNodes rc.numCubbies z2Lists) < rc.z2Cap then 1 else 0) ∧ s' = s :=
    framedTriple_hasQuotaProg hpre.1.dListPoolEnv hpre.allocated hrep
  unfold z2HasSlotQuotaGenProg
  framed_triple [hcfg, hq]

/-- Input record `(rc, fc, sPref)` for `allocPushZ2SlotGenProg`. -/
structure Z2PushInput where
  /-- Slot-router runtime context. -/
  rc : SlotRouterCtx
  /-- Owning cubby index `fc < rc.numCubbies`. -/
  fc : ℕ
  /-- Preferred intra-cubby slot `sPref < 2 ^ (6 * rc.ell)`. -/
  sPref : ℕ
deriving Repr, DecidableEq

/-- Explicit 10-word encoding of `Z2PushInput`. -/
word_enc_structure z2PushInputWords : Z2PushInput where
  rc : slotRouterCtxWords,
  fc : wordWords,
  sPref : wordWords

instance : WordEncoding Z2PushInput := ⟨10, z2PushInputWords⟩

/-- `O(1)` Word-RAM subroutine allocating a free Zone-2 slot `z2Idx < rc.z2Cap`, pushing it onto
the head of cubby `fc`'s spillover list, recording `z2SlotSPrefAt rc mem z2Idx = sPref`, and
returning `z2Idx`. -/
def allocPushZ2SlotGenProg (d : Z2PushInput) : Memory.Prog ℕ := do
  let rc := d.rc
  let cfg ← z2PoolCfgProg rc
  let z ← allocPushFrontProg ⟨cfg, d.fc⟩
  if z < cfg.cap then do
    let off23 ← pure (rc.offAux0 + 23 * rc.regWords)
    writePackedGenProg ((((rc.base, off23), (6 * rc.ell, rc.w)), z), d.sPref)
    pure z
  else pure 0

/-- Uniform parameter-free `Realizes .exact` certificate for `allocPushZ2SlotGenProg`. -/
theorem realizes_allocPushZ2SlotGen :
    Realizes .exact allocPushZ2SlotGenProg z2PushInputWords WordEncoding.encode
      (fun w d _ => SlotRouterEnv w d.rc) (fun _ _ => 0) := by
  unfold allocPushZ2SlotGenProg
  realize [realizes_z2PoolCfg, realizes_allocPushFrontProg, realizes_writePackedGen]
  all_goals (
    have henv := h
    have hw := h.w_pos
    have hEq := h.w_eq
    have h16e := h.ell16_lt
    have h64 := h.offAux0_ge
    have hfitA := h.auxEnd_fits
    have hr23 := h.reg_z2Cap_6e
    have hz2_lt : d.rc.z2Cap < 2 ^ d.rc.w :=
      ((Nat.sub_le _ _).trans_lt h.nMax_lt).trans_le
        (Nat.pow_le_pow_right two_pos (h.w_eq ▸ h.ptrB_le))
    simp only [clientResult_z2PoolCfg, SlotRouterCtx.z2PoolCfg, Fits] at *
    subst hEq
    have hw_lt : d.rc.w < 2 ^ d.rc.w := Nat.lt_two_pow_self)
  all_goals first
    | exact henv
    | exact henv.dListPoolEnv
    | (refine ⟨d.rc.z2Cap, rfl, hw, by omega, by assumption, ?_⟩
       omega)
    | omega

/-- `AuxRegion 23` (`rc.sPrefRegion`) is disjoint from `rc.z2PoolCfg.footprint`. -/
theorem sPrefRegion_disjoint_z2PoolCfg {w : ℕ} {rc : SlotRouterCtx}
    (henv : SlotRouterEnv w rc) {a : ℕ} (ha : a ∈ rc.sPrefRegion) :
    a ∉ rc.z2PoolCfg.footprint := by
  intro hfp
  rcases Set.mem_iUnion.mp hfp with ⟨i, hi⟩
  simp only [SlotRouterCtx.sPrefRegion, Set.mem_Ico] at ha hi
  have h64 := henv.offAux0_ge
  have hr6 := henv.w_eq ▸ henv.reg_cubbies_ptrB
  have hr7 := henv.w_eq ▸ henv.reg_z2Cap_ptrB
  have hr23 := henv.w_eq ▸ henv.reg_z2Cap_6e
  fin_cases i <;>
    dsimp only [DListPoolConfig.region, SlotRouterCtx.z2PoolCfg, SlotRouterCtx.offReg] at hi
  · unfold SlotRouterCtx.offReg at ha
    omega
  · unfold SlotRouterCtx.offReg at ha
    omega
  · exact SlotRouterCtx.auxReg_disj (by decide : 23 ≠ 6) hr23 hr6 ha hi
  · exact SlotRouterCtx.auxReg_disj (by decide : 23 ≠ 7) hr23 hr7 ha hi
  · exact SlotRouterCtx.auxReg_disj (by decide : 23 ≠ 24) hr23 hr7 ha hi
  · exact SlotRouterCtx.auxReg_disj (by decide : 23 ≠ 25) hr23 hr7 ha hi

/-- Framed specification of `allocPushZ2SlotGenProg`: allocates a free `z < rc.z2Cap`
(`z ∉ activeNodes rc.numCubbies z2Lists`), pushes `z` onto `z2Lists fc`, sets
`z2SlotSPrefAt rc s'.mem z = sPref` while framing `z2SlotSPrefAt` on all `z' ≠ z`, preserves
`DListPoolRep rc.z2PoolCfg`, `s.frontier`, and `Memory.WellFormed w`, within footprint
`rc.z2PoolCfg.footprint ∪ rc.sPrefRegion` and cost at most `31`. -/
theorem allocPushZ2SlotGenProg_framedTriple {w : ℕ} {rc : SlotRouterCtx}
    {z2Lists : ℕ → List ℕ} {s : Memory.State} (hpre : SlotRouterPre w rc s)
    (hwf : Memory.WellFormed w s) (hrep : DListPoolRep rc.z2PoolCfg z2Lists s.mem)
    {fc sPref : ℕ} (hfc : fc < rc.numCubbies) (hsPref : sPref < 2 ^ (6 * rc.ell))
    (hcap : #(activeNodes rc.numCubbies z2Lists) < rc.z2Cap) :
    Memory.FramedTriple w s (allocPushZ2SlotGenProg ⟨rc, fc, sPref⟩) 31
      (rc.z2PoolCfg.footprint ∪ rc.sPrefRegion) fun z s' =>
        z < rc.z2Cap ∧ z ∉ activeNodes rc.numCubbies z2Lists ∧
        z2SlotSPrefAt rc s'.mem z = sPref ∧
        (∀ z' < rc.z2Cap, z' ≠ z → z2SlotSPrefAt rc s'.mem z' = z2SlotSPrefAt rc s.mem z') ∧
        DListPoolRep rc.z2PoolCfg (Function.update z2Lists fc (z :: z2Lists fc)) s'.mem ∧
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' := by
  have henv := hpre.1
  have hw := henv.w_pos
  have hEq := henv.w_eq
  subst hEq
  have h6e_w : 6 * rc.ell ≤ rc.w := by
    have := henv.ell16_lt
    omega
  have hr23 : packedWords rc.z2Cap (6 * rc.ell) rc.w ≤ rc.regWords := henv.reg_z2Cap_6e
  have hcfg : Memory.FramedTriple rc.w s (z2PoolCfgProg rc) 0 ∅ fun res s' =>
      res = rc.z2PoolCfg ∧ s' = s := framedTriple_z2PoolCfg
  obtain ⟨z, s₁, -, -, hpush, hmod₁, hz_cap, hz_nact, hrep₁, hfr₁, hwf₁⟩ :=
    (framedTriple_allocPushFrontProg (a := ⟨rc.z2PoolCfg, fc⟩) henv.dListPoolEnv hwf
      hpre.allocated hrep hfc hcap).exists_eq
  have ha23 : rc.base + rc.offReg 23 + packedWords rc.z2Cap (6 * rc.ell) rc.w ≤ s₁.frontier := by
    have hfa := hpre.2
    unfold SlotRouterCtx.offReg
    omega
  obtain ⟨_, s₂, -, -, hwr, hmod₂, -, hs₂_eq⟩ :=
    (framedTriple_writePackedGen hw h6e_w hz_cap hwf₁ ha23 Set.Subset.rfl :
      Memory.FramedTriple rc.w s₁ (writePackedGenProg ((((rc.base, rc.offReg 23),
          (6 * rc.ell, rc.w)), z), sPref)) 4 rc.sPrefRegion fun r t =>
        r = () ∧ t = ⟨writePacked (rc.base + rc.offReg 23) (6 * rc.ell) rc.w s₁.mem z sPref,
          s₁.frontier⟩).exists_eq
  have hwf₂ : Memory.WellFormed rc.w s₂ := hs₂_eq ▸ wellFormed_writePacked h6e_w hwf₁
  have hs1_fp : ∀ a ∈ rc.z2PoolCfg.footprint, a < s₁.frontier := fun a ha =>
    let ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    hfr₁ ▸ (Set.mem_Ico.mp hi).2.trans_le (hpre.allocated i)
  have hrep₂ : DListPoolRep rc.z2PoolCfg (Function.update z2Lists fc (z :: z2Lists fc)) s₂.mem :=
    hrep₁.congr_mem hw fun a ha =>
      (hmod₂.mem_eq_of_not_mem (hs1_fp a ha)
        fun hsp => sPrefRegion_disjoint_z2PoolCfg henv hsp ha).symm
  have hsPref_new : z2SlotSPrefAt rc s₂.mem z = sPref :=
    hs₂_eq ▸ readPacked_writePacked_self _ _ _ _ _ hsPref
  have hsPref_other :
      ∀ z' < rc.z2Cap, z' ≠ z → z2SlotSPrefAt rc s₂.mem z' = z2SlotSPrefAt rc s.mem z' := by
    intro z' hz' hne
    dsimp only [z2SlotSPrefAt]
    rw [hs₂_eq, readPacked_writePacked_of_ne hw _ hne _]
    exact readPacked_congr hw (fun a ha =>
      hmod₁.mem_eq_of_not_mem (by
          have ha_lt := ha.2
          have := hpre.2
          unfold SlotRouterCtx.offReg at ha_lt
          omega)
        fun hfp => sPrefRegion_disjoint_z2PoolCfg henv ha hfp) hz'
  unfold allocPushZ2SlotGenProg
  dsimp only
  simp only [pure_bind]
  rw [← Set.empty_union (rc.z2PoolCfg.footprint ∪ rc.sPrefRegion),
    show (31 : ℕ) = 0 + (27 + (4 + 0)) by rfl]
  refine Memory.FramedTriple.bind (hcfg.mono le_rfl fun _ _ ⟨hcfg_eq, ht₁⟩ => ?_)
  rw [hcfg_eq, ht₁]
  refine Memory.FramedTriple.bind (hpush.mono le_rfl fun _ _ ⟨hz_eq, ht₂⟩ => ?_)
  rw [hz_eq, ht₂, ite_eq_left hz_cap]
  exact Memory.FramedTriple.bind_same (hwr.mono le_rfl fun _ _ ⟨_, ht₃⟩ => by
    rw [ht₃]
    exact Memory.FramedTriple.pure
      ⟨hz_cap, hz_nact, hsPref_new, hsPref_other, hrep₂, by rw [hs₂_eq, hfr₁], hwf₂⟩)

private theorem example_witness_arith {p : ℕ} (hp : 4096 ≤ p) :
    (1024 * p + 2) * 1 + 1041 - 1 < 1041 * (2 * p - 2) ∧
      64 + 32 * (2 * p) < 128 * p ∧ 2 < 1024 * p := by
  omega

private theorem example_witness_pre (ell k w : ℕ) (hell_ge : 65 ≤ ell) (hell6 : 6 * ell = k + 10)
    (hell16 : 16 * ell < w) (hk : 12 ≤ k) (hw : w = 1041) (hkw : k + 11 < w) :
    let rc : SlotRouterCtx := ⟨0, w, 2 ^ (k + 10) + 2, ell, k + 11, 64, 2 ^ (k + 1), 1⟩
    let s : Memory.State := ⟨fun _ => 0, 64 + 32 * 2 ^ (k + 1)⟩
    SlotRouterPre w rc s ∧ rc.z2Cap = 2 ∧ Memory.WellFormed w s := by
  let p : ℕ := 2 ^ k
  have hp_ge : 4096 ≤ p :=
    (by decide : 4096 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right two_pos hk)
  obtain ⟨hreg_mul, hfit_mul, h2_lt⟩ := example_witness_arith hp_ge
  have hk1 : 2 ^ (k + 1) = 2 * p := by rw [Nat.pow_succ, Nat.mul_comm]
  have hk10 : 2 ^ (k + 10) = 1024 * p := by
    rw [Nat.pow_add, Nat.mul_comm, show (2 ^ 10 : ℕ) = 1024 by decide]
  have hk11 : 2 ^ (k + 11) = 2 * 2 ^ (k + 10) := by
    rw [show k + 11 = (k + 10) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  let rc : SlotRouterCtx := ⟨0, w, 2 ^ (k + 10) + 2, ell, k + 11, 64, 2 ^ (k + 1), 1⟩
  have h128 : 128 * p = 2 ^ (k + 7) := by
    rw [show k + 7 = 7 + k by omega, Nat.pow_add, show (2 ^ 7 : ℕ) = 128 by decide]
  have hfitS : Fits w (64 + 32 * 2 ^ (k + 1)) := by
    rw [Fits, hk1]
    have hk7_lt : 2 ^ (k + 7) < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    rw [← h128] at hk7_lt
    exact hfit_mul.trans hk7_lt
  have hregN : packedWords (2 ^ (k + 10) + 2) 1 w ≤ 2 ^ (k + 1) := by
    unfold packedWords
    rw [hw, hk10, hk1]
    exact Nat.le_of_lt_succ (by
      have := Nat.div_lt_of_lt_mul hreg_mul
      omega)
  have hpw2 : ∀ N b, N * b ≤ 1040 → packedWords N b w ≤ 2 ^ (k + 1) := fun N b h => by
    unfold packedWords
    rw [hw, hk1]
    have hd : (N * b + 1041 - 1) / 1041 ≤ (1040 + 1040) / 1041 := Nat.div_le_div_right (by omega)
    exact (by omega : (N * b + 1041 - 1) / 1041 + 2 ≤ 3).trans (by omega)
  have hz1 : rc.z1Slots = 2 ^ (k + 10) := by
    change 1 * 2 ^ (6 * ell) = 2 ^ (k + 10)
    rw [one_mul, hell6]
  have hz2 : rc.z2Cap = 2 := by
    change 2 ^ (k + 10) + 2 - 1 * 2 ^ (6 * ell) = 2
    rw [one_mul, hell6, Nat.add_sub_cancel_left]
  obtain ⟨h8e, hpB, hz2pB, hz2_6e, hptr_pos, hptr_le⟩ :
      rc.numCubbies * (8 * rc.ell) ≤ 1040 ∧ rc.numCubbies * rc.ptrB ≤ 1040 ∧
        2 * rc.ptrB ≤ 1040 ∧ 2 * (6 * rc.ell) ≤ 1040 ∧ 0 < rc.ptrB ∧ rc.ptrB ≤ w := by
    dsimp only [rc]
    omega
  have henv : SlotRouterEnv w rc :=
    { w_eq := rfl, ell_ge := hell_ge, ell16_lt := hell16, ptrB_pos := hptr_pos,
      ptrB_le := hptr_le,
      nMax_lt := hk11.symm ▸ Nat.two_mul (2 ^ (k + 10)) ▸
        Nat.add_lt_add_left (hk10.symm ▸ h2_lt) (2 ^ (k + 10)),
      z1Slots_le := hz1.symm ▸ Nat.le_add_right (2 ^ (k + 10)) 2,
      cubbiesSucc_lt := (show (rc.numCubbies + 1) * 2 ^ (6 * rc.ell) = 2 ^ (k + 11) by
        dsimp only [rc]
        rw [hell6, hk11, show (1 + 1 : ℕ) = 2 by rfl]).trans_lt
        (Nat.pow_lt_pow_right Nat.one_lt_two hkw),
      offAux0_ge := le_rfl, auxEnd_fits := hfitS, reg_nMax_1 := hregN,
      reg_cubbies_8e := hpw2 _ _ h8e, reg_cubbies_ptrB := hpw2 _ _ hpB,
      reg_z2Cap_ptrB := hz2 ▸ hpw2 _ _ hz2pB,
      reg_z2Cap_6e := hz2 ▸ hpw2 _ _ hz2_6e }
  exact ⟨⟨henv, le_rfl⟩, hz2, ⟨hfitS, fun _ => Nat.two_pow_pos _⟩⟩

/-- Witness existence for `SlotRouterPre`, yielding `w`, `rc`, and zeroed `s` with
`rc.z2Cap = 2`, `rc.numCubbies = 1`, `3 ≤ 6 * rc.ell`, empty `DListPoolRep`, and
`Memory.WellFormed w s`. -/
theorem SlotRouterPre.exists_witness :
    ∃ (w : ℕ) (rc : SlotRouterCtx) (s : Memory.State),
      SlotRouterPre w rc s ∧ rc.z2Cap = 2 ∧ rc.numCubbies = 1 ∧ 3 ≤ 6 * rc.ell ∧
      DListPoolRep rc.z2PoolCfg (fun _ => []) s.mem ∧ Memory.WellFormed w s := by
  obtain ⟨hpre, hz2, hwf⟩ :=
    example_witness_pre 65 380 1041 le_rfl (by decide) (by decide) (by decide) rfl (by decide)
  refine ⟨1041, _, _, hpre, hz2, rfl, by decide, ?_, hwf⟩
  exact DListPoolRep.of_zero hpre.1.w_pos fun _ _ => rfl

private example :
    ∃ (w : ℕ) (rc : SlotRouterCtx) (s : Memory.State),
      SlotRouterPre w rc s ∧
      DListPoolRep rc.z2PoolCfg (fun _ => []) s.mem ∧
      Memory.FramedTriple w s (z2HasSlotQuotaGenProg rc) 2 ∅
        (fun r s' => r = 1 ∧ s' = s) ∧
      Memory.FramedTriple w s (allocPushZ2SlotGenProg ⟨rc, 0, 5⟩) 31
        (rc.z2PoolCfg.footprint ∪ rc.sPrefRegion)
        (fun z s' => z < rc.z2Cap ∧ z2SlotSPrefAt rc s'.mem z = 5) := by
  obtain ⟨w, rc, s, hpre, hz2, hcub, hell3, hrep, hwf⟩ := SlotRouterPre.exists_witness
  have hact0 : activeNodes rc.numCubbies (fun _ => []) = ∅ := by
    ext x
    simp only [activeNodes, Finset.mem_biUnion, Finset.mem_range, List.toFinset_nil,
      Finset.notMem_empty, and_false, exists_false]
  have hq := z2HasSlotQuotaGenProg_framedTriple hpre hrep
  have hsPref_lt : 5 < 2 ^ (6 * rc.ell) :=
    (by decide : 5 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos hell3)
  have hp := allocPushZ2SlotGenProg_framedTriple hpre hwf hrep (fc := 0) (sPref := 5)
    (by omega) hsPref_lt (by
      rw [hact0, hz2, Finset.card_empty]
      decide)
  exact ⟨w, rc, s, hpre, hrep,
    hq.mono le_rfl fun _ _ ⟨hr, hs⟩ => by
      rw [hact0, hz2, Finset.card_empty] at hr
      exact ⟨hr, hs⟩,
    hp.mono le_rfl fun _ _ ⟨hz, _, hsp, _⟩ => ⟨hz, hsp⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
