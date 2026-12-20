/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2Conc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Basic
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Regime Memory-Map Geometry and Schedule Nibble Bounds

This module establishes the concrete `AuxRegion` and Zone-2 directory bit-budget geometry,
`SlotMeta` page slicing and frozen rehash snapshot containment bounds, and iterated-logarithm
nibble-overhead bounds for the large-capacity quotiented `k`-kick tree (`kickThreshold c ≤ n_max`)
([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 4.1–4.3 and 5.1–5.3).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bfr`, `auxRegionWords`, `totalCubbies`,
  `ptrBits`, `z2PageCells`, `maxZ2Pages`, `vbaPageBits`, `vbaSlicePages`, `vbaSlice012Words`,
  `rehashSnapWords`, `rehashSnapOff`: memory-map geometry constants for `largeParams`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.routerAuxBits_le_nMax`,
  `zone2Slots_mul_slabScale_sq_le`, `z2Buckets_mul_ptrBits_le`, `maxZ2Pages_mul_cells_le`,
  `z2MetaClasses_mul_ptrBits_le`: per-slot, per-cubby, scratch, and Zone-2 directory
  bit-packed arrays fit within `n_max`-bit (or `n_max / 2`-bit) budgets.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.vbaSlicePages_bounds`,
  `vbaSlice012Words_le`, `vbaSlicePages_lt_two_pow_bfr`, `rehashSnap_bounds`: `SlotMeta` page
  slicing and frozen rehash snapshot containment in `SlotMeta` or `Seeds 64..`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.binExp_cubbyKickParams_ge_six`,
  `two_mul_five_nibbleSize_le`, `thirteen_mul_five_nibbleSize_singleton_le`: schedule nibble
  overhead bounds for `cubbyKickParams`.

## Implementation notes

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bfr_pos`, `ptrBits_pos`,
  `nMax_lt_two_pow_ptrBits`, `ptrBits_le_w`, `ptrBits_le_two_mul_slabScale`: width positivity and
  pointer bit-width bounds.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

/-! ### 1. Memory-map constants, bit-budget geometry, and schedule nibble bounds -/

/-- Four-Russians lookup slab bit-width `max 8 (⌊log₂ n_max⌋ / 64)`. -/
@[expose] def bfr (n_max : ℕ) : ℕ :=
  max 8 (Nat.log 2 n_max / 64)

/-- Positivity `0 < bfr n_max`. -/
theorem bfr_pos (n_max : ℕ) : 0 < bfr n_max :=
  Nat.lt_of_lt_of_le (by decide) (le_max_left 8 _)

/-- Word budget `n_max / w + 4` of a single `n_max`-bit word-aligned auxiliary metadata region. -/
@[expose] def auxRegionWords (w n_max : ℕ) : ℕ :=
  n_max / w + 4

/-- Total number `SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max` of Zone-1 cubbies across
all facilities. -/
@[expose] def totalCubbies (n_max : ℕ) : ℕ :=
  SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max

/-- Bit width `⌊log₂ n_max⌋ + 1` of physical slot pointers (`1 + slot ≤ n_max < 2 ^ ptrBits`). -/
@[expose] def ptrBits (n_max : ℕ) : ℕ :=
  Nat.log 2 n_max + 1

/-- Cell count `2 ^ (6 * logLogFactor n_max + 2) = 4 * (slabScale n_max) ^ 6` per `Z2_dir` page.
-/
@[expose] def z2PageCells (n_max : ℕ) : ℕ :=
  2 ^ (6 * Dynamic.logLogFactor n_max + 2)

/-- Maximum `Z2_dir` pages `n_max / (2 * z2PageCells n_max * ptrBits n_max)` in `AuxRegion 30`.
-/
@[expose] def maxZ2Pages (n_max : ℕ) : ℕ :=
  n_max / (2 * z2PageCells n_max * ptrBits n_max)

/-- Bit capacity `2 ^ (3 * ell)` of each `SlotMeta` page. -/
@[expose] def vbaPageBits (ell : ℕ) : ℕ :=
  2 ^ (3 * ell)

/-- Page capacity `(metaLen p * metaBits p) / (8 * vbaPageBits ell)` of each of the 3
`VarBitArray` instances (`instIdx = 0, 1, 2`) inside `SlotMeta`, leaving the upper `5 / 8` of
`SlotMeta` free as word-aligned frozen-snapshot scratch during in-place rehash. -/
@[expose] def vbaSlicePages (p : KickTreeParams) (ell : ℕ) : ℕ :=
  (metaLen p * metaBits p) / (8 * vbaPageBits ell)

/-- Word span `((3 * vbaSlicePages p ell) * vbaPageBits ell) / p.w + 2` occupied by `VarBitArray`
instances `0, 1, 2` at the start of `SlotMeta`. -/
@[expose] def vbaSlice012Words (p : KickTreeParams) (ell : ℕ) : ℕ :=
  ((3 * vbaSlicePages p ell) * vbaPageBits ell) / p.w + 2

/-- Total word count `headerWords + auxTotalWords w n_max + occWords p + vbaSlice012Words p ell`
of the word-aligned frozen metadata snapshot saved before an in-place rehash attempt. -/
@[expose] def rehashSnapWords (c U V w k n_max : ℕ) : ℕ :=
  let p := largeParams c U V w k n_max
  let ell := Dynamic.logLogFactor n_max
  headerWords + auxTotalWords w n_max + occWords p + vbaSlice012Words p ell

/-- Word offset of the frozen metadata snapshot during an in-place rehash attempt: placed in the
unused tail of `SlotMeta` after `vbaSlice012Words` whenever `metaWords` has room, and otherwise
(only on ultra-wide machines where `65536 * n_max` is small relative to `w`) in the unused seed
region `Seeds 64..`. -/
@[expose] def rehashSnapOff (c U V w k n_max : ℕ) : ℕ :=
  let p := largeParams c U V w k n_max
  let ell := Dynamic.logLogFactor n_max
  if vbaSlice012Words p ell + rehashSnapWords c U V w k n_max ≤ metaWords p then
    offMeta p + vbaSlice012Words p ell
  else
    headerWords + 64 * seedSpace c w n_max

/-- Positivity `0 < ptrBits n_max`. -/
theorem ptrBits_pos (n_max : ℕ) : 0 < ptrBits n_max :=
  Nat.succ_pos _

/-- Strict power bound `n_max < 2 ^ ptrBits n_max`. -/
theorem nMax_lt_two_pow_ptrBits (n_max : ℕ) : n_max < 2 ^ ptrBits n_max :=
  Nat.lt_pow_succ_log_self Nat.one_lt_two n_max

/-- When `0 < w` and `n_max < 2 ^ w`, physical pointer width fits in one word (`ptrBits ≤ w`). -/
theorem ptrBits_le_w {w n_max : ℕ} (hw : 0 < w) (hn : n_max < 2 ^ w) :
    ptrBits n_max ≤ w := by
  have hlt : Nat.log 2 n_max < w := by
    rcases eq_or_ne n_max 0 with rfl | hn0
    · exact hw
    · exact Nat.log_lt_of_lt_pow hn0 hn
  unfold ptrBits
  omega

/-- Unconditional bound `ptrBits n_max ≤ 2 * slabScale n_max` for all `n_max : ℕ`. -/
theorem ptrBits_le_two_mul_slabScale (n_max : ℕ) :
    ptrBits n_max ≤ 2 * slabScale n_max := by
  have hpos : 0 < slabScale n_max := Nat.two_pow_pos _
  have hle := SuccinctWhp.log_le_scaleWhp n_max
  unfold ptrBits
  omega

private theorem sixtyFour_le_slabScale {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    64 ≤ slabScale n_max :=
  (by decide : 64 ≤ 64000000000000000000).trans (le_slabScale_of_kickThreshold hth)

private theorem z2PageCells_eq (n_max : ℕ) :
    z2PageCells n_max = 4 * (slabScale n_max) ^ 6 := by
  unfold z2PageCells slabScale
  rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 6]
  ring

/-- Above `kickThreshold c`, `zone2Slots n_max * (slabScale n_max) ^ 2 ≤ n_max`. -/
theorem zone2Slots_mul_slabScale_sq_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    zone2Slots n_max * (slabScale n_max) ^ 2 ≤ n_max := by
  have hFL12 := numFac_mul_scale_pow12_le hth
  have hL_ge := sixtyFour_le_slabScale hth
  set F := SuccinctWhp.numBucketsWhp n_max
  set L := slabScale n_max
  set K := cubbySize n_max
  have hF_pos : 0 < F := Nat.two_pow_pos _
  have hK_pos : 0 < K := Nat.two_pow_pos _
  have hdiv_F := Nat.div_add_mod n_max F
  have hmod_F : n_max % F < F := Nat.mod_lt n_max hF_pos
  set qF := n_max / F
  set δ := deltaFac n_max
  have hhalf1 : 2 * (F * (4 * δ) * L ^ 2) ≤ n_max :=
    calc 2 * (F * (4 * δ) * L ^ 2)
        = (n_max / (F * (8 * L ^ 2))) * (F * (8 * L ^ 2)) := by
          unfold δ deltaFac
          ring
      _ ≤ n_max := Nat.div_mul_le_self _ _
  have hcf_rem : (qF - 4 * δ) - cubbiesPerFac n_max * K < K := by
    have hd : K * cubbiesPerFac n_max + (qF - 4 * δ) % K = qF - 4 * δ :=
      Nat.div_add_mod (qF - 4 * δ) K
    have hm := Nat.mod_lt (qF - 4 * δ) hK_pos
    rw [Nat.mul_comm] at hd
    omega
  have hz2_ub : zone2Slots n_max ≤ F + F * (4 * δ) + F * K := by
    change n_max - F * cubbiesPerFac n_max * K ≤ _
    have h3 : F * qF ≤ F * (cubbiesPerFac n_max * K + K + 4 * δ) :=
      Nat.mul_le_mul_left F (by omega)
    have h4 : F * (cubbiesPerFac n_max * K + K + 4 * δ) =
        F * cubbiesPerFac n_max * K + F * K + F * (4 * δ) := by ring
    omega
  have hhalf2 : 2 * (F * L ^ 2 + F * L ^ 8) ≤ n_max :=
    calc 2 * (F * L ^ 2 + F * L ^ 8)
        ≤ 2 * (F * L ^ 11 + F * L ^ 11) := by
          gcongr <;> omega
      _ = F * (4 * L ^ 11) := by ring
      _ ≤ F * (L * L ^ 11) := by
          gcongr
          omega
      _ = F * L ^ 12 := by ring
      _ ≤ n_max := hFL12
  have hmul2 : 2 * (zone2Slots n_max * L ^ 2) ≤ 2 * n_max :=
    calc 2 * (zone2Slots n_max * L ^ 2)
        ≤ 2 * ((F + F * (4 * δ) + F * K) * L ^ 2) := by gcongr
      _ = 2 * (F * (4 * δ) * L ^ 2) + 2 * (F * L ^ 2 + F * L ^ 8) := by
          rw [show K = L ^ 6 from cubbySize_eq_slabScale_pow n_max]
          ring
      _ ≤ n_max + n_max := by gcongr
      _ = 2 * n_max := (Nat.two_mul n_max).symm
  omega

/-- Above `kickThreshold c`, Zone-2 bucket directory pointers `(4 * numZ2Buckets n_max) *
ptrBits n_max` fit in `n_max` bits. -/
theorem z2Buckets_mul_ptrBits_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (4 * numZ2Buckets n_max) * ptrBits n_max ≤ n_max := by
  have hL_ge := sixtyFour_le_slabScale hth
  have hpB_L := ptrBits_le_two_mul_slabScale n_max
  set L := slabScale n_max
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hz2B_L2 : numZ2Buckets n_max * L ^ 2 ≤ 4 * n_max :=
    numZ2Buckets_mul_slabScale_sq_le (by omega)
  have h32_L : 32 * ptrBits n_max ≤ L ^ 2 := by nlinarith
  have hmul8 : 8 * ((4 * numZ2Buckets n_max) * ptrBits n_max) ≤ 8 * n_max :=
    ((by ring : _ = numZ2Buckets n_max * (32 * ptrBits n_max)).le.trans
      ((Nat.mul_le_mul_left _ h32_L).trans hz2B_L2)).trans (by omega)
  omega

/-- The Zone-2 directory cell pool `(maxZ2Pages n_max * z2PageCells n_max) * ptrBits n_max` fits
in `n_max / 2` bits. -/
theorem maxZ2Pages_mul_cells_le (n_max : ℕ) :
    (maxZ2Pages n_max * z2PageCells n_max) * ptrBits n_max ≤ n_max / 2 := by
  unfold maxZ2Pages
  refine (Nat.le_div_iff_mul_le two_pos).mpr ?_
  calc (n_max / (2 * z2PageCells n_max * ptrBits n_max) * z2PageCells n_max * ptrBits n_max) * 2
      = (n_max / (2 * z2PageCells n_max * ptrBits n_max)) *
          (2 * z2PageCells n_max * ptrBits n_max) := by ring
    _ ≤ n_max := Nat.div_mul_le_self _ _

private theorem eight_mul_logLogFactor_lt_slabScale {n_max : ℕ}
    (hell : 6 ≤ Dynamic.logLogFactor n_max) :
    8 * Dynamic.logLogFactor n_max < slabScale n_max := by
  have h : ∀ m : ℕ, 6 ≤ m → 8 * m < 2 ^ m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h8 : 8 ≤ 2 ^ k := (by decide : 8 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos hk)
      rw [Nat.pow_succ]
      omega
  exact h (Dynamic.logLogFactor n_max) hell

/-- Above `kickThreshold c`, Zone-2 per-class page headers
`((2 * logLogFactor n_max + 1) * (maxZ2Pages n_max + 1)) * ptrBits n_max` fit in `n_max` bits. -/
theorem z2MetaClasses_mul_ptrBits_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    ((2 * Dynamic.logLogFactor n_max + 1) * (maxZ2Pages n_max + 1)) * ptrBits n_max ≤ n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have hL_ge := sixtyFour_le_slabScale hth
  have hpB_L := ptrBits_le_two_mul_slabScale n_max
  set ell := Dynamic.logLogFactor n_max
  set L := slabScale n_max
  have hmp_pB : maxZ2Pages n_max * ptrBits n_max ≤ n_max / (8 * L ^ 6) := by
    unfold maxZ2Pages
    rw [z2PageCells_eq]
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    exact (by ring : _ = (n_max / (2 * (4 * L ^ 6) * ptrBits n_max)) *
      (2 * (4 * L ^ 6) * ptrBits n_max)).le.trans (Nat.div_mul_le_self _ _)
  have h2e_L : 2 * ell + 1 ≤ L := by
    have := eight_mul_logLogFactor_lt_slabScale (n_max := n_max) (by omega)
    omega
  have hL6 : L ≤ L ^ 6 := Nat.le_self_pow (by decide : 6 ≠ 0) L
  have hterm1 : (2 * ell + 1) * (maxZ2Pages n_max * ptrBits n_max) ≤ n_max / 2 :=
    (Nat.le_div_iff_mul_le two_pos).mpr <|
      (((Nat.mul_le_mul_right 2 (Nat.mul_le_mul h2e_L hmp_pB)).trans_eq
          (by ring : L * (n_max / (8 * L ^ 6)) * 2 = n_max / (8 * L ^ 6) * (2 * L))).trans
        (Nat.mul_le_mul_left _ (by omega : 2 * L ≤ 8 * L ^ 6))).trans
        (Nat.div_mul_le_self _ _)
  have hterm2 : (2 * ell + 1) * ptrBits n_max ≤ n_max / 2 :=
    (Nat.le_div_iff_mul_le two_pos).mpr <|
      ((Nat.mul_le_mul_right 2 (Nat.mul_le_mul h2e_L hpB_L)).trans_eq
          (by ring : L * (2 * L) * 2 = L ^ 2 * 4)).trans
        (((Nat.mul_le_mul_left (L ^ 2) (by omega : 4 ≤ L)).trans_eq
            (by ring : L ^ 2 * L = L ^ 3)).trans
          ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 12)).trans
            (slabScale_pow12_le_nMax hth)))
  rw [show ((2 * ell + 1) * (maxZ2Pages n_max + 1)) * ptrBits n_max =
    (2 * ell + 1) * (maxZ2Pages n_max * ptrBits n_max) + (2 * ell + 1) * ptrBits n_max by ring]
  omega

/-- Above `kickThreshold c`, per-cubby, Zone-2 slot, facility, and scratch bit-packed arrays
fit inside a single `n_max`-bit `AuxRegion`. -/
theorem routerAuxBits_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let ell := Dynamic.logLogFactor n_max
    let pB := ptrBits n_max
    totalCubbies n_max * (8 * ell) ≤ n_max ∧
      totalCubbies n_max * pB ≤ n_max ∧
      zone2Slots n_max * pB ≤ n_max ∧
      zone2Slots n_max * (6 * ell) ≤ n_max ∧
      SuccinctWhp.numBucketsWhp n_max * pB ≤ n_max ∧
      (z2PageCells n_max + z2CapKick c n_max + 2) * pB ≤ n_max := by
  intro ell pB
  have hell := sixtyFive_le_logLogFactor hth
  have hL_ge := sixtyFour_le_slabScale hth
  have hpB_L := ptrBits_le_two_mul_slabScale n_max
  set L := slabScale n_max
  have h8e_L : 8 * ell < L := eight_mul_logLogFactor_lt_slabScale (by omega)
  have hcub_K : totalCubbies n_max * L ^ 6 ≤ n_max := by
    rw [← cubbySize_eq_slabScale_pow]
    exact numFac_mul_cubbies_mul_cubbySize_le n_max
  have h2L_L2 : 2 * L ≤ L ^ 2 := by
    nlinarith
  have hpB_L2 : pB ≤ L ^ 2 := hpB_L.trans h2L_L2
  have hL2_L6 : L ^ 2 ≤ L ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hz2_L2 : zone2Slots n_max * L ^ 2 ≤ n_max := zone2Slots_mul_slabScale_sq_le hth
  refine ⟨
    (Nat.mul_le_mul_left _ ((by omega : 8 * ell ≤ L).trans
      (Nat.le_self_pow (by decide : 6 ≠ 0) L))).trans hcub_K,
    (Nat.mul_le_mul_left _ (hpB_L2.trans hL2_L6)).trans hcub_K,
    (Nat.mul_le_mul_left _ hpB_L2).trans hz2_L2,
    (Nat.mul_le_mul_left _ ((by omega : 6 * ell ≤ 2 * L).trans h2L_L2)).trans hz2_L2,
    (Nat.mul_le_mul_left _ (hpB_L2.trans (Nat.pow_le_pow_right (by omega) (by decide)))).trans
      (numFac_mul_scale_pow12_le hth),
    ?_⟩
  have hsum_L7 : z2PageCells n_max + z2CapKick c n_max + 2 ≤ L ^ 7 := by
    rw [z2PageCells_eq]
    have hz2Cap : z2CapKick c n_max ≤ L ^ 6 := (z2CapKick_le_slabScale_sq hth).trans hL2_L6
    have h1_6 : 2 ≤ L ^ 6 := (by decide : 2 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left (by omega) 6)
    exact ((by omega : 4 * L ^ 6 + z2CapKick c n_max + 2 ≤ 6 * L ^ 6).trans
      (Nat.mul_le_mul_right _ (by omega : 6 ≤ L))).trans_eq (by ring)
  exact ((Nat.mul_le_mul hsum_L7 hpB_L2).trans_eq (by ring)).trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 9 ≤ 12)).trans (slabScale_pow12_le_nMax hth))

/-- Slicing `SlotMeta` across `instIdx ∈ {0, 1, 2}` fits within `metaWords p`, and in `largeParams`
each slice provides at least `8192 * ((n_max * metaBits p) / vbaPageBits ell)` pages. -/
theorem vbaSlicePages_bounds {c U V w k n_max : ℕ} :
    let p := largeParams c U V w k n_max
    let ell := Dynamic.logLogFactor n_max
    (∀ instIdx < 3,
      ((instIdx + 1) * vbaSlicePages p ell) * vbaPageBits ell ≤ metaLen p * metaBits p) ∧
    (0 < w → ∀ instIdx < 3,
      (((instIdx + 1) * vbaSlicePages p ell) * vbaPageBits ell) / w + 2 ≤ metaWords p) ∧
    8192 * ((n_max * metaBits p) / vbaPageBits ell) ≤ vbaSlicePages p ell := by
  intro p ell
  have hbits : ∀ instIdx < 3,
      ((instIdx + 1) * vbaSlicePages p ell) * vbaPageBits ell ≤ metaLen p * metaBits p := by
    intro instIdx hi
    unfold vbaSlicePages
    calc ((instIdx + 1) * ((metaLen p * metaBits p) / (8 * vbaPageBits ell))) * vbaPageBits ell
        ≤ (8 * ((metaLen p * metaBits p) / (8 * vbaPageBits ell))) * vbaPageBits ell := by
          gcongr
          omega
      _ = ((metaLen p * metaBits p) / (8 * vbaPageBits ell)) * (8 * vbaPageBits ell) := by ring
      _ ≤ metaLen p * metaBits p := Nat.div_mul_le_self _ _
  refine ⟨hbits, fun hw instIdx hi => ?_, ?_⟩
  · have hbi := hbits instIdx hi
    unfold metaWords BitPackedArray.packedWords
    change _ / w + 2 ≤ (metaLen p * metaBits p + w - 1) / w + 2
    gcongr
    omega
  · unfold vbaSlicePages
    change _ ≤ (65536 * n_max * metaBits p) / (8 * vbaPageBits ell)
    set sP := vbaPageBits ell
    have hsP_pos : 0 < sP := Nat.two_pow_pos _
    refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
    calc 8192 * ((n_max * metaBits p) / sP) * (8 * sP)
        = 65536 * (((n_max * metaBits p) / sP) * sP) := by ring
      _ ≤ 65536 * (n_max * metaBits p) := Nat.mul_le_mul_left 65536 (Nat.div_mul_le_self _ _)
      _ = 65536 * n_max * metaBits p := by ring

/-- Word-span bound `vbaSlice012Words p ell ≤ 3 * ((metaLen p * metaBits p) / (8 * p.w)) + 4`. -/
theorem vbaSlice012Words_le {p : KickTreeParams} {ell : ℕ} (hw : 0 < p.w) :
    vbaSlice012Words p ell ≤ 3 * ((metaLen p * metaBits p) / (8 * p.w)) + 4 := by
  set S := metaLen p * metaBits p
  set Qw := S / (8 * p.w)
  unfold vbaSlice012Words vbaSlicePages
  change ((3 * (S / (8 * vbaPageBits ell))) * vbaPageBits ell) / p.w + 2 ≤ 3 * Qw + 4
  have hbits' : (3 * (S / (8 * vbaPageBits ell))) * vbaPageBits ell ≤ (3 * S) / 8 := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr ?_
    calc (3 * (S / (8 * vbaPageBits ell))) * vbaPageBits ell * 8
        = 3 * ((S / (8 * vbaPageBits ell)) * (8 * vbaPageBits ell)) := by ring
      _ ≤ 3 * S := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self _ _)
  have hdiv3 : ((3 * S) / 8) / p.w ≤ 3 * Qw + 2 := by
    rw [Nat.div_div_eq_div_mul]
    have hrem := Nat.mod_lt S (Nat.mul_pos (by decide : 0 < 8) hw)
    have hdm := Nat.div_add_mod S (8 * p.w)
    refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    dsimp only [Qw]
    nlinarith
  have hle2 := (Nat.div_le_div_right hbits').trans hdiv3
  omega

/-- On ultra-wide machines where `metaWords p < vbaSlice012Words p ell + rehashSnapWords`,
`rehashSnapWords` is at most `512` and fits in the unused seed tail `Seeds 64..`. -/
private theorem rehashSnap_in_seeds_of_overflow {c U V w k n_max : ℕ} (hw : 0 < w)
    (hroom : ¬(vbaSlice012Words (largeParams c U V w k n_max) (Dynamic.logLogFactor n_max) +
      rehashSnapWords c U V w k n_max ≤ metaWords (largeParams c U V w k n_max))) :
    headerWords + 64 * seedSpace c w n_max + rehashSnapWords c U V w k n_max ≤
      headerWords + hashTotalWords c w n_max := by
  set p := largeParams c U V w k n_max
  set ell := Dynamic.logLogFactor n_max
  set sWords := rehashSnapWords c U V w k n_max
  set S := metaLen p * metaBits p
  have hS_ge : 65536 * n_max ≤ S := Nat.le_mul_of_pos_right _ (le_max_right _ 1 : 1 ≤ metaBits p)
  set Qw := S / (8 * w)
  have hmw_ge : 8 * Qw + 2 ≤ metaWords p :=
    Nat.add_le_add_right
      (((Nat.mul_div_le (S / w) 8).trans_eq' (by
        dsimp only [Qw]
        rw [Nat.mul_comm 8 w, ← Nat.div_div_eq_div_mul])).trans
        (Nat.div_le_div_right (by omega : S ≤ S + w - 1))) 2
  have hvba_le4 : vbaSlice012Words p ell ≤ 3 * Qw + 4 := vbaSlice012Words_le hw
  have hnw_le : n_max / w ≤ Qw / 8192 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 8192)).mpr
      ((Nat.le_div_iff_mul_le (by positivity)).mpr <|
        ((by ring : _ = 65536 * (n_max / w * w)).le.trans
          (Nat.mul_le_mul_left 65536 (Nat.div_mul_le_self n_max w))).trans hS_ge)
  have hocc_le : occWords p ≤ 4 * (Qw / 8192) + 7 := by
    have hdm := Nat.div_add_mod n_max w
    have hrem := Nat.mod_lt n_max hw
    have h4m : 4 * n_max + w ≤ w * (4 * (n_max / w) + 5) := by nlinarith
    have h4n : (4 * n_max * 1 + w - 1) / w ≤ 4 * (n_max / w) + 5 :=
      (Nat.div_lt_of_lt_mul (by omega)).le
    have h4q := Nat.mul_le_mul_left 4 hnw_le
    change (4 * n_max * 1 + w - 1) / w + 2 ≤ _
    omega
  have hsW_le : sWords ≤ 3 * Qw + 36 * (Qw / 8192) + 203 := by
    have := Nat.mul_le_mul_left 32 hnw_le
    change 64 + 32 * (n_max / w + 4) + occWords p + vbaSlice012Words p ell ≤ _
    omega
  have hQw_lt : Qw < 8192 := by
    have hsum_gt : metaWords p < vbaSlice012Words p ell + sWords := Nat.lt_of_not_ge hroom
    have := Nat.div_mul_le_self Qw 8192
    omega
  rw [Nat.div_eq_of_lt hQw_lt] at hsW_le
  have hseed_ge : 5 ≤ seedSpace c w n_max := by
    unfold seedSpace Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation.space
      Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation.topWords
      Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation.botWords
      BitPackedArray.packedWords
    generalize (_ / w) = q1
    generalize (_ / w) = q2
    omega
  have hnum_ge : 220 ≤ numHashSeeds c := by
    unfold numHashSeeds
    omega
  have hrem_seeds : sWords ≤ (numHashSeeds c - 64) * seedSpace c w n_max :=
    (by omega : sWords ≤ 512).trans
      ((by decide : 512 ≤ 156 * 5).trans (Nat.mul_le_mul (by omega) hseed_ge))
  unfold hashTotalWords
  rw [← Nat.add_sub_of_le (by omega : 64 ≤ numHashSeeds c), Nat.add_mul, ← Nat.add_assoc]
  exact Nat.add_le_add_left hrem_seeds _

/-- For all positive word widths `0 < w`, the frozen rehash snapshot
`[rehashSnapOff, rehashSnapOff + rehashSnapWords)` lies inside `totalSpace p`, either in the
`SlotMeta` tail `[offMeta p + vbaSlice012Words p ell, offMeta p + metaWords p)` or in the unused
seed tail `[headerWords + 64 * seedSpace c w n_max, headerWords + hashTotalWords c w n_max)`. -/
theorem rehashSnap_bounds {c U V w k n_max : ℕ} (hw : 0 < w) :
    let p := largeParams c U V w k n_max
    let ell := Dynamic.logLogFactor n_max
    let sOff := rehashSnapOff c U V w k n_max
    let sWords := rehashSnapWords c U V w k n_max
    sOff + sWords ≤ totalSpace p ∧
      ((offMeta p + vbaSlice012Words p ell ≤ sOff ∧ sOff + sWords ≤ offMeta p + metaWords p) ∨
       (headerWords + 64 * seedSpace c w n_max ≤ sOff ∧
        sOff + sWords ≤ headerWords + hashTotalWords c w n_max)) := by
  intro p ell sOff sWords
  have hp_h : p.hSpace = headerWords + hashTotalWords c w n_max + auxTotalWords w n_max := rfl
  have htot := totalSpace_eq p
  dsimp only [p, ell, sOff, sWords, rehashSnapOff] at hp_h htot ⊢
  split_ifs with hroom
  · have := meta_end_le_totalSpace (largeParams c U V w k n_max)
    exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
  · have hhash_end := rehashSnap_in_seeds_of_overflow (c := c) (U := U) (V := V) (k := k)
      (n_max := n_max) hw hroom
    exact ⟨by omega, Or.inr ⟨le_rfl, hhash_end⟩⟩

/-- Above `kickThreshold c`, `vbaSlicePages (largeParams c U V w k n_max) ell + 1` fits strictly
inside `64 * bfr n_max` pointer bits. -/
theorem vbaSlicePages_lt_two_pow_bfr {c U V w k n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    vbaSlicePages (largeParams c U V w k n_max) (Dynamic.logLogFactor n_max) + 1 <
      2 ^ (64 * bfr n_max) := by
  have hell := sixtyFive_le_logLogFactor hth
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  set ell := Dynamic.logLogFactor n_max
  set m := Nat.log 2 n_max
  have hm_ge : 640 * ell ≤ m := by omega
  set p := largeParams c U V w k n_max
  have hmb_le : metaBits p ≤ 2 ^ ell := by
    have h1 : Nat.iterLog (k + 1) n_max ≤ m := by
      rw [Nat.iterLog_succ_apply]
      exact Nat.iterLog_le_self k m
    exact max_le (h1.trans (SuccinctWhp.log_le_scaleWhp n_max)) Nat.one_le_two_pow
  have h65536 : 65536 ≤ 2 ^ (ell - 45) :=
    (by decide : 65536 ≤ 2 ^ 16).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hprod_lt : metaLen p * metaBits p < 2 ^ (m - 65) * (8 * vbaPageBits ell) := by
    change 65536 * n_max * metaBits p < _
    have h2 : 65536 * n_max * metaBits p < 2 ^ ((ell - 45) + (m + 1) + ell) := by
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_le_of_lt h65536 (nMax_lt_two_pow_ptrBits n_max) (Nat.two_pow_pos _))
        hmb_le (Nat.two_pow_pos _)
    exact (h2.trans_le (Nat.pow_le_pow_right two_pos (by omega : (ell - 45) + (m + 1) + ell ≤
      (m - 65) + 3 * ell))).trans_le ((Nat.pow_add 2 (m - 65) (3 * ell)).le.trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide))))
  have hdiv_lt : vbaSlicePages p ell < 2 ^ (m - 65) :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm (2 ^ (m - 65)) _ ▸ hprod_lt)
  have hm_bfr : m - 65 < 64 * bfr n_max := by
    unfold bfr
    omega
  exact (Nat.succ_le_of_lt hdiv_lt).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two hm_bfr)

/-- Every priority depth `d` of `P = cubbyKickParams k n_max` satisfies `6 ≤ P.binExp d` and
`6 ∣ P.binExp d`. -/
theorem binExp_cubbyKickParams_ge_six {k n_max : ℕ}
    (d : Fin ((cubbyKickParams k n_max).depth + 1)) :
    6 ≤ (cubbyKickParams k n_max).binExp d ∧ 6 ∣ (cubbyKickParams k n_max).binExp d := by
  have hell := Dynamic.one_le_logLogFactor n_max
  set ell := Dynamic.logLogFactor n_max
  change 6 ≤ (BallsToSlots.KickTree.standardParams (6 * ell) (cubbyKickDepth k)).binExp d ∧
    6 ∣ (BallsToSlots.KickTree.standardParams (6 * ell) (cubbyKickDepth k)).binExp d
  dsimp only [BallsToSlots.KickTree.standardParams]
  split_ifs with hd0
  · exact ⟨by omega, ⟨ell, rfl⟩⟩
  · refine ⟨?_, ⟨_, rfl⟩⟩
    have hlt_star : d.val < Nat.floorLogStar (2 ^ (6 * ell)) := by
      have hd_lt :
          d.val < BallsToSlots.KickTree.effectiveDepth (6 * ell) (cubbyKickDepth k) + 1 :=
        d.isLt
      unfold BallsToSlots.KickTree.effectiveDepth at hd_lt
      split_ifs at hd_lt <;> omega
    exact Nat.le_mul_of_pos_right 6
      (Nat.le_log_of_pow_le Nat.one_lt_two (Nat.lt_floorLogStar_iff.mp hlt_star))

/-- Nibble-overhead bound for `coDepthVBA` and `slotOffsetVBA`: whenever `6 ≤ E` and `v < 2 ^ E`,
`2 * (5 * nibbleSize v) ≤ 3 * (1 + E)`. -/
theorem two_mul_five_nibbleSize_le {v E : ℕ} (hE : 6 ≤ E) (hv : v < 2 ^ E) :
    2 * (5 * nibbleSize v) ≤ 3 * (1 + E) := by
  unfold nibbleSize
  split_ifs with hv0
  · omega
  · have hle : Nat.log 2 v / 4 ≤ (E - 1) / 4 :=
      Nat.div_le_div_right (Nat.le_sub_one_of_lt (Nat.log_lt_of_lt_pow hv0 hv))
    omega

/-- Nibble-overhead bound for singleton `sPrefRouterVBA` entries `1 + 2 * v`: whenever `6 ≤ E`,
`6 ∣ E`, and `v < 2 ^ E`, `13 * (5 * nibbleSize (1 + 2 * v)) ≤ 20 * (1 + E)`. -/
theorem thirteen_mul_five_nibbleSize_singleton_le {v E : ℕ}
    (hE : 6 ≤ E) (hdvd : 6 ∣ E) (hv : v < 2 ^ E) :
    13 * (5 * nibbleSize (1 + 2 * v)) ≤ 20 * (1 + E) := by
  obtain ⟨r, rfl⟩ := hdvd
  have h12v : 1 + 2 * v < 2 ^ (6 * r + 1) := by
    rw [Nat.pow_succ]
    omega
  unfold nibbleSize
  have hne : 1 + 2 * v ≠ 0 := by omega
  rw [ite_eq_right hne]
  have hdiv : Nat.log 2 (1 + 2 * v) / 4 ≤ (6 * r) / 4 :=
    Nat.div_le_div_right (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hne h12v))
  have hr1 : 1 ≤ r := by omega
  rcases eq_or_lt_of_le hr1 with rfl | hr2 <;> omega

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
