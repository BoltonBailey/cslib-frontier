/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SlotPayloadProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.Tactic.Realize

/-!
# Salted Intra-Bucket Base Types, `evalSaltedAtProg`, and `AuxRegion 27` Framing

This module provides the shared base layer for salted intra-bucket table building in the
large-capacity quotiented `k`-kick tree (`kickThreshold c ≤ n_max`,
[BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 4.1–4.3 and 5.1–5.3):

1. **Mini-Table Sizing & Layout Constructors**: `bktTableCells_le_z2PageCells` bounding
   `bktTableCells m ≤ z2PageCells n_max` via `z2CapKick_le_slabScale_sq`, together with
   `baseSubChunk`, `mkFRTablesParams`, `mkSlotPayloadCtx`, `sPrefVBAParams`,
   `slotPayloadEnv_mkSlotPayloadCtx`, `sPrefVBAEnv_mkSlotPayloadCtx`,
   `frTablesValid_mkFRTablesParams`, `slotPayloadPre_mkSlotPayloadCtx`, and `word_enc_structure`
   input records `SaltBuildDims`, `SaltBuildInput`, `SaltBuildEnv` (with projections onto
   `SlotPayloadEnv`, `VBAEnv`, `SaltedEvalEnv`, and `z2PageCells`), `SaltedEvalInput`, and
   `Aux27Footprint`.
2. **Arbitrary-Salt Hash Evaluation (`evalSaltedAtProg`)**: `O_c(1)` state-independent wrapper over
   `BitPackedDoubleTabulation.evalGenProg` supporting arbitrary salts
   `salt < 2 ^ SuccinctWhp.bCharWhp n_max`, certified with `RealizesBounded .exact`,
   `Memory.FramedTriple` (`∅` frame, reusing `evalGen_framedTriple`), and exact `evalSingleSeed`
   specs.
3. **`AuxRegion 27` Framing (`aux27_cap_fit`, `slotDecodeInvs_of_outside_aux27`)**: proves the
   `AuxRegion 27` scratch buffer fits inside one `auxRegionWords w n_max` block and preserves
   `SeedPrefixRep`, `FRTablesRep`, `LevelTabsRep`, `VarBitArrayRep` (`coVBA`, `offVBA`, and
   `sPrefVBAParams`), and `slotRecordAt` across any transition modifying only `Aux27Footprint`,
   factoring out reusable `levelTabsRep_congr_mem` and `slotRecordAt_congr_mem` lemmas.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.baseSubChunk`,
  `mkFRTablesParams`, `mkSlotPayloadCtx`, `sPrefVBAParams`: canonical Four-Russians, sub-chunk, and
  payload constructors for `largeParams`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildDims`, `saltBuildDimsWords`,
  `SaltBuildInput`, `saltBuildInputWords`, `SaltBuildEnv`, `Aux27Footprint`: flat
  `word_enc_structure` table-builder records, safety envelope, and `AuxRegion 27` word footprint.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SaltedEvalInput`, `saltedEvalInputWords`,
  `SaltedEvalEnv`, `evalSaltedAtProg`: `O_c(1)` arbitrary-salt hash evaluation subroutine.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bktTableCells_le_z2PageCells`,
  `bfr_bounds_of_kickThreshold`, `baseSubChunk_bounds`: mini-table cell bound
  `bktTableCells m ≤ z2PageCells n_max` for `m ≤ z2CapKick c n_max`, large-regime Four-Russians
  block-width bounds for `bfr n_max`, and sizing/divisibility bounds for `baseSubChunk n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.slotPayloadEnv_mkSlotPayloadCtx`,
  `sPrefVBAEnv_mkSlotPayloadCtx`, `frTablesValid_mkFRTablesParams`,
  `slotPayloadPre_mkSlotPayloadCtx`: safety envelopes and frontier preconditions for
  `mkFRTablesParams`, `mkSlotPayloadCtx`, and `sPrefVBAParams`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildEnv.slotPayloadEnv`,
  `SaltBuildEnv.sPrefVBAEnv`, `SaltBuildEnv.saltedEvalEnv`, `SaltBuildEnv.bktTable_bounds`:
  derived layout, evaluator, and mini-table cell bounds from `SaltBuildEnv`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_evalSaltedAt`,
  `evalSaltedAtProg_framedTriple`, `evalSingleSeed_and_mask_self`, `evalSaltedAtProg_spec`:
  frontier-bounded compilation certificate, `∅`-frame `Memory.FramedTriple`, low-bit masking
  identity, and exact `evalSingleSeed` specs for `evalSaltedAtProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.offAuxRegion_mono`, `offAuxRegion_add`,
  `offAuxRegion_succ_le`, `offAuxRegion_32_le_totalSpace`, `aux27_cap_fit`,
  `frp_allRegion_bounds_mkSlotPayloadCtx`, `levelTabsRep_congr_mem`, `slotRecordAt_congr_mem`,
  `slotDecodeInvs_of_outside_aux27`: auxiliary-region offset arithmetic, `AuxRegion 27` fit,
  Four-Russians footprint bounds, reusable memory-congruence lemmas, and cross-region invariant
  preservation.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.SaltBuildEnv.exists_init_witness`: initialized
  large-regime arena witness at `c = 1`, `U = V = n_max = kickThreshold 1`,
  `w = 2 * bMinKick 1 + 100`, `k = 1`, and `base = 0` preserving a given initial memory outside
  `AuxRegions 0..3`.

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
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.HashFamily.WordRAM

/-! ### 1. Zone-2 mini-table cell bound and canonical layout constructors -/

/-- For any bucket of size `m ≤ z2CapKick c n_max` above `kickThreshold c`, the salted
intra-bucket mini-table exponent and cell count fit inside one `Z2_dir` page
(`z2PageCells n_max`). -/
theorem bktTableCells_le_z2PageCells {c n_max m : ℕ}
    (hth : kickThreshold c ≤ n_max) (hm : m ≤ z2CapKick c n_max) :
    bktTableExp m ≤ 6 * Dynamic.logLogFactor n_max + 2 ∧
      bktTableCells m ≤ z2PageCells n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have hsq := z2CapKick_le_slabScale_sq hth
  set ell := Dynamic.logLogFactor n_max
  have hpow2 : 2 ≤ 2 ^ (2 * ell) :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hcap_le : max m 2 ≤ 2 ^ (2 * ell) := by
    refine max_le (hm.trans (hsq.trans_eq ?_)) hpow2
    unfold slabScale
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hcl_le : Nat.clog 2 (max m 2) ≤ 2 * ell :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hcap_le
  have hexp : bktTableExp m ≤ 6 * ell + 2 := by
    unfold bktTableExp
    omega
  exact ⟨hexp, Nat.pow_le_pow_right two_pos hexp⟩

/-- Sub-chunk entry count `2 ^ (3 * ⌊log₂ (logLogFactor n_max)⌋)` for `SlotOffset` (`offVBA`)
and `sPref` (`sPrefVBAParams`). -/
@[expose] def baseSubChunk (n_max : ℕ) : ℕ :=
  2 ^ (3 * Nat.log 2 (Dynamic.logLogFactor n_max))

/-- Canonical `FRTablesParams` (`AuxRegions 0, 2, 3`) for `(c, w, n_max, base)`. -/
@[expose] def mkFRTablesParams (c w n_max base : ℕ) : FRTablesParams where
  base := base
  offPop := offAuxRegion c w n_max 0
  offSel := offAuxRegion c w n_max 2
  offKick := offAuxRegion c w n_max 3
  b := bfr n_max
  powB := 2 ^ bfr n_max
  powBHalf := 2 ^ (bfr n_max / 2)
  w := w

/-- Canonical `SlotPayloadCtx` (`largeParams`, `AuxRegions 0, 2, 3`, `coVBA` at `14..16`, `offVBA`
at `17..19`) for `(c, U, V, w, k, n_max, base)`. -/
@[expose] def mkSlotPayloadCtx (c U V w k n_max base : ℕ) : SlotPayloadCtx :=
  let p := largeParams c U V w k n_max
  let ell := Dynamic.logLogFactor n_max
  ⟨mkFRTablesParams c w n_max base, mkSlotRouterCtx c w n_max base,
    ⟨cubbiesPerFac n_max, cubbyCoDepthG ell, baseSubChunk n_max, vbaSlicePages p ell⟩,
    ⟨offQuot p, quotBits p, offVal p, valBits V, offOcc p, offMeta p⟩⟩

/-- `sPref` `VBAParams` (`instIdx = 1`, `AuxRegions 20..22`) projected from `pcx`. -/
@[expose] def sPrefVBAParams (pcx : SlotPayloadCtx) : VBAParams :=
  ⟨pcx.frp, pcx.dims.baseG, pcx.rc.ell, pcx.rc.numCubbies, pcx.rc.offReg 20,
    pcx.rc.regWords, pcx.arrs.offMeta, 1, pcx.dims.maxPages⟩

private theorem pow6_scaled_le_two_pow_pred {e : ℕ} (he : 65 ≤ e) :
    46656 * 128 * e ^ 6 ≤ 2 ^ (e - 1) := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h6 : (m + 1) ^ 6 ≤ 2 * m ^ 6 := by
      have h10 : (10 * (m + 1)) ^ 6 ≤ (11 * m) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      rw [Nat.mul_pow, Nat.mul_pow] at h10
      have h20 : 10 ^ 6 * (m + 1) ^ 6 ≤ 10 ^ 6 * (2 * m ^ 6) :=
        h10.trans (by
          rw [← Nat.mul_left_comm 2 (10 ^ 6) (m ^ 6), ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right (m ^ 6) (by decide : 11 ^ 6 ≤ 2 * 10 ^ 6))
      exact Nat.le_of_mul_le_mul_left h20 (by decide)
    calc 46656 * 128 * (m + 1) ^ 6
        ≤ 46656 * 128 * (2 * m ^ 6) := Nat.mul_le_mul_left _ h6
      _ = 2 * (46656 * 128 * m ^ 6) := by rw [Nat.mul_left_comm]
      _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1 - 1) := by
          rw [Nat.add_sub_cancel]
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.pow_succ']

/-- Large-regime sizing bounds for the Four-Russians block width `bfr n_max` relative to
`Nat.log 2 n_max` and `ell = Dynamic.logLogFactor n_max`. -/
theorem bfr_bounds_of_kickThreshold {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let ell := Dynamic.logLogFactor n_max
    bfr n_max = Nat.log 2 n_max / 64 ∧
      bfr n_max ≤ 2 ^ ell / 64 ∧
      64 * ell < bfr n_max ∧
      64 * bfr n_max ≤ Nat.log 2 n_max ∧
      46656 * ell ^ 6 ≤ bfr n_max / 2 := by
  have hm_ge := log_ge_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have hn4 : 4 ≤ n_max := by
    have h2 : 2 ≤ Nat.log 2 n_max := by omega
    have h2n : 2 ^ 2 ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos h2
    have hpow := Nat.pow_log_le_self 2 hn0
    omega
  have hbfr_eq : bfr n_max = Nat.log 2 n_max / 64 := max_eq_right (by omega)
  have hell_eq : Dynamic.logLogFactor n_max = Nat.clog 2 (Nat.clog 2 n_max) := by
    unfold Dynamic.logLogFactor
    rw [max_eq_left hn4]
  have hcl_le : Nat.clog 2 n_max ≤ 2 ^ Dynamic.logLogFactor n_max :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp hell_eq.ge
  have hbfr_le : bfr n_max ≤ 2 ^ Dynamic.logLogFactor n_max / 64 :=
    hbfr_eq ▸ Nat.div_le_div_right ((Nat.log_le_clog 2 n_max).trans hcl_le)
  have hpow_lt_cl : 2 ^ (Dynamic.logLogFactor n_max - 1) < Nat.clog 2 n_max := by
    by_contra hle
    have h1 : Dynamic.logLogFactor n_max ≤ Dynamic.logLogFactor n_max - 1 :=
      hell_eq ▸ (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (hell_eq ▸ not_lt.mp hle)
    omega
  have hcl_le_log : Nat.clog 2 n_max ≤ Nat.log 2 n_max + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two n_max).le
  have h46 := (pow6_scaled_le_two_pow_pred hell).trans
    (by omega : 2 ^ (Dynamic.logLogFactor n_max - 1) ≤ Nat.log 2 n_max)
  have hdiv128 : 46656 * Dynamic.logLogFactor n_max ^ 6 ≤ Nat.log 2 n_max / 128 := by
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr ?_
    rw [Nat.mul_comm, Nat.mul_left_comm, ← Nat.mul_assoc]
    exact h46
  have hdiv2 : Nat.log 2 n_max / 128 = bfr n_max / 2 := by
    rw [hbfr_eq, Nat.div_div_eq_div_mul]
  have hell_lt_46 :
      64 * Dynamic.logLogFactor n_max < 46656 * Dynamic.logLogFactor n_max ^ 6 := by
    have h1 :=
      Nat.mul_le_mul_left 64 (Nat.le_self_pow (by decide : 6 ≠ 0) (Dynamic.logLogFactor n_max))
    have h2 : 1 ≤ Dynamic.logLogFactor n_max ^ 6 := one_le_pow₀ (by omega)
    omega
  exact ⟨hbfr_eq, hbfr_le, by omega, hbfr_eq ▸ Nat.mul_div_le _ 64, hdiv2 ▸ hdiv128⟩

private theorem baseSubChunk_bounds_of_ell {ell : ℕ} (hell : 65 ≤ ell) :
    let G := 2 ^ (3 * Nat.log 2 ell)
    2 ≤ G ∧ 8 * ell ≤ G ∧ G ≤ ell ^ 3 ∧ G ∣ 2 ^ (6 * ell) := by
  intro G
  have hlg_ge : 6 ≤ Nat.log 2 ell :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 6 ≤ ell)
  have hpow_le : 2 ^ Nat.log 2 ell ≤ ell := Nat.pow_log_le_self 2 (by omega)
  have hell_lt : ell < 2 * 2 ^ Nat.log 2 ell := by
    have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two ell
    rw [Nat.pow_succ'] at h1
    exact h1
  have hG_eq : G = (2 ^ Nat.log 2 ell) ^ 3 := by
    dsimp only [G]
    rw [Nat.mul_comm 3, Nat.pow_mul]
  have h2_64 : 64 ≤ 2 ^ Nat.log 2 ell :=
    (by decide : 64 = 2 ^ 6).trans_le (Nat.pow_le_pow_right two_pos hlg_ge)
  have h8 : 8 * ell ≤ G := by
    have hsq : 16 * 2 ^ Nat.log 2 ell ≤ (2 ^ Nat.log 2 ell) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ ((by decide : 16 ≤ 64).trans h2_64)
    have hcube : (2 ^ Nat.log 2 ell) ^ 2 ≤ (2 ^ Nat.log 2 ell) ^ 3 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    rw [hG_eq]
    omega
  have hle_cube : G ≤ ell ^ 3 := by
    rw [hG_eq]
    exact Nat.pow_le_pow_left hpow_le 3
  have hlog_le : Nat.log 2 ell ≤ ell := Nat.log_le_self 2 ell
  exact ⟨by omega, h8, hle_cube, Nat.pow_dvd_pow 2 (by omega)⟩

/-- Lower, upper, and cubby-divisibility bounds for `baseSubChunk n_max` whenever
`65 ≤ Dynamic.logLogFactor n_max`. -/
theorem baseSubChunk_bounds {n_max : ℕ} (hell : 65 ≤ Dynamic.logLogFactor n_max) :
    let ell := Dynamic.logLogFactor n_max
    2 ≤ baseSubChunk n_max ∧ 8 * ell ≤ baseSubChunk n_max ∧
      baseSubChunk n_max ≤ ell ^ 3 ∧ baseSubChunk n_max ∣ 2 ^ (6 * ell) :=
  baseSubChunk_bounds_of_ell hell

private theorem coDepthG_ge_eight_mul {ell : ℕ} (hell : 65 ≤ ell) :
    8 * ell ≤ cubbyCoDepthG ell := by
  have hell_lt : 6 * ell < 2 * 2 ^ Nat.log 2 (6 * ell) := by
    have h1 := Nat.lt_pow_succ_log_self Nat.one_lt_two (6 * ell)
    rw [Nat.pow_succ'] at h1
    exact h1
  have h3e : 3 * ell ≤ 2 ^ Nat.log 2 (6 * ell) := by omega
  have h1 : 1 ≤ 2 ^ Nat.log 2 (6 * ell) := Nat.two_pow_pos _
  have hsq : (3 * ell) ^ 2 ≤ (2 ^ Nat.log 2 (6 * ell)) ^ 6 :=
    (Nat.pow_le_pow_left h3e 2).trans (Nat.pow_le_pow_right h1 (by decide))
  have hcd_eq : cubbyCoDepthG ell = (2 ^ Nat.log 2 (6 * ell)) ^ 6 := by
    unfold cubbyCoDepthG
    rw [Nat.mul_comm 6, Nat.pow_mul]
  have h8 : 8 * ell ≤ (3 * ell) ^ 2 := by
    have h9 : 9 * ell ≤ 9 * (ell * ell) :=
      Nat.mul_le_mul_left 9 (Nat.le_mul_of_pos_right ell (by omega))
    have h3sq : (3 * ell) ^ 2 = 9 * (ell * ell) := by
      rw [Nat.mul_pow, show (3 : ℕ) ^ 2 = 9 from rfl, sq]
    omega
  exact h8.trans (hsq.trans_eq hcd_eq.symm)

private theorem frTablesBits_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 ^ bfr n_max * bfr n_max ≤ n_max ∧
      (2 ^ bfr n_max * bfr n_max) * bfr n_max ≤ n_max ∧
      (2 ^ (bfr n_max / 2) * bfr n_max * bfr n_max) * bfr n_max ≤ n_max := by
  have hm := log_ge_of_kickThreshold hth
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  obtain ⟨hbfr_eq, -, -, h64b, -⟩ := bfr_bounds_of_kickThreshold hth
  set b := bfr n_max
  have hb_ge : 1000 ≤ b := by
    dsimp only [b]
    omega
  have hb_pow : b ≤ 2 ^ b := (@Nat.lt_two_pow_self b).le
  have h2 : (2 ^ b * b) * b ≤ n_max := by
    calc (2 ^ b * b) * b
        ≤ (2 ^ b * 2 ^ b) * 2 ^ b := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hb_pow) hb_pow
      _ = 2 ^ (3 * b) := by
          rw [← Nat.pow_add, ← Nat.pow_add]
          congr 1
          omega
      _ ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ n_max := Nat.pow_log_le_self 2 hn0
  have h1 : 2 ^ b * b ≤ n_max :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans h2
  have hhalf : 2 ^ (b / 2) * b ≤ 2 ^ b := by
    have hb2 : 2 ^ (b / 2) * b ≤ 2 ^ (b / 2) * 2 ^ (b / 2) := by
      have hpow_b2 : b ≤ 2 ^ (b / 2) := by
        have h10 : 10 ≤ b / 2 := by omega
        have h2p : ∀ m, 10 ≤ m → 2 * m + 1 ≤ 2 ^ m := fun m hm10 => by
          induction m, hm10 using Nat.le_induction with
          | base => decide
          | succ k _ ih =>
            rw [Nat.pow_succ]
            omega
        have := h2p (b / 2) h10
        omega
      exact Nat.mul_le_mul_left _ hpow_b2
    exact hb2.trans ((Nat.pow_add 2 (b / 2) (b / 2)).symm.trans_le
      (Nat.pow_le_pow_right two_pos (by omega)))
  have h3 : (2 ^ (b / 2) * b * b) * b ≤ n_max :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hhalf)).trans h2
  exact ⟨h1, h2, h3⟩

private theorem w_pos_of_kickThreshold {c w n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w) : 0 < w := by
  have hlog := log_ge_of_kickThreshold hth
  have hlt : Nat.log 2 n_max < w :=
    Nat.log_lt_of_lt_pow ((Nat.two_pow_pos _).trans_le hth).ne' hn
  omega

private theorem fits_hSpace_of_totalSpace {c U V w k n_max base : ℕ}
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    Fits w (base + headerWords + hashTotalWords c w n_max + auxTotalWords w n_max) := by
  have htot := totalSpace_eq (largeParams c U V w k n_max)
  have hp_h : (largeParams c U V w k n_max).hSpace =
      headerWords + hashTotalWords c w n_max + auxTotalWords w n_max := rfl
  exact hfit.of_le (by
    rw [htot, hp_h]
    omega)

/-- Monotonicity of `offAuxRegion` in the auxiliary region index. -/
theorem offAuxRegion_mono {c w n_max r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    offAuxRegion c w n_max r₁ ≤ offAuxRegion c w n_max r₂ := by
  unfold offAuxRegion
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Shifting `offAuxRegion` by `k` auxiliary-region strides advances the region index by `k`. -/
theorem offAuxRegion_add {c w n_max r k : ℕ} :
    offAuxRegion c w n_max r + k * auxRegionWords w n_max = offAuxRegion c w n_max (r + k) := by
  unfold offAuxRegion
  rw [Nat.add_mul, Nat.add_assoc]

/-- A single auxiliary region starting at `r₁` ends at or before `offAuxRegion ... r₂` whenever
`r₁ + 1 ≤ r₂`. -/
theorem offAuxRegion_succ_le {c w n_max r₁ r₂ : ℕ} (h : r₁ + 1 ≤ r₂) :
    offAuxRegion c w n_max r₁ + auxRegionWords w n_max ≤ offAuxRegion c w n_max r₂ := by
  rw [← Nat.one_mul (auxRegionWords w n_max), offAuxRegion_add]
  exact offAuxRegion_mono h

/-- All `32` auxiliary metadata regions end at or before `totalSpace (largeParams ...)`. -/
theorem offAuxRegion_32_le_totalSpace (c U V w k n_max : ℕ) :
    offAuxRegion c w n_max 32 ≤ totalSpace (largeParams c U V w k n_max) := by
  have haux_tot : auxTotalWords w n_max = 32 * auxRegionWords w n_max := by
    unfold auxTotalWords auxRegionWords numAuxRegions
    rfl
  have hlp : (largeParams c U V w k n_max).hSpace = offAuxRegion c w n_max 32 := by
    unfold offAuxRegion
    rw [← haux_tot]
    rfl
  rw [totalSpace_eq, hlp]
  omega

private theorem vbaBits_le_nMax {c n_max G : ℕ} (hth : kickThreshold c ≤ n_max)
    (hG8 : 8 * Dynamic.logLogFactor n_max ≤ G) :
    let ell := Dynamic.logLogFactor n_max
    totalCubbies n_max * (2 ^ (6 * ell) / G) * (8 * ell) ≤ n_max ∧
      totalCubbies n_max * (2 * vbaPLocal ell) * (10 * ell) ≤ n_max ∧
      totalCubbies n_max * vbaPLocal ell * (64 * bfr n_max) ≤ n_max := by
  set ell := Dynamic.logLogFactor n_max
  have hcub_z1 := numFac_mul_cubbies_mul_cubbySize_le n_max
  obtain ⟨-, hbfr_pow, h64e_b, -, -⟩ := bfr_bounds_of_kickThreshold hth
  have h64b_2e : 64 * bfr n_max ≤ 2 ^ ell := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp hbfr_pow
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hG8).trans
      (Nat.div_mul_le_self _ _))).trans hcub_z1
  · have h20 : 20 * ell ≤ 2 ^ (2 * ell) :=
      (by omega : 20 * ell ≤ 3 * (8 * ell)).trans
        ((Nat.mul_le_mul (by omega : 3 ≤ 2 ^ ell) (by omega : 8 * ell ≤ 2 ^ ell)).trans_eq
          (by rw [← Nat.pow_add, ← Nat.two_mul]))
    have h1 : 2 * vbaPLocal ell * (10 * ell) ≤ 2 ^ (6 * ell) := by
      unfold vbaPLocal
      rw [Nat.mul_comm 2, Nat.mul_assoc _ 2, show 2 * (10 * ell) = 20 * ell by omega]
      exact (Nat.mul_le_mul_left _ h20).trans_eq
        (by rw [← Nat.pow_add, show 4 * ell + 2 * ell = 6 * ell by omega])
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h1).trans hcub_z1
  · have h64b_2ell : 64 * bfr n_max ≤ 2 ^ (2 * ell) :=
      h64b_2e.trans (Nat.pow_le_pow_right two_pos (by omega))
    have h1 : vbaPLocal ell * (64 * bfr n_max) ≤ 2 ^ (6 * ell) := by
      unfold vbaPLocal
      exact (Nat.mul_le_mul_left _ h64b_2ell).trans_eq
        (by rw [← Nat.pow_add, show 4 * ell + 2 * ell = 6 * ell by omega])
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h1).trans hcub_z1

private theorem vbaEnv_mkParams {c U V w k n_max base G offAux instIdx : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hG2 : 2 ≤ G) (hG8 : 8 * Dynamic.logLogFactor n_max ≤ G)
    (hGb : G ≤ bfr n_max / 2) (hGdvd : G ∣ 2 ^ (6 * Dynamic.logLogFactor n_max))
    (hinst : instIdx < 3)
    (haux : offAux + 3 * auxRegionWords w n_max ≤ offAuxRegion c w n_max 32) :
    let p := largeParams c U V w k n_max
    let ell := Dynamic.logLogFactor n_max
    VBAEnv w ⟨mkFRTablesParams c w n_max base, G, ell, totalCubbies n_max,
      offAux, auxRegionWords w n_max, offMeta p, instIdx, vbaSlicePages p ell⟩ := by
  intro p ell
  have hw := w_pos_of_kickThreshold hth hn
  have hfit_h := fits_hSpace_of_totalSpace hfit
  have hrc := slotRouterEnv_mkSlotRouterCtx hth hn hfit_h
  have hell := sixtyFive_le_logLogFactor hth
  obtain ⟨-, hbfr_pow, h64e_b, h64b_log, -⟩ := bfr_bounds_of_kickThreshold hth
  have hlog_lt : Nat.log 2 n_max < w :=
    Nat.log_lt_of_lt_pow ((Nat.two_pow_pos _).trans_le hth).ne' hn
  have h64b_w : 64 * bfr n_max < w := h64b_log.trans_lt hlog_lt
  obtain ⟨hdir_bits, haux1_bits, hpgoff_bits⟩ := vbaBits_le_nMax hth hG8
  have hfit_aux : Fits w (base + offAux + 3 * auxRegionWords w n_max) := by
    have haux_tot : auxTotalWords w n_max = 32 * auxRegionWords w n_max := by
      unfold auxTotalWords auxRegionWords numAuxRegions
      rfl
    unfold offAuxRegion at haux
    rw [haux_tot] at hfit_h
    exact hfit_h.of_le (by omega)
  have hfit_meta : Fits w (base + offMeta p +
      ((instIdx + 1) * vbaSlicePages p ell * vbaPageBits ell) / w + 2) := by
    have hm_le : ((instIdx + 1) * vbaSlicePages p ell * vbaPageBits ell) / w + 2 ≤ metaWords p :=
      (vbaSlicePages_bounds (c := c) (U := U) (V := V) (k := k)
        (n_max := n_max)).2.1 hw instIdx hinst
    have hmeta_end : offMeta p + metaWords p ≤ totalSpace (largeParams c U V w k n_max) :=
      meta_end_le_totalSpace p
    exact hfit.of_le (by omega)
  refine ⟨rfl, hell, h64e_b, h64b_w, hbfr_pow, hG2, hGb, hGdvd, hinst,
    vbaSlicePages_lt_two_pow_bfr hth, hrc.cubbiesSucc_lt,
    packedWords_le_auxRegionWords hw hdir_bits, packedWords_le_auxRegionWords hw haux1_bits,
    packedWords_le_auxRegionWords hw hpgoff_bits, hfit_aux, hfit_meta⟩

private theorem vbaEnv_baseSubChunk {c U V w k n_max base offAux instIdx : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hinst : instIdx < 3)
    (haux : offAux + 3 * auxRegionWords w n_max ≤ offAuxRegion c w n_max 32) :
    let p := largeParams c U V w k n_max
    let ell := Dynamic.logLogFactor n_max
    VBAEnv w ⟨mkFRTablesParams c w n_max base, baseSubChunk n_max, ell, totalCubbies n_max,
      offAux, auxRegionWords w n_max, offMeta p, instIdx, vbaSlicePages p ell⟩ := by
  have hell := sixtyFive_le_logLogFactor hth
  set ell := Dynamic.logLogFactor n_max
  obtain ⟨-, -, -, -, h46⟩ := bfr_bounds_of_kickThreshold hth
  obtain ⟨hb2, hb8, hbe3, hbdvd⟩ := baseSubChunk_bounds_of_ell hell
  have he3 : ell ^ 3 ≤ 46656 * ell ^ 6 :=
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  exact vbaEnv_mkParams hth hn hfit hb2 hb8 (hbe3.trans (he3.trans h46)) hbdvd hinst haux

private theorem coOffVBAEnv_mkSlotPayloadCtx {c U V w k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    VBAEnv w (mkSlotPayloadCtx c U V w k n_max base).coVBA ∧
      VBAEnv w (mkSlotPayloadCtx c U V w k n_max base).offVBA := by
  have hell := sixtyFive_le_logLogFactor hth
  set ell := Dynamic.logLogFactor n_max
  obtain ⟨-, -, -, -, h46⟩ := bfr_bounds_of_kickThreshold hth
  refine ⟨vbaEnv_mkParams hth hn hfit (two_le_cubbyCoDepthG (ell := ell) (by omega))
    (coDepthG_ge_eight_mul hell) ((cubbyCoDepthG_le (by omega)).trans h46)
    (cubbyCoDepthG_dvd (ell := ell) (by omega)) (by decide) (by
      dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
      unfold offAuxRegion
      omega),
    vbaEnv_baseSubChunk hth hn hfit (by decide) (by
      dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
      unfold offAuxRegion
      omega)⟩

/-- Construct `SlotPayloadEnv w (mkSlotPayloadCtx c U V w k n_max base)` in the large-capacity
regime when `U ≤ 2 ^ w`, `V ≤ 2 ^ w`, and `base + totalSpace (largeParams ...)` fits in
`w` bits. -/
theorem slotPayloadEnv_mkSlotPayloadCtx {c U V w k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    SlotPayloadEnv w (mkSlotPayloadCtx c U V w k n_max base) := by
  have hrc := slotRouterEnv_mkSlotRouterCtx hth hn (fits_hSpace_of_totalSpace hfit)
  obtain ⟨hcoEnv, hoffEnv⟩ := coOffVBAEnv_mkSlotPayloadCtx hth hn hfit
  exact ⟨hrc, hcoEnv, hoffEnv, rfl, (cubbiesPerFac_bounds hth).bot_lt,
    fullQuotBits_le_of_le_pow hU, Nat.clog_le_of_le_pow hV⟩

/-- Construct `VBAEnv w (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base))` in the
large-capacity regime. -/
theorem sPrefVBAEnv_mkSlotPayloadCtx {c U V w k n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max))) :
    VBAEnv w (sPrefVBAParams (mkSlotPayloadCtx c U V w k n_max base)) :=
  vbaEnv_baseSubChunk hth hn hfit (by decide) (by
    dsimp only [sPrefVBAParams, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
    unfold offAuxRegion
    omega)

/-- Construct `(mkFRTablesParams c w n_max base).Valid frontier` whenever the `32` auxiliary
regions lie below `frontier`. -/
theorem frTablesValid_mkFRTablesParams {c w n_max base frontier : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfr : base + offAuxRegion c w n_max 32 ≤ frontier) :
    (mkFRTablesParams c w n_max base).Valid frontier := by
  have hw := w_pos_of_kickThreshold hth hn
  have hbits := frTablesBits_le_nMax hth
  have hpw0 := packedWords_le_auxRegionWords hw hbits.1
  have hpw2 := packedWords_le_auxRegionWords hw hbits.2.1
  have hpw3 := packedWords_le_auxRegionWords hw hbits.2.2
  have hb := bfr_bounds_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  have hlog := Nat.log_lt_of_lt_pow ((Nat.two_pow_pos _).trans_le hth).ne' hn
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩
  · change 2 ≤ bfr n_max
    omega
  · change 4 * bfr n_max < w
    omega
  all_goals dsimp only [mkFRTablesParams]
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left ((Nat.add_le_add_left hpw0 _).trans
      (offAuxRegion_succ_le (by decide : 0 + 1 ≤ 32))) base).trans hfr
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left ((Nat.add_le_add_left hpw2 _).trans
      (offAuxRegion_succ_le (by decide : 2 + 1 ≤ 32))) base).trans hfr
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left ((Nat.add_le_add_left hpw3 _).trans
      (offAuxRegion_succ_le (by decide : 3 + 1 ≤ 32))) base).trans hfr
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (Nat.add_le_add_left hpw0 _) base).trans
      (Nat.add_le_add_left (offAuxRegion_succ_le (by decide : 0 + 1 ≤ 2)) base)
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (Nat.add_le_add_left hpw0 _) base).trans
      (Nat.add_le_add_left (offAuxRegion_succ_le (by decide : 0 + 1 ≤ 3)) base)
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (Nat.add_le_add_left hpw2 _) base).trans
      (Nat.add_le_add_left (offAuxRegion_succ_le (by decide : 2 + 1 ≤ 3)) base)

/-- Construct `SlotPayloadPre w (mkSlotPayloadCtx c U V w k n_max base) s` whenever
`base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier`. -/
theorem slotPayloadPre_mkSlotPayloadCtx {c U V w k n_max base : ℕ} {s : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (hfr : base + totalSpace (largeParams c U V w k n_max) ≤ s.frontier) :
    SlotPayloadPre w (mkSlotPayloadCtx c U V w k n_max base) s := by
  let p := largeParams c U V w k n_max
  have hw := w_pos_of_kickThreshold hth hn
  have h32 : base + offAuxRegion c w n_max 32 ≤ s.frontier :=
    (Nat.add_le_add_left (offAuxRegion_32_le_totalSpace c U V w k n_max) base).trans hfr
  refine ⟨slotPayloadEnv_mkSlotPayloadCtx hth hn hU hV hfit,
    frTablesValid_mkFRTablesParams hth hn h32, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx]
  · rw [Nat.add_assoc, offAuxRegion_add, Nat.zero_add]
    exact h32
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (quot_end_le_totalSpace p) base).trans hfr
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (val_end_le_totalSpace p) base).trans hfr
  · have hpo_le : packedWords n_max 1 w ≤ occWords p := by
      unfold occWords occLen packedWords
      exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right
        (Nat.add_le_add_right (Nat.mul_le_mul_right 1
          (Nat.le_mul_of_pos_left n_max (by decide : 0 < 4))) w) 1)) 2
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left ((Nat.add_le_add_left hpo_le _).trans
      (occ_end_le_totalSpace p)) base).trans hfr
  · have hmeta_le := (vbaSlicePages_bounds (c := c) (U := U) (V := V) (k := k)
      (n_max := n_max)).2.1 hw 2 (by decide)
    rw [Nat.add_assoc, Nat.add_assoc]
    exact (Nat.add_le_add_left ((Nat.add_le_add_left
      (by simpa only [Nat.mul_assoc] using hmeta_le) _).trans
      (meta_end_le_totalSpace p)) base).trans hfr

/-- Bucket-specific parameters `(m, tExp, tCells, sIdx, sMax)` for salted intra-bucket table
building. -/
structure SaltBuildDims where
  /-- Bucket cardinality `m` (`2 ≤ m ≤ z2CapKick c n_max`). -/
  m : ℕ
  /-- Table exponent `bktTableExp m`. -/
  tExp : ℕ
  /-- Table cell count `bktTableCells m = 2 ^ tExp`. -/
  tCells : ℕ
  /-- Seed index `sIdx < 32` (`25` for Zone-1 `sPrefVBA`, `26` for `Z2_dir`). -/
  sIdx : ℕ
  /-- Salt search cap `sMaxKick c n_max`. -/
  sMax : ℕ
deriving DecidableEq, Repr

/-- Explicit 5-word register encoding of `SaltBuildDims`. -/
word_enc_structure saltBuildDimsWords : SaltBuildDims where
  m : wordWords,
  tExp : wordWords,
  tCells : wordWords,
  sIdx : wordWords,
  sMax : wordWords

instance : WordEncoding SaltBuildDims := ⟨5, saltBuildDimsWords⟩

/-- Full runtime input `(pcx, qenv, dims)` for salted intra-bucket table builders. -/
structure SaltBuildInput where
  /-- Slot-payload runtime context. -/
  pcx : SlotPayloadCtx
  /-- Quotienting runtime environment (`Seeds 0..31`). -/
  qenv : QEnv
  /-- Salted table dimensions and seed index. -/
  dims : SaltBuildDims

/-- Explicit 61-word register encoding of `SaltBuildInput`. -/
word_enc_structure saltBuildInputWords : SaltBuildInput where
  pcx : slotPayloadCtxWords,
  qenv : encQEnv,
  dims : saltBuildDimsWords

instance : WordEncoding SaltBuildInput := ⟨61, saltBuildInputWords⟩

/-- Static parameter safety envelope for `evalSaltedAtProg` (parameterized by `qenv : QEnv`). -/
inductive SaltedEvalEnv (w : ℕ) (qenv : QEnv) : Prop
  /-- Construct a `SaltedEvalEnv` witness when `Seeds 0..31` fit in `w`-bit addresses. -/
  | mk (c U k n_max base : ℕ)
      (hth : kickThreshold c ≤ n_max)
      (hn : n_max < 2 ^ w)
      (hnU : n_max ≤ U)
      (hU : U ≤ 2 ^ w)
      (hfit : Fits w (base + headerWords + 32 * seedSpace c w n_max))
      (hqenv : qenv = mkQEnv c U w k n_max base)

/-- Static parameter safety envelope for salted table building (`SaltBuildInput`). -/
inductive SaltBuildEnv (w : ℕ) (d : SaltBuildInput) : Prop
  /-- Construct a `SaltBuildEnv` witness from valid large-regime parameters. -/
  | mk (c U V k n_max base : ℕ)
      (hth : kickThreshold c ≤ n_max)
      (hn : n_max < 2 ^ w)
      (hnU : n_max ≤ U)
      (hU : U ≤ 2 ^ w)
      (hV : V ≤ 2 ^ w)
      (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
      (hpcx : d.pcx = mkSlotPayloadCtx c U V w k n_max base)
      (hqenv : d.qenv = mkQEnv c U w k n_max base)
      (hm2 : 2 ≤ d.dims.m)
      (hmCap : d.dims.m ≤ z2CapKick c n_max)
      (hte : d.dims.tExp = bktTableExp d.dims.m)
      (htc : d.dims.tCells = bktTableCells d.dims.m)
      (hsi : d.dims.sIdx < 32)
      (hsm : d.dims.sMax = sMaxKick c n_max)

/-- Project `SlotPayloadEnv w d.pcx` from `SaltBuildEnv w d`. -/
theorem SaltBuildEnv.slotPayloadEnv {w : ℕ} {d : SaltBuildInput} (h : SaltBuildEnv w d) :
    SlotPayloadEnv w d.pcx := by
  obtain ⟨_, _, _, _, _, _, hth, hn, _, hU, hV, hfit, hpcx, _, _, _, _, _, _, _⟩ := h
  rw [hpcx]
  exact slotPayloadEnv_mkSlotPayloadCtx hth hn hU hV hfit

/-- Project `VBAEnv w (sPrefVBAParams d.pcx)` from `SaltBuildEnv w d`. -/
theorem SaltBuildEnv.sPrefVBAEnv {w : ℕ} {d : SaltBuildInput} (h : SaltBuildEnv w d) :
    VBAEnv w (sPrefVBAParams d.pcx) := by
  obtain ⟨_, _, _, _, _, _, hth, hn, _, _, _, hfit, hpcx, _, _, _, _, _, _, _⟩ := h
  rw [hpcx]
  exact sPrefVBAEnv_mkSlotPayloadCtx hth hn hfit

/-- Project `SaltedEvalEnv w d.qenv` from `SaltBuildEnv w d`. -/
theorem SaltBuildEnv.saltedEvalEnv {w : ℕ} {d : SaltBuildInput} (h : SaltBuildEnv w d) :
    SaltedEvalEnv w d.qenv := by
  obtain ⟨c, U, _, k, n_max, base, hth, hn, hnU, hU, _, hfit, _, hqenv, _, _, _, _, _, _⟩ := h
  have hfit_h := fits_hSpace_of_totalSpace hfit
  have h32 : 32 * seedSpace c w n_max ≤ hashTotalWords c w n_max :=
    Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds c))
  exact SaltedEvalEnv.mk c U k n_max base hth hn hnU hU (hfit_h.of_le (by omega)) hqenv

/-- Mini-table exponent and cell-count bounds projected from `SaltBuildEnv w d`. -/
theorem SaltBuildEnv.bktTable_bounds {w : ℕ} {d : SaltBuildInput} (h : SaltBuildEnv w d) :
    d.dims.tExp ≤ 6 * d.pcx.rc.ell + 2 ∧ d.dims.tCells ≤ z2PageCells d.pcx.rc.nMax := by
  obtain ⟨_, _, _, _, _, _, hth, _, _, _, _, _, hpcx, _, _, hmCap, hte, htc, _, _⟩ := h
  rw [hpcx, hte, htc]
  exact bktTableCells_le_z2PageCells hth hmCap

/-- Word-address footprint `[rc.base + rc.offReg 27, rc.base + rc.offReg 27 + rc.regWords)` of
`AuxRegion 27`. -/
@[expose, region_simps] def Aux27Footprint (rc : SlotRouterCtx) : Set ℕ :=
  Set.Ico (rc.base + rc.offReg 27) (rc.base + rc.offReg 27 + rc.regWords)

/-! ### 2. Arbitrary-salt hash evaluator (`evalSaltedAtProg`) -/

/-- Input record `(qenv, sIdx, salt, uVal)` for state-independent salted hash evaluation. -/
structure SaltedEvalInput where
  /-- Quotienting runtime environment (`Seeds 0..31`). -/
  qenv : QEnv
  /-- Seed index `< 32`. -/
  sIdx : ℕ
  /-- Salt word `< 2 ^ SuccinctWhp.bCharWhp n_max`. -/
  salt : ℕ
  /-- Key word `< 2 ^ keyBits U`. -/
  uVal : ℕ

/-- Explicit 33-word register encoding of `SaltedEvalInput`. -/
word_enc_structure saltedEvalInputWords : SaltedEvalInput where
  qenv : encQEnv,
  sIdx : wordWords,
  salt : wordWords,
  uVal : wordWords

instance : WordEncoding SaltedEvalInput := ⟨33, saltedEvalInputWords⟩

/-- State-independent `O_c(1)` wrapper evaluating `(d.salt, d.uVal)` under `Seed d.sIdx`. -/
def evalSaltedAtProg (d : SaltedEvalInput) : Memory.Prog ℕ := do
  if d.sIdx < 32 then
    let powB ← pure (BitPackedDoubleTabulation.hpPowB d.qenv.hp)
    if d.salt < powB then
      let mHalf ← pure (BitPackedDoubleTabulation.hpMaskM d.qenv.hp)
      let maskU ← pure ((mHalf <<< 1) + 1)
      if d.uVal ≤ maskU then
        let sBase ← pure (d.qenv.qp.sBase0 + d.sIdx * d.qenv.qp.sStride)
        let alpha ← Memory.read sBase
        if alpha ≤ mHalf then
          BitPackedDoubleTabulation.evalGenProg (d.qenv.hp, ((sBase, d.salt), d.uVal))
        else pure 0
      else pure 0
    else pure 0
  else pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`evalSaltedAtProg`. -/
theorem realizesBounded_evalSaltedAt :
    RealizesBounded .exact evalSaltedAtProg saltedEvalInputWords WordEncoding.encode
      (fun w d _ => SaltedEvalEnv w d.qenv) (fun _ _ => 0) := by
  unfold evalSaltedAtProg
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen]
  all_goals (
    rcases d with ⟨qenv, sIdx, salt, uVal⟩
    obtain ⟨c, U, k, n_max, base, hth, hn, hnU, hU, hfit, hqenv⟩ := h
    dsimp only at *
    subst hqenv
    have hqw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) ⟨fun _ => 0, 0⟩ :=
      ⟨hth, hn, hnU, hU, hfit, fun _ _ => Nat.zero_le _, rfl⟩
    have g := hqw.geom
    have hw_pow := @Nat.lt_two_pow_self w
    have h64 := g.hm_ge
    have hm_lt_w := g.hm_lt_w
    have hw64 : 64 ≤ w := by omega
    have h32_w : 32 < 2 ^ w :=
      (by decide : 32 < 2 ^ 6).trans (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    have h2_w : 2 ≤ 2 ^ w :=
      (by decide : 2 ≤ 2 ^ 6).trans (Nat.pow_le_pow_right two_pos (by omega : 6 ≤ w))
    have hmask_lt : ((BitPackedDoubleTabulation.hpMaskM (mkQEnv c U w k n_max base).hp <<< 1) + 1) <
        2 ^ w := by
      dsimp only [mkQEnv, BitPackedDoubleTabulation.hpMaskM_mk]
      have hw0_pos : 0 < SuccinctWhp.w0Whp U := SuccinctWhp.w0Whp_pos U
      have hw0_le : SuccinctWhp.w0Whp U ≤ w := g.hmax_a ▸ g.ha_le_w
      rw [Nat.shiftLeft_eq, pow_one]
      have h1 : 1 ≤ 2 ^ (SuccinctWhp.w0Whp U - 1) := Nat.two_pow_pos _
      have h2 : 2 ^ SuccinctWhp.w0Whp U = 2 ^ (SuccinctWhp.w0Whp U - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hw0_pos, Nat.pow_succ]
      have h3 : 2 ^ SuccinctWhp.w0Whp U ≤ 2 ^ w := Nat.pow_le_pow_right two_pos hw0_le
      omega)
  all_goals first
    | exact h2_w
    | exact h32_w
    | exact hmask_lt
    | omega
    | exact (hqw.seedSlot ‹sIdx < 32›).baseFits
    | exact ⟨(hqw.seedSlot ‹sIdx < 32›).hashEnv, by omega, ‹_›, by omega⟩

attribute [irreducible] evalSaltedAtProg

private theorem evalSaltedAtProg_eq {c U w k n_max base salt uVal : ℕ} {idx : Fin 32}
    {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hu : uVal < 2 ^ keyBits U) :
    let qenv := mkQEnv c U w k n_max base
    let sAddr := base + headerWords + idx.val * seedSpace c w n_max
    evalSaltedAtProg ⟨qenv, idx.val, salt, uVal⟩ =
        (Memory.read sAddr >>= fun alpha =>
          if alpha ≤ BitPackedDoubleTabulation.hpMaskM qenv.hp then
            BitPackedDoubleTabulation.evalGenProg (qenv.hp, ((sAddr, salt), uVal))
          else pure 0) ∧
      s.mem sAddr ≤ BitPackedDoubleTabulation.hpMaskM qenv.hp := by
  have hsalt_p : salt < BitPackedDoubleTabulation.hpPowB (mkQEnv c U w k n_max base).hp := by
    simpa only [mkQEnv, BitPackedDoubleTabulation.hpPowB_mk] using hsalt
  have hu_le : uVal ≤
      (BitPackedDoubleTabulation.hpMaskM (mkQEnv c U w k n_max base).hp <<< 1) + 1 :=
    le_maskM_of_lt_keyBits hw hu le_rfl
  have hs_eq : (mkQEnv c U w k n_max base).qp.sBase0 +
      idx.val * (mkQEnv c U w k n_max base).qp.sStride =
      base + headerWords + idx.val * seedSpace c w n_max := by
    dsimp only [mkQEnv, mkQuotientParams]
  have halpha_le : s.mem (base + headerWords + idx.val * seedSpace c w n_max) ≤
      BitPackedDoubleTabulation.hpMaskM (mkQEnv c U w k n_max base).hp := by
    simpa only [hs_eq] using (hw.seedSlot idx.isLt).alphaLe
  refine ⟨?_, halpha_le⟩
  unfold evalSaltedAtProg
  dsimp only
  simp only [idx.isLt, hsalt_p, hu_le, hs_eq, pure_bind, ↓reduceIte]

/-- Read-only `Memory.FramedTriple` specification (`∅` frame, `singleEvalCost c + 1` charges) for
`evalSaltedAtProg`. -/
theorem evalSaltedAtProg_framedTriple {c U w k n_max base salt uVal : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hu : uVal < 2 ^ keyBits U) :
    Memory.FramedTriple w s
      (evalSaltedAtProg ⟨mkQEnv c U w k n_max base, idx.val, salt, uVal⟩)
      (singleEvalCost c + 1) ∅ fun r t =>
        r = evalSingleSeed c U n_max idx θ salt uVal (SuccinctWhp.bCharWhp n_max) ∧
        t = s := by
  obtain ⟨hprog, halpha_le⟩ := evalSaltedAtProg_eq hw hsalt hu
  have hpos : 0 < seedSpace c w n_max := by
    unfold seedSpace BitPackedDoubleTabulation.space
    omega
  have hs_lt_fr : base + headerWords + idx.val * seedSpace c w n_max < s.frontier := by
    have hmul : (idx.val + 1) * seedSpace c w n_max ≤ 32 * seedSpace c w n_max :=
      Nat.mul_le_mul_right _ idx.isLt
    rw [Nat.add_one_mul] at hmul
    omega
  rw [hprog]
  refine Memory.FramedTriple.read_bind hs_lt_fr ?_
  rw [ite_eq_left halpha_le]
  simpa only [mkQEnv_hp] using evalGen_framedTriple (idx := idx) hw hrep hfr hsalt hu

/-- Masking a full `bCharWhp n_max`-bit `evalSingleSeed` output to `sOut` low bits matches
evaluating `evalSingleSeed` directly at output width `sOut`. -/
theorem evalSingleSeed_and_mask_self {c U n_max : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {salt uVal sOut : ℕ} :
    evalSingleSeed c U n_max idx θ salt uVal (SuccinctWhp.bCharWhp n_max) &&& (2 ^ sOut - 1) =
      evalSingleSeed c U n_max idx θ salt uVal sOut := by
  unfold evalSingleSeed
  dsimp only
  set x := BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
    (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
    (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max)
    (θ idx) (⟨salt % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      ⟨uVal % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
  rw [Nat.and_two_pow_sub_one_eq_mod x.val (SuccinctWhp.bCharWhp n_max), Nat.mod_eq_of_lt x.isLt]

/-- Exact `ValidHistory`, `memoryCost`, `clientState`, and masked `clientResult` spec for
`evalSaltedAtProg`. -/
theorem evalSaltedAtProg_spec {c U w k n_max base salt uVal : ℕ} {idx : Fin 32}
    {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hsalt : salt < 2 ^ SuccinctWhp.bCharWhp n_max) (hu : uVal < 2 ^ keyBits U) :
    let prog := evalSaltedAtProg ⟨mkQEnv c U w k n_max base, idx.val, salt, uVal⟩
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s = singleEvalCost c + 1 ∧
      (Memory.spec 0).clientState s prog = s ∧
      ∀ sOut, ((Memory.spec 0).clientResult s prog) &&& (2 ^ sOut - 1) =
        evalSingleSeed c U n_max idx θ salt uVal sOut := by
  have hft := evalSaltedAtProg_framedTriple (idx := idx) hw hrep hfr hsalt hu
  obtain ⟨r, t, hr_eq, ht_eq, -, -, hres_eq, hst_eq⟩ := hft.exists_eq
  obtain ⟨hprog, halpha_le⟩ := evalSaltedAtProg_eq hw hsalt hu
  have hcost : memoryCost (evalSaltedAtProg ⟨mkQEnv c U w k n_max base, idx.val, salt, uVal⟩) s =
      singleEvalCost c + 1 := by
    rw [hprog]
    simp only [memoryCost_bind', show memoryCost (Memory.read _) s = 1 from rfl,
      show (Memory.spec 0).clientState s (Memory.read _) = s from rfl,
      show (Memory.spec 0).clientResult s (Memory.read _) = s.mem _ from rfl,
      halpha_le, ↓reduceIte, BitPackedDoubleTabulation.memoryCost_evalGenProg]
    dsimp only [mkQEnv, BitPackedDoubleTabulation.hpD_mk, BitPackedDoubleTabulation.hpCTab_mk]
    unfold singleEvalCost
    omega
  refine ⟨Memory.FramedTriple.validHistory hft, hcost, ht_eq.trans hst_eq, fun sOut => ?_⟩
  rw [hr_eq, hres_eq]
  exact evalSingleSeed_and_mask_self

/-! ### 3. `AuxRegion 27` capacity fit, memory congruence, and cross-invariant framing -/

/-- `AuxRegion 27` holds `z2PageCells n_max + z2CapKick c n_max + 2` `ptrBits n_max`-bit entries
inside one `auxRegionWords w n_max` stride and fits in `w`-bit addresses. -/
theorem aux27_cap_fit {c w n_max base : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + headerWords + hashTotalWords c w n_max + auxTotalWords w n_max)) :
    let rc := mkSlotRouterCtx c w n_max base
    let cap27 := z2PageCells n_max + z2CapKick c n_max + 2
    packedWords cap27 rc.ptrB w ≤ rc.regWords ∧
      Fits w (rc.base + rc.offReg 27 + packedWords cap27 rc.ptrB w) ∧
      Fits w rc.base ∧
      Fits w cap27 := by
  intro rc cap27
  have hw := w_pos_of_kickThreshold hth hn
  have hbits := (routerAuxBits_le_nMax hth).2.2.2.2.2
  have hpw : packedWords cap27 (ptrBits n_max) w ≤ auxRegionWords w n_max :=
    packedWords_le_auxRegionWords hw hbits
  have h28 : 28 * auxRegionWords w n_max ≤ 32 * auxRegionWords w n_max :=
    Nat.mul_le_mul_right _ (by decide)
  have hfit27 : Fits w (rc.base + rc.offReg 27 + packedWords cap27 rc.ptrB w) := by
    have haux_tot : auxTotalWords w n_max = 32 * auxRegionWords w n_max := by
      unfold auxTotalWords auxRegionWords numAuxRegions
      rfl
    dsimp only [rc, mkSlotRouterCtx, SlotRouterCtx.offReg]
    unfold offAuxRegion
    rw [haux_tot] at hfit
    exact hfit.of_le (by omega)
  have hcap_le_n : cap27 ≤ n_max :=
    (Nat.le_mul_of_pos_right _ (ptrBits_pos n_max)).trans hbits
  exact ⟨hpw, hfit27, hfit27.of_le (by omega), hcap_le_n.trans_lt hn⟩

/-- Heap-frame congruence for `LevelTabsRep ltp k` across memories agreeing on `ltp.region`. -/
theorem levelTabsRep_congr_mem {ltp : LevelTabsParams} {k : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hw : 0 < ltp.frp.w) (hrep : LevelTabsRep ltp k m₁)
    (heq : ∀ a ∈ ltp.region, m₂ a = m₁ a) : LevelTabsRep ltp k m₂ := by
  have hcongr {idx : ℕ} (hidx : idx < ltp.ell + 2) :
      readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w m₂ idx =
        readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w m₁ idx :=
    readPacked_congr hw (N := ltp.ell + 2) (fun a ha => heq a ha) hidx
  exact ⟨fun j hj => (hcongr (by omega)).trans (hrep.1 j hj),
    (hcongr (by omega)).trans hrep.2.1, (hcongr (by omega)).trans hrep.2.2⟩

/-- Pointwise memory congruence for `slotRecordAt pcx k`. -/
theorem slotRecordAt_congr_mem {pcx : SlotPayloadCtx} {k : ℕ} {m₁ m₂ : ℕ → ℕ}
    {coArr : ℕ → MiniArray ℕ pcx.dims.coDepthG} {offArr : ℕ → MiniArray ℕ pcx.dims.baseG}
    {slot : ℕ}
    (hocc : slot < pcx.rc.nMax →
      readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w m₂ slot =
        readPacked (pcx.rc.base + pcx.arrs.offOcc) 1 pcx.rc.w m₁ slot)
    (hquot : slot < pcx.rc.nMax →
      readPacked (pcx.rc.base + pcx.arrs.offQuot) pcx.arrs.quotBits pcx.rc.w m₂ slot =
        readPacked (pcx.rc.base + pcx.arrs.offQuot) pcx.arrs.quotBits pcx.rc.w m₁ slot)
    (hval : slot < pcx.rc.nMax →
      readPacked (pcx.rc.base + pcx.arrs.offVal) pcx.arrs.valBits pcx.rc.w m₂ slot =
        readPacked (pcx.rc.base + pcx.arrs.offVal) pcx.arrs.valBits pcx.rc.w m₁ slot)
    (hbw : slot < pcx.rc.nMax → bWrapAt pcx.rc m₂ slot = bWrapAt pcx.rc m₁ slot)
    (hz2 : pcx.rc.z1Slots ≤ slot → slot < pcx.rc.nMax →
      z2SlotFcAt pcx.rc m₂ (slot - pcx.rc.z1Slots) =
        z2SlotFcAt pcx.rc m₁ (slot - pcx.rc.z1Slots) ∧
      z2SlotSPrefAt pcx.rc m₂ (slot - pcx.rc.z1Slots) =
        z2SlotSPrefAt pcx.rc m₁ (slot - pcx.rc.z1Slots)) :
    slotRecordAt pcx k m₂ coArr offArr slot = slotRecordAt pcx k m₁ coArr offArr slot := by
  unfold slotRecordAt
  by_cases hcond : slot < pcx.rc.nMax ∧ 0 < pcx.dims.coDepthG ∧ 0 < pcx.dims.baseG ∧
      0 < pcx.dims.cPerFac
  swap
  · rw [dite_eq_right hcond, dite_eq_right hcond]
  rw [dite_eq_left hcond, dite_eq_left hcond, hocc hcond.1]
  split_ifs with hocc0 hz1
  · rfl
  · rw [hquot hcond.1, hval hcond.1, hbw hcond.1]
  · obtain ⟨hfc, hsp⟩ := hz2 (Nat.le_of_not_lt hz1) hcond.1
    rw [hquot hcond.1, hval hcond.1, hbw hcond.1]
    simp only [hfc, hsp]

private theorem ltp_region_bounds_mkSlotPayloadCtx {c U V w k n_max base a : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    (ha : a ∈ (mkSlotPayloadCtx c U V w k n_max base).ltp.region) :
    base + offAuxRegion c w n_max 1 ≤ a ∧ a < base + offAuxRegion c w n_max 2 := by
  have hrc := slotRouterEnv_mkSlotRouterCtx hth hn (fits_hSpace_of_totalSpace hfit)
  have hcub_pos : 0 < (mkSlotPayloadCtx c U V w k n_max base).rc.numCubbies :=
    Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds hth).bot_lt
  have hltp_pw := ltp_packedWords_le hrc hcub_pos
  dsimp only [mkSlotPayloadCtx, mkSlotRouterCtx] at hltp_pw
  simp only [mkSlotPayloadCtx, SlotPayloadCtx.ltp, mkFRTablesParams, mkSlotRouterCtx,
    SlotRouterCtx.offReg, LevelTabsParams.region, Set.mem_Ico, offAuxRegion_add,
    Nat.zero_add] at ha
  have h12 : offAuxRegion c w n_max 1 + auxRegionWords w n_max = offAuxRegion c w n_max 2 := by
    rw [← Nat.one_mul (auxRegionWords w n_max), offAuxRegion_add]
  omega

/-- Every word in `(mkFRTablesParams c w n_max base).allRegion` lies inside `AuxRegion 0` or
`AuxRegions 2..3`. -/
theorem frp_allRegion_bounds_mkSlotPayloadCtx {c w n_max base a : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (ha : a ∈ (mkFRTablesParams c w n_max base).allRegion) :
    (base + offAuxRegion c w n_max 0 ≤ a ∧ a < base + offAuxRegion c w n_max 1) ∨
      (base + offAuxRegion c w n_max 2 ≤ a ∧ a < base + offAuxRegion c w n_max 4) := by
  have hw := w_pos_of_kickThreshold hth hn
  have hbits := frTablesBits_le_nMax hth
  have hpw0 := packedWords_le_auxRegionWords hw hbits.1
  have hpw2 := packedWords_le_auxRegionWords hw hbits.2.1
  have hpw3 := packedWords_le_auxRegionWords hw hbits.2.2
  have h01 := offAuxRegion_succ_le (c := c) (w := w) (n_max := n_max) (by decide : 0 + 1 ≤ 1)
  have h24 := offAuxRegion_succ_le (c := c) (w := w) (n_max := n_max) (by decide : 2 + 1 ≤ 4)
  have h34 := offAuxRegion_succ_le (c := c) (w := w) (n_max := n_max) (by decide : 3 + 1 ≤ 4)
  simp only [mkFRTablesParams, FRTablesParams.allRegion,
    FRTablesParams.popRegion, FRTablesParams.selRegion, FRTablesParams.kickRegion,
    Set.mem_union, Set.mem_Ico] at ha
  rcases ha with (hP | hS) | hK
  · exact Or.inl ⟨hP.1, by omega⟩
  · exact Or.inr ⟨hS.1, by omega⟩
  · have := offAuxRegion_mono (c := c) (w := w) (n_max := n_max) (by decide : 2 ≤ 3)
    exact Or.inr ⟨by omega, by omega⟩

private theorem not_aux27_of_lt_or_hSpace {c U V w k n_max base : ℕ} :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    (∀ a < base + offAuxRegion c w n_max 27, a ∉ Aux27Footprint pcx.rc) ∧
      (∀ a, base + (largeParams c U V w k n_max).hSpace ≤ a → a ∉ Aux27Footprint pcx.rc) := by
  intro pcx
  refine ⟨fun a ha hin => ?_, fun a ha hin => ?_⟩
  · simp only [Aux27Footprint, Set.mem_Ico, pcx, mkSlotPayloadCtx, mkSlotRouterCtx,
      SlotRouterCtx.offReg] at hin
    unfold offAuxRegion at ha hin
    omega
  · simp only [Aux27Footprint, Set.mem_Ico, pcx, mkSlotPayloadCtx, mkSlotRouterCtx,
      SlotRouterCtx.offReg] at hin
    have hph : (largeParams c U V w k n_max).hSpace =
        headerWords + hashTotalWords c w n_max + 32 * auxRegionWords w n_max := rfl
    have h28 : 28 * auxRegionWords w n_max ≤ 32 * auxRegionWords w n_max :=
      Nat.mul_le_mul_right _ (by decide)
    unfold offAuxRegion at hin
    omega

private theorem readPacked_aux_congr_of_outside_aux27 {c U V w k n_max base : ℕ}
    {s s' : Memory.State} (hw : 0 < w)
    (hout : ∀ a ∉ Aux27Footprint (mkSlotPayloadCtx c U V w k n_max base).rc, s'.mem a = s.mem a)
    {j N b : ℕ} (hj : j ≤ 26) (hbits : N * b ≤ n_max) {idx : ℕ} (hidx : idx < N) :
    readPacked (base + offAuxRegion c w n_max j) b w s'.mem idx =
      readPacked (base + offAuxRegion c w n_max j) b w s.mem idx := by
  refine readPacked_congr hw (N := N) (fun addr haddr => hout addr ?_) hidx
  have hpw := packedWords_le_auxRegionWords hw hbits
  refine (not_aux27_of_lt_or_hSpace (c := c) (U := U) (V := V) (k := k)).1 addr ?_
  unfold offAuxRegion at haddr ⊢
  have : (j + 1) * auxRegionWords w n_max ≤ 27 * auxRegionWords w n_max :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_one_mul] at this
  omega

private theorem hvba_outside_aux27 {c U V w k n_max base : ℕ}
    {s s' : Memory.State} (vp : VBAParams) {arr : ℕ → MiniArray ℕ vp.G}
    (hout : ∀ a ∉ Aux27Footprint (mkSlotPayloadCtx c U V w k n_max base).rc, s'.mem a = s.mem a)
    (hvba_env : VBAEnv vp.frp.w vp) (hvb : vp.frp.base = base)
    (hvr : vp.regWords = auxRegionWords w n_max)
    (hva : vp.offAux + 3 * auxRegionWords w n_max ≤ offAuxRegion c w n_max 27)
    (hvm : vp.offMeta = offMeta (largeParams c U V w k n_max))
    (hrep : VarBitArrayRep vp arr s.mem) :
    VarBitArrayRep vp arr s'.mem := by
  obtain ⟨hnot_below, hnot_above⟩ := not_aux27_of_lt_or_hSpace (c := c) (U := U) (V := V)
    (k := k) (w := w) (n_max := n_max) (base := base)
  have hiI : vp.instIdx < 3 := hvba_env.instIdx_lt
  have hhdr_lt : ∀ off < 2, vp.frp.base + 16 + 2 * vp.instIdx + off <
      base + offAuxRegion c w n_max 27 := fun off hoff => by
    rw [hvb]
    unfold offAuxRegion headerWords
    omega
  refine VarBitArrayRep.congr_mem hvba_env hrep
    ⟨by simpa only [Nat.add_zero] using hout _ (hnot_below _ (hhdr_lt 0 (by decide))),
      hout _ (hnot_below _ (hhdr_lt 1 (by decide)))⟩
    (fun addr haddr => hout addr (hnot_below addr (by
      rw [hvb, hvr] at haddr
      omega)))
    (fun p _ => ?_)
  rw [hout _ (hnot_above _ ?_)]
  rw [hvb, hvm]
  unfold offMeta offElev offOcc offVal offQuot
  have := Nat.zero_le (p / vp.frp.w)
  omega

/-- Preservation of `SeedPrefixRep`, `FRTablesRep`, `LevelTabsRep`, `VarBitArrayRep` (`coVBA`,
`offVBA`, `sPrefVBAParams`), and `slotRecordAt` across any transition modifying only
`AuxRegion 27`. -/
theorem slotDecodeInvs_of_outside_aux27 {c U V w k n_max base : ℕ}
    {θ : KickSeedPrefix c U n_max 32} {s s' : Memory.State}
    (hth : kickThreshold c ≤ n_max) (hn : n_max < 2 ^ w)
    (hfit : Fits w (base + totalSpace (largeParams c U V w k n_max)))
    {coArr : ℕ → MiniArray ℕ (cubbyCoDepthG (Dynamic.logLogFactor n_max))}
    {offArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    {spArr : ℕ → MiniArray ℕ (baseSubChunk n_max)}
    (hout : ∀ a ∉ Aux27Footprint (mkSlotPayloadCtx c U V w k n_max base).rc,
      s'.mem a = s.mem a) :
    let pcx := mkSlotPayloadCtx c U V w k n_max base
    (SeedPrefixRep base c U w n_max 32 θ s.mem → SeedPrefixRep base c U w n_max 32 θ s'.mem) ∧
      (FRTablesRep pcx.frp s.mem → FRTablesRep pcx.frp s'.mem) ∧
      (LevelTabsRep pcx.ltp k s.mem → LevelTabsRep pcx.ltp k s'.mem) ∧
      (VarBitArrayRep pcx.coVBA coArr s.mem → VarBitArrayRep pcx.coVBA coArr s'.mem) ∧
      (VarBitArrayRep pcx.offVBA offArr s.mem → VarBitArrayRep pcx.offVBA offArr s'.mem) ∧
      (VarBitArrayRep (sPrefVBAParams pcx) spArr s.mem →
        VarBitArrayRep (sPrefVBAParams pcx) spArr s'.mem) ∧
      (∀ slot, slotRecordAt pcx k s'.mem coArr offArr slot =
        slotRecordAt pcx k s.mem coArr offArr slot) := by
  intro pcx
  have hw := w_pos_of_kickThreshold hth hn
  obtain ⟨hcoEnv, hoffEnv⟩ := coOffVBAEnv_mkSlotPayloadCtx hth hn hfit
  have hsp_env := sPrefVBAEnv_mkSlotPayloadCtx (k := k) hth hn hfit
  obtain ⟨hnot_below, hnot_above⟩ := not_aux27_of_lt_or_hSpace (c := c) (U := U) (V := V)
    (k := k) (w := w) (n_max := n_max) (base := base)
  have hreg27 {r : ℕ} (hr : r + 3 ≤ 27) :
      pcx.rc.offReg r + 3 * auxRegionWords w n_max ≤ offAuxRegion c w n_max 27 := by
    dsimp only [pcx, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
    rw [offAuxRegion_add, Nat.zero_add, offAuxRegion_add]
    exact offAuxRegion_mono hr
  refine ⟨?_, ?_, ?_,
    hvba_outside_aux27 pcx.coVBA hout hcoEnv rfl rfl (hreg27 (by decide)) rfl,
    hvba_outside_aux27 pcx.offVBA hout hoffEnv rfl rfl (hreg27 (by decide)) rfl,
    hvba_outside_aux27 (sPrefVBAParams pcx) hout hsp_env rfl rfl (hreg27 (by decide)) rfl, ?_⟩
  · intro hs
    refine hs.congr_mem hw fun a _ ha2 => hout a (hnot_below a ?_)
    unfold offAuxRegion hashTotalWords
    have : 32 * seedSpace c w n_max ≤ numHashSeeds c * seedSpace c w n_max :=
      Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds c))
    omega
  · intro hrep
    refine FRTablesRep.congr hw hrep fun a ha => (hout a (hnot_below a ?_)).symm
    have h1 := offAuxRegion_mono (c := c) (w := w) (n_max := n_max) (by decide : 1 ≤ 27)
    have h4 := offAuxRegion_mono (c := c) (w := w) (n_max := n_max) (by decide : 4 ≤ 27)
    rcases frp_allRegion_bounds_mkSlotPayloadCtx hth hn ha with hlo | hhi <;> omega
  · intro hrep
    refine levelTabsRep_congr_mem hw hrep fun a ha => hout a (hnot_below a ?_)
    have h2 := offAuxRegion_mono (c := c) (w := w) (n_max := n_max) (by decide : 2 ≤ 27)
    have hl := ltp_region_bounds_mkSlotPayloadCtx hth hn hfit ha
    omega
  · intro slot
    have hrb := routerAuxBits_le_nMax hth
    have hmain {off N b : ℕ} (hoff : (largeParams c U V w k n_max).hSpace ≤ off) {idx : ℕ}
        (hidx : idx < N) : readPacked (base + off) b w s'.mem idx =
          readPacked (base + off) b w s.mem idx :=
      readPacked_congr hw (N := N) (fun a ha => hout a (hnot_above a (by omega))) hidx
    have haux_j {j N b idx : ℕ} (hj : j ≤ 26) (hb : N * b ≤ n_max) (hidx : idx < N) :
        readPacked (pcx.rc.base + pcx.rc.offReg j) b w s'.mem idx =
          readPacked (pcx.rc.base + pcx.rc.offReg j) b w s.mem idx := by
      have hreg : pcx.rc.base + pcx.rc.offReg j = base + offAuxRegion c w n_max j := by
        dsimp only [pcx, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.offReg]
        rw [offAuxRegion_add, Nat.zero_add]
      rw [hreg]
      exact readPacked_aux_congr_of_outside_aux27 (U := U) (V := V) (k := k) hw hout hj hb hidx
    refine slotRecordAt_congr_mem
      (fun hs => hmain ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hs)
      (fun hs => hmain le_rfl hs) (fun hs => hmain (Nat.le_add_right _ _) hs)
      (fun hs => haux_j (by decide : 4 ≤ 26) (Nat.mul_one n_max).le hs) fun hz1 hs => ?_
    have hz2 : slot - pcx.rc.z1Slots < zone2Slots n_max := by
      dsimp only [pcx, mkSlotPayloadCtx, mkSlotRouterCtx, SlotRouterCtx.z1Slots,
        totalCubbies] at hs hz1 ⊢
      unfold zone2Slots cubbySize cubbyExp
      omega
    exact ⟨haux_j (by decide : 7 ≤ 26) hrb.2.2.1 hz2,
      haux_j (by decide : 23 ≤ 26) hrb.2.2.2.1 hz2⟩

/-! ### 4. Closed non-vacuity and concrete execution witness -/

private def witM : ℕ := bMinKick 1
private def witNMax : ℕ := kickThreshold 1
private def witW : ℕ := 2 * witM + 100

private theorem wit_hth : kickThreshold 1 ≤ witNMax := le_rfl
private theorem wit_n_eq : kickThreshold 1 = witNMax := rfl
private theorem wit_w_eq : 2 * bMinKick 1 + 100 = witW :=
  (congrArg (2 * · + 100) (rfl : bMinKick 1 = witM)).trans (rfl : 2 * witM + 100 = witW)

private theorem wit_hn_lt : witNMax < 2 ^ witW :=
  Nat.pow_lt_pow_right Nat.one_lt_two (by
    have := le_bMinKick 1
    change witM < 2 * witM + 100
    omega)

private theorem witness_total_fits :
    Fits witW (totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax)) := by
  have hm26 : 26224640 ≤ witM := le_bMinKick 1
  have hw_def : witW = 2 * witM + 100 := rfl
  have hn_eq : witNMax = 2 ^ witM := rfl
  have hkt := totalSpace_largeParams_le_kickTreeWords (c := 1) (U := witNMax) (V := witNMax)
    (w := witW) (k := 1) (n_max := witNMax) (by omega) le_rfl
  have hopt : Dynamic.optBits witNMax witNMax witNMax ≤ witNMax * witM := by
    unfold Dynamic.optBits
    rw [Nat.choose_self, show Nat.clog 2 1 = 0 from by decide, Nat.zero_add]
    exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow hn_eq.le)
  have hil : max (Nat.iterLog 2 witNMax) 1 ≤ witW := by
    have hlog : Nat.iterLog 2 witNMax ≤ witM := by
      change Nat.log 2 (Nat.log 2 (2 ^ witM)) ≤ witM
      rw [Nat.log_pow Nat.one_lt_two]
      exact Nat.log_le_self 2 witM
    exact max_le (by omega) (by omega)
  have hnum : Dynamic.optBits witNMax witNMax witNMax +
      (metaMult + 8 + numAuxRegions) * witNMax * max (Nat.iterLog 2 witNMax) 1 + witW - 1 <
      witW * (65577 * witNMax + 1) := by
    have h1 : Dynamic.optBits witNMax witNMax witNMax ≤ witNMax * witW :=
      hopt.trans (Nat.mul_le_mul_left _ (by omega))
    have h2 : (metaMult + 8 + numAuxRegions) * witNMax * max (Nat.iterLog 2 witNMax) 1 ≤
        65576 * witNMax * witW :=
      Nat.mul_le_mul le_rfl hil
    rw [Nat.mul_add, mul_one, Nat.mul_comm witW (65577 * witNMax), show 65577 * witNMax * witW =
      witNMax * witW + 65576 * witNMax * witW by
        rw [show (65577 : ℕ) = 1 + 65576 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_mul]]
    omega
  have hsc : spaceConst 1 ≤ witNMax := by
    have hsc_le : spaceConst 1 ≤ 30000 := by
      unfold spaceConst headerWords numHashSeeds numAuxRegions SuccinctWhp.cEff
      decide
    exact hsc_le.trans (hn_eq ▸ (by decide : 30000 ≤ 2 ^ 15).trans
      (Nat.pow_le_pow_right two_pos (by omega)))
  have hdiv : (Dynamic.optBits witNMax witNMax witNMax +
      (metaMult + 8 + numAuxRegions) * witNMax * max (Nat.iterLog 2 witNMax) 1 + witW - 1) /
      witW ≤ 65577 * witNMax := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hnum)
  have hle : totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax) ≤ 65578 * witNMax := by
    unfold kickTreeWords at hkt
    rw [show (1 + 1 : ℕ) = 2 from rfl] at hkt
    omega
  have hlt : 65578 * witNMax < 2 ^ (witM + 17) := by
    rw [hn_eq, Nat.add_comm witM 17, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
  exact hle.trans_lt (hlt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))

private theorem wit_hfit0 :
    Fits witW (0 + totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax)) :=
  Eq.mpr (congrArg (Fits witW) (Nat.zero_add _)) witness_total_fits

private theorem wit_hle_seeds :
    0 + headerWords + 32 * seedSpace 1 witW witNMax ≤ offAuxRegion 1 witW witNMax 0 ∧
      offAuxRegion 1 witW witNMax 0 ≤
        totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax) := by
  have h32s : 32 * seedSpace 1 witW witNMax ≤ hashTotalWords 1 witW witNMax :=
    Nat.mul_le_mul_right _ ((by decide : 32 ≤ 64).trans (sixtyFour_le_numHashSeeds 1))
  have h0_tot := (offAuxRegion_mono (c := 1) (w := witW) (n_max := witNMax)
    (by decide : 0 ≤ 32)).trans (offAuxRegion_32_le_totalSpace 1 witNMax witNMax witW 1 witNMax)
  refine ⟨?_, h0_tot⟩
  unfold offAuxRegion
  omega

/-- Given any word-bounded initial memory `m₀` vanishing below `offAuxRegion 1 w n_max 32`,
constructs an initialized large-regime arena witness at `c = 1`, `U = V = n_max = kickThreshold 1`,
`w = 2 * bMinKick 1 + 100`, `k = 1`, and `base = 0`, with zeroed seeds, empty `VarBitArray`
instances, and `m₀` preserved on every word outside `AuxRegions 0..3` below `frontier`. -/
theorem SaltBuildEnv.exists_init_witness (m₀ : ℕ → ℕ)
    (hm₀_wf : ∀ a, m₀ a < 2 ^ (2 * bMinKick 1 + 100))
    (hm₀_z : ∀ a < offAuxRegion 1 (2 * bMinKick 1 + 100) (kickThreshold 1) 32, m₀ a = 0) :
    let n_max := kickThreshold 1
    let w := 2 * bMinKick 1 + 100
    let pcx := mkSlotPayloadCtx 1 n_max n_max w 1 n_max 0
    ∃ t₂ : Memory.State,
      Memory.WellFormed w t₂ ∧
      t₂.frontier = totalSpace (largeParams 1 n_max n_max w 1 n_max) ∧
      FRTablesRep pcx.frp t₂.mem ∧ LevelTabsRep pcx.ltp 1 t₂.mem ∧
      VarBitArrayRep pcx.coVBA (fun _ => MiniArray.init 0) t₂.mem ∧
      VarBitArrayRep pcx.offVBA (fun _ => MiniArray.init 0) t₂.mem ∧
      VarBitArrayRep (sPrefVBAParams pcx) (fun _ => MiniArray.init 0) t₂.mem ∧
      SeedPrefixRep 0 1 n_max w n_max 32
        (extractSeedPrefix 0 1 n_max w n_max 32 (fun _ => 0)) t₂.mem ∧
      ∀ x < totalSpace (largeParams 1 n_max n_max w 1 n_max),
        x < offAuxRegion 1 w n_max 0 ∨ offAuxRegion 1 w n_max 4 ≤ x → t₂.mem x = m₀ x := by
  rw [wit_w_eq] at hm₀_wf hm₀_z ⊢
  rw [wit_n_eq] at hm₀_z ⊢
  dsimp only
  set pcx := mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0
  have hpre := slotPayloadPre_mkSlotPayloadCtx (c := 1) (U := witNMax) (V := witNMax) (k := 1)
    (base := 0) (s := ⟨m₀, totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax)⟩)
    wit_hth wit_hn_lt wit_hn_lt.le wit_hn_lt.le wit_hfit0 (Nat.zero_add _).le
  have hsp_env := sPrefVBAEnv_mkSlotPayloadCtx (c := 1) (U := witNMax) (V := witNMax) (k := 1)
    (base := 0) wit_hth wit_hn_lt wit_hfit0
  obtain ⟨_, t₁, _, _, _, hmod₁, hfr₁, hwf₁, hrep₁⟩ := (framedTriple_initFRTablesGen pcx.frp
    ⟨m₀, totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax)⟩
    ⟨witness_total_fits, hm₀_wf⟩ hpre.frpValid).exists_eq
  obtain ⟨_, _, hltp_pre⟩ := vbaPre_of_pre hpre
    (Nat.mul_pos (Nat.two_pow_pos _) (cubbiesPerFac_bounds wit_hth).bot_lt)
  have hdisj₁ : Disjoint pcx.ltp.region pcx.ltp.frp.allRegion :=
    Set.disjoint_left.mpr fun a ha hfrp => by
      have hl := ltp_region_bounds_mkSlotPayloadCtx wit_hth wit_hn_lt wit_hfit0 ha
      rcases frp_allRegion_bounds_mkSlotPayloadCtx wit_hth wit_hn_lt hfrp with hlo | hhi <;> omega
  obtain ⟨_, t₂, _, _, _, hmod₂, hlvl₂, hfr₂, hwf₂, hrep₂⟩ :=
    (framedTriple_initLevelTabsGen (k := 1) ⟨hltp_pre.1, hfr₁ ▸ hltp_pre.2.1, hfr₁ ▸ hltp_pre.2.2⟩
      hrep₁ hwf₁ hdisj₁).exists_eq
  have h32 := offAuxRegion_32_le_totalSpace 1 witNMax witNMax witW 1 witNMax
  have hm {a b} (h : a ≤ b) := offAuxRegion_mono (c := 1) (w := witW) (n_max := witNMax) h
  have h0_32 := hm (by decide : 0 ≤ 32)
  have hclr : ∀ x < totalSpace (largeParams 1 witNMax witNMax witW 1 witNMax),
      x < offAuxRegion 1 witW witNMax 0 ∨ offAuxRegion 1 witW witNMax 4 ≤ x → t₂.mem x = m₀ x :=
    fun x hx h => by
      have ⟨h01, h12⟩ := And.intro (hm (by decide : 0 ≤ 1)) (hm (by decide : 1 ≤ 2))
      have h24 := hm (by decide : 2 ≤ 4)
      refine (hmod₂.2 x (hfr₁.symm ▸ hx) fun hltp => ?_).trans (hmod₁.2 x hx fun hfrp => ?_)
      · have := ltp_region_bounds_mkSlotPayloadCtx wit_hth wit_hn_lt wit_hfit0 hltp
        omega
      · rcases frp_allRegion_bounds_mkSlotPayloadCtx wit_hth wit_hn_lt hfrp with hlo | hhi <;> omega
  have hz {x} (hx : x < offAuxRegion 1 witW witNMax 32)
      (h : x < offAuxRegion 1 witW witNMax 0 ∨ offAuxRegion 1 witW witNMax 4 ≤ x) : t₂.mem x = 0 :=
    (hclr x (hx.trans_le h32) h).trans (hm₀_z x hx)
  have hvba0 (vp : VBAParams) (henv : VBAEnv vp.frp.w vp) (h16 : vp.frp.base = 0) {r : ℕ}
      (hr : 4 ≤ r ∧ r + 3 ≤ 32) (hoff : vp.offAux = offAuxRegion 1 witW witNMax r)
      (hreg : vp.regWords = auxRegionWords witW witNMax) :
      VarBitArrayRep vp (fun _ => MiniArray.init 0) t₂.mem := by
    have hinst := henv.instIdx_lt
    have hlo := (hm hr.1).trans_eq hoff.symm
    have hhi : vp.offAux + 3 * vp.regWords ≤ offAuxRegion 1 witW witNMax 32 :=
      hoff ▸ hreg ▸ offAuxRegion_add ▸ hm hr.2
    have h64 : 64 ≤ offAuxRegion 1 witW witNMax 0 :=
      (Nat.le_add_right headerWords _).trans (Nat.le_add_right _ _)
    exact vbaRep_of_zero henv
      ⟨hz (by omega) (Or.inl (by omega)), hz (by omega) (Or.inl (by omega))⟩
      fun a ⟨ha1, ha2⟩ => hz (by omega) (Or.inr (by omega))
  have hreg_off (r : ℕ) : pcx.rc.offReg r = offAuxRegion 1 witW witNMax r :=
    (offAuxRegion_add (c := 1) (w := witW) (n_max := witNMax) (r := 0) (k := r)).trans
      (by rw [Nat.zero_add])
  refine ⟨t₂, hwf₂, hfr₂.trans hfr₁, hrep₂, hlvl₂,
    hvba0 pcx.coVBA hpre.env.coEnv rfl (by decide) (hreg_off 14) rfl,
    hvba0 pcx.offVBA hpre.env.offEnv rfl (by decide) (hreg_off 17) rfl,
    hvba0 (sPrefVBAParams pcx) hsp_env rfl (by decide) (hreg_off 20) rfl,
    SeedPrefixRep.congr_mem hpre.env.rcEnv.w_pos
      (fun _ => BitPackedDoubleTabulation.seedRep_extractSeed (Nat.two_pow_pos _))
      fun a _ ha2 => hz (ha2.trans_le (wit_hle_seeds.1.trans h0_32))
        (Or.inl (ha2.trans_le wit_hle_seeds.1)), hclr⟩

private example :
    ∃ (c U V w k n_max base : ℕ) (s s' : Memory.State),
      let pcx := mkSlotPayloadCtx c U V w k n_max base
      let qenv := mkQEnv c U w k n_max base
      let θ := extractSeedPrefix base c U w n_max 32 s.mem
      SaltBuildEnv w ⟨pcx, qenv, ⟨2, bktTableExp 2, bktTableCells 2, 0, sMaxKick c n_max⟩⟩ ∧
      SaltedEvalEnv w qenv ∧ bktTableCells 2 ≤ z2PageCells n_max ∧
      Memory.FramedTriple w s (evalSaltedAtProg ⟨qenv, 0, 0, 0⟩) (singleEvalCost c + 1) ∅
        (fun r t => r = evalSingleSeed c U n_max 0 θ 0 0 (SuccinctWhp.bCharWhp n_max) ∧
          t = s) ∧
      (∀ a ∉ Aux27Footprint pcx.rc, s'.mem a = s.mem a) ∧
      SeedPrefixRep base c U w n_max 32 θ s'.mem ∧ FRTablesRep pcx.frp s'.mem ∧
      LevelTabsRep pcx.ltp k s'.mem ∧ VarBitArrayRep pcx.coVBA (fun _ => MiniArray.init 0) s'.mem ∧
      VarBitArrayRep pcx.offVBA (fun _ => MiniArray.init 0) s'.mem ∧
      VarBitArrayRep (sPrefVBAParams pcx) (fun _ => MiniArray.init 0) s'.mem := by
  have hwit := SaltBuildEnv.exists_init_witness (fun _ => 0)
    (fun _ => Nat.two_pow_pos _) (fun _ _ => rfl)
  rw [wit_w_eq, wit_n_eq] at hwit
  obtain ⟨t₂, _, hfr_eq, hrep₂, hlvl₂, hco₂, hoff₂, hsp₂, hseeds₂, _⟩ := hwit
  set pcx := mkSlotPayloadCtx 1 witNMax witNMax witW 1 witNMax 0
  set qenv := mkQEnv 1 witNMax witW 1 witNMax 0
  set θ := extractSeedPrefix 0 1 witNMax witW witNMax 32 t₂.mem
  have hθ_eq : θ = extractSeedPrefix 0 1 witNMax witW witNMax 32 (fun _ => 0) :=
    funext fun i => BitPackedDoubleTabulation.extractSeed_eq_of_seedRep (hseeds₂ i)
  have hseeds₂ := Eq.mp
    (congrArg (fun φ => SeedPrefixRep 0 1 witNMax witW witNMax 32 φ t₂.mem) hθ_eq.symm) hseeds₂
  have hm2_cap : 2 ≤ z2CapKick 1 witNMax := (bktCapKick_le_z2CapKick wit_hth).trans' (by
    unfold bktCapKick
    have := sixtyFive_le_logLogFactor wit_hth
    omega)
  have hsb : SaltBuildEnv witW
      ⟨pcx, qenv, ⟨2, bktTableExp 2, bktTableCells 2, 0, sMaxKick 1 witNMax⟩⟩ :=
    SaltBuildEnv.mk 1 witNMax witNMax 1 witNMax 0 wit_hth wit_hn_lt le_rfl wit_hn_lt.le
      wit_hn_lt.le wit_hfit0 rfl rfl le_rfl hm2_cap rfl rfl (by decide) rfl
  have hle_seeds := wit_hle_seeds.1.trans wit_hle_seeds.2
  have hqw := quotientWitness_of_seedPrefixRep (k := 1) wit_hth wit_hn_lt le_rfl wit_hn_lt.le
    (witness_total_fits.of_le hle_seeds) hseeds₂
  let s' : Memory.State := ⟨Function.update t₂.mem (pcx.rc.base + pcx.rc.offReg 27) 1, t₂.frontier⟩
  have hout : ∀ a ∉ Aux27Footprint pcx.rc, s'.mem a = t₂.mem a := fun a ha =>
    Function.update_of_ne (fun heq => ha ⟨heq.ge, by
      rw [heq]
      exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ (by decide))⟩) 1 t₂.mem
  have hinv := slotDecodeInvs_of_outside_aux27 (c := 1) (U := witNMax) (V := witNMax)
    (k := 1) (θ := θ) wit_hth wit_hn_lt wit_hfit0 (coArr := fun _ => MiniArray.init 0)
    (offArr := fun _ => MiniArray.init 0) (spArr := fun _ => MiniArray.init 0) hout
  exact ⟨1, witNMax, witNMax, witW, 1, witNMax, 0, t₂, s', hsb, hsb.saltedEvalEnv,
    hsb.bktTable_bounds.2,
    evalSaltedAtProg_framedTriple (idx := ⟨0, by decide⟩) hqw hseeds₂
      (hle_seeds.trans_eq hfr_eq.symm) (Nat.two_pow_pos _) (Nat.two_pow_pos _),
    hout, hinv.1 hseeds₂, hinv.2.1 hrep₂, hinv.2.2.1 hlvl₂,
    hinv.2.2.2.1 hco₂, hinv.2.2.2.2.1 hoff₂, hinv.2.2.2.2.2.1 hsp₂⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
