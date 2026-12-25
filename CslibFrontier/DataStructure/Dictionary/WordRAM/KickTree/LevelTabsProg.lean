/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.BallsToSlots.KickTree
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Query
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCode
public import CslibFrontier.Foundations.Data.Nat.IterLog
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg -- shake: keep
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Precomputed Iterated-Log Schedule (`AuxRegion 1`) and Intra-Cubby Depth-Cap Subroutines

This module is an intermediate `#5186` building block establishing co-depth sub-chunk sizing
(`cubbyCoDepthG`) and the width-free Word-RAM schedule-table infrastructure (`LevelTabs`, stored
in `AuxRegion 1`) for the large-capacity quotiented `k`-kick tree
([BenderFarachColtonKuszmaulKuszmaulLiu2022], `arXiv:2111.00602v2`, Sections 3.1, 4.1–4.2, and
5.1).

1. **Schedule Arithmetic (`cubbyCoDepthG`, `cubbyDepth_lt_ell`)**: proves `P.depth < ell` and
   `P.capBits < 2 * ell` for `0 < ell`, together with divisibility and upper bounds for
   elevated-bin sub-chunks `cubbyCoDepthG ell = 2 ^ (6 * ⌊log₂ (6 * ell)⌋)` (matching
   `P.binSize 1` when `1 ≤ P.depth`).
2. **Width-Free `LevelTabs` Initialization (`initLevelTabsGenProg`)**: populates `AuxRegion 1`
   with `Nat.iterLog (j + 1) (2 ^ (6 * ell))` for `j < ell`, `P.depth` at `ell`, and `P.capBits`
   at `ell + 1` using Four-Russians `popcountTab` + `select1Tab` queries (`¬ReadsWidth`, over
   `Basis.exact`, without a `log₂` instruction).
3. **Depth/Bin Readers & `cubbyDepthCapGenProg`**: provides `O(1)` readers
   (`readCubbyDepthGenProg`, `readCubbyOptBinSizeGenProg`) and the `O(P.depth + 1)` depth-cap
   finder (`cubbyDepthCapGenProg`) matching `(P.depthCap hx).val` under `RealizesBounded .exact`
   and `Memory.FramedTriple`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyCoDepthG`: elevated-bin sub-chunk size
  `2 ^ (6 * Nat.log 2 (6 * ell))` (equal to `P.binSize 1` when `1 ≤ P.depth`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.LevelTabsParams`,
  `levelTabsParamsWords`, `LevelTabsParams.region`, `LevelTabsEnv`, `LevelTabsPre`,
  `LevelTabsRep`: 10-word `AuxRegion 1` descriptor, left-associated register encoding, safety
  envelope, frontier precondition, and representation invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.initLevelTabsGenProg`: width-free
  initialization subroutine for `LevelTabsRep`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.readCubbyDepthGenProg`: `O(1)` reader for
  `P.depth`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.readCubbyOptBinSizeGenProg`: `O(1)` reader
  returning `0` at `d = 0` and `P.binSize d` when `1 ≤ d ≤ P.depth`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.CubbyDepthCapInput`,
  `cubbyDepthCapInputWords`, `cubbyDepthCapGenProg`: 11-word input descriptor, left-associated
  register encoding, and `O(P.depth + 1)` depth-cap subroutine.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyDepth_lt_ell`,
  `cubbyCapBits_lt_two_mul_ell`: schedule width bounds for `0 < ell`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.two_le_cubbyCoDepthG`, `cubbyCoDepthG_dvd`,
  `cubbyCoDepthG_le`, `cubbyBinSize_dvd_coDepthG`: sub-chunk divisibility and polynomial growth
  bounds.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_initLevelTabsGen`,
  `realizesBounded_readCubbyDepthGen`, `realizesBounded_readCubbyOptBinSizeGen`,
  `realizesBounded_cubbyDepthCapGen`: frontier-bounded `RealizesBounded .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.framedTriple_initLevelTabsGen`,
  `framedTriple_readCubbyDepthGen`, `framedTriple_readCubbyOptBinSizeGen`,
  `framedTriple_cubbyDepthCapGen`: `Memory.FramedTriple` specifications.

## Implementation notes

* `RealizesBounded .exact` (`work = 0`) charges memory operations via `Memory.charge`; by
  `RealizesBounded` (`Realizes.SpecWith`), native `Basis.exact` instruction counts scale
  linearly as `C * (memoryCost + 1)` (`O(1)` for `readCubbyDepthGenProg` and
  `readCubbyOptBinSizeGenProg`, `O(P.depth + 1)` for `cubbyDepthCapGenProg`).
* `cubbyCoDepthG_eq_iterLog` and `LevelTabsEnv.w_pos` expose a convenience equality and
  positivity lemma; `readCubbyOptBinSizeGenProg_spec` and `cubbyDepthCapGenProg_spec` expose
  `FRQuerySpec` wrappers built via `FRQuerySpec.of_framedTriple`; and `initLevelTabsGenProg_spec`
  unpacks `framedTriple_initLevelTabsGen` into a `Memory.spec 0` conjunction preserving
  `LevelTabsRep`, the frontier, `Memory.WellFormed`, and the write frame outside `ltp.region`
  (callers needing `FRTablesRep ltp.frp t.mem` directly should use
  `framedTriple_initLevelTabsGen`).

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 3.1, 4.1–4.2, and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians

/-! ### 1. Schedule arithmetic and elevated-bin sub-chunk size (`cubbyCoDepthG`) -/

private theorem six_mul_lt_two_pow {ell : ℕ} (hell : 6 ≤ ell) : 6 * ell < 2 ^ ell := by
  rcases (by omega : ell = 6 ∨ ell = 7 ∨ 8 ≤ ell) with rfl | rfl | hell8
  · decide
  · decide
  · calc 6 * ell < 8 * ell := by omega
      _ ≤ ell * ell := Nat.mul_le_mul_right ell hell8
      _ = ell ^ 2 := (Nat.pow_two ell).symm
      _ ≤ 2 ^ ell := Nat.sq_le_two_pow (by omega)

private theorem iterLog_cubby_lt {ell d : ℕ} (hell : 6 ≤ ell) (hd : 1 ≤ d) :
    Nat.iterLog (d + 1) (2 ^ (6 * ell)) < ell := by
  have hle2 : Nat.iterLog (d + 1) (2 ^ (6 * ell)) ≤ Nat.iterLog 2 (2 ^ (6 * ell)) :=
    Nat.iterLog_anti_left _ (by omega)
  have hit2 : Nat.iterLog 2 (2 ^ (6 * ell)) < ell := by
    rw [Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_zero, Nat.log_pow Nat.one_lt_two]
    exact Nat.log_lt_of_lt_pow (by omega) (six_mul_lt_two_pow hell)
  exact hle2.trans_lt hit2

private theorem floorLogStar_cubby_lt {ell : ℕ} (hell : 6 ≤ ell) :
    Nat.floorLogStar (2 ^ (6 * ell)) < ell := by
  have hpow_gt1 : 1 < 2 ^ (6 * ell) := Nat.one_lt_two_pow (by omega)
  have hs1 : Nat.floorLogStar (2 ^ (6 * ell)) = Nat.floorLogStar (6 * ell) + 1 := by
    rw [Nat.floorLogStar_of_gt_one hpow_gt1, Nat.log_pow Nat.one_lt_two]
  rcases (by omega :
      ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ 11 ≤ ell) with
      rfl | rfl | rfl | rfl | rfl | hell11
  · rw [hs1]
    decide
  · rw [hs1]
    decide
  · rw [hs1]
    decide
  · rw [hs1]
    decide
  · rw [hs1]
    decide
  · have h6_gt1 : 1 < 6 * ell := by omega
    have hs2 : Nat.floorLogStar (6 * ell) = Nat.floorLogStar (Nat.log 2 (6 * ell)) + 1 :=
      Nat.floorLogStar_of_gt_one h6_gt1
    have hle_self : Nat.floorLogStar (Nat.log 2 (6 * ell)) ≤ Nat.log 2 (6 * ell) :=
      Nat.floorLogStar_le_self _
    have h6_lt_pow : 6 * ell < 2 ^ (ell - 2) := by
      calc 6 * ell < 9 * (ell - 2) := by omega
        _ ≤ (ell - 2) * (ell - 2) := Nat.mul_le_mul_right (ell - 2) (by omega)
        _ = (ell - 2) ^ 2 := (Nat.pow_two (ell - 2)).symm
        _ ≤ 2 ^ (ell - 2) := Nat.sq_le_two_pow (by omega)
    have hlog_lt : Nat.log 2 (6 * ell) < ell - 2 := Nat.log_lt_of_lt_pow (by omega) h6_lt_pow
    omega

/-- Maximum kick depth `P.depth < ell` for `P = standardParams (6 * ell) (cubbyKickDepth k)` when
`0 < ell`. -/
theorem cubbyDepth_lt_ell {ell : ℕ} (hell : 0 < ell) (k : ℕ) :
    (BallsToSlots.KickTree.standardParams (6 * ell) (cubbyKickDepth k)).depth < ell := by
  change BallsToSlots.KickTree.effectiveDepth (6 * ell) (cubbyKickDepth k) < ell
  unfold BallsToSlots.KickTree.effectiveDepth
  split_ifs with hm
  · exact hell
  · have hstar_lt := floorLogStar_cubby_lt (by omega : 6 ≤ ell)
    exact (min_le_right _ _).trans_lt (by omega)

/-- Auxiliary depth-cap hash bit-width `P.capBits < 2 * ell` when `0 < ell`. -/
theorem cubbyCapBits_lt_two_mul_ell {ell : ℕ} (hell : 0 < ell) (k : ℕ) :
    (BallsToSlots.KickTree.standardParams (6 * ell) (cubbyKickDepth k)).capBits < 2 * ell := by
  change (if BallsToSlots.KickTree.effectiveDepth (6 * ell) (cubbyKickDepth k) = 0 then 0
    else 2 * Nat.iterLog 2 (2 ^ (6 * ell))) < 2 * ell
  split_ifs with h0
  · omega
  · have hm : 32 ≤ 6 * ell := by
      by_contra hm_lt
      exact h0 (by
        unfold BallsToSlots.KickTree.effectiveDepth
        simp only [Nat.not_le.mp hm_lt, ↓reduceIte])
    have hit2 : Nat.iterLog 2 (2 ^ (6 * ell)) < ell := iterLog_cubby_lt (by omega) le_rfl
    omega

/-- Elevated-bin sub-chunk size `2 ^ (6 * ⌊log₂ (6 * ell)⌋)` (equal to `P.binSize 1` when
`1 ≤ P.depth`) for the intra-cubby co-depth `VarBitArray`. -/
@[expose] def cubbyCoDepthG (ell : ℕ) : ℕ :=
  2 ^ (6 * Nat.log 2 (6 * ell))

/-- Equivalent `Nat.iterLog 2` form of `cubbyCoDepthG ell`. -/
theorem cubbyCoDepthG_eq_iterLog (ell : ℕ) :
    cubbyCoDepthG ell = 2 ^ (6 * Nat.iterLog 2 (2 ^ (6 * ell))) := by
  unfold cubbyCoDepthG
  congr 2
  rw [Nat.iterLog_succ, Nat.iterLog_succ, Nat.iterLog_zero, Nat.log_pow Nat.one_lt_two]

/-- Lower bound `2 ≤ cubbyCoDepthG ell` for `0 < ell`. -/
theorem two_le_cubbyCoDepthG {ell : ℕ} (hell : 0 < ell) : 2 ≤ cubbyCoDepthG ell := by
  have h1 : 1 ≤ Nat.log 2 (6 * ell) :=
    Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 1 ≤ 6 * ell)
  exact Nat.pow_le_pow_right two_pos (by omega : 1 ≤ 6 * Nat.log 2 (6 * ell))

/-- Divisibility `cubbyCoDepthG ell ∣ 2 ^ (6 * ell)` for `6 ≤ ell`. -/
theorem cubbyCoDepthG_dvd {ell : ℕ} (hell : 6 ≤ ell) :
    cubbyCoDepthG ell ∣ 2 ^ (6 * ell) := by
  rw [cubbyCoDepthG_eq_iterLog]
  exact Nat.pow_dvd_pow 2 (Nat.six_mul_iterLog_two_two_pow_le (by omega))

/-- Polynomial upper bound `cubbyCoDepthG ell ≤ 46656 * ell ^ 6` for `0 < ell`. -/
theorem cubbyCoDepthG_le {ell : ℕ} (hell : 0 < ell) :
    cubbyCoDepthG ell ≤ 46656 * ell ^ 6 := by
  unfold cubbyCoDepthG
  rw [Nat.mul_comm 6, Nat.pow_mul]
  have hpow_le : 2 ^ Nat.log 2 (6 * ell) ≤ 6 * ell := Nat.pow_log_le_self 2 (by omega)
  calc (2 ^ Nat.log 2 (6 * ell)) ^ 6
      ≤ (6 * ell) ^ 6 := Nat.pow_le_pow_left hpow_le 6
    _ = 46656 * ell ^ 6 := by rw [Nat.mul_pow]

/-- Every elevated kick-tree bin size (`d.val ≠ 0`) divides `cubbyCoDepthG ell`. -/
theorem cubbyBinSize_dvd_coDepthG {ell k : ℕ}
    (d : Fin ((BallsToSlots.KickTree.standardParams (6 * ell) (cubbyKickDepth k)).depth + 1))
    (hd : d.val ≠ 0) :
    (BallsToSlots.KickTree.standardParams (6 * ell) (cubbyKickDepth k)).binSize d ∣
      cubbyCoDepthG ell := by
  rw [cubbyCoDepthG_eq_iterLog]
  refine Nat.pow_dvd_pow 2 ?_
  change (if d.val = 0 then 6 * ell else 6 * Nat.iterLog (d.val + 1) (2 ^ (6 * ell))) ≤ _
  rw [ite_eq_right hd]
  exact Nat.mul_le_mul_left 6 (Nat.iterLog_anti_left _ (by omega))

/-! ### 2. `LevelTabs` (`AuxRegion 1`) and `initLevelTabsGenProg` -/

/-- Ten-word runtime parameter record for `LevelTabs` (`AuxRegion 1`). -/
structure LevelTabsParams where
  /-- Precomputed Four-Russians table parameters (`AuxRegions 0, 2, 3`). -/
  frp : FRTablesParams
  /-- Word offset `offAuxRegion c w n_max 1` of `LevelTabs`. -/
  offLvl : ℕ
  /-- `Dynamic.logLogFactor n_max` (`65 ≤ ell`), also the bit-width of each `LevelTabs` entry. -/
  ell : ℕ
deriving Repr, DecidableEq

/-- Explicit 10-word left-associated register encoding of `LevelTabsParams`. -/
word_enc_structure levelTabsParamsWords : LevelTabsParams where
  frp : frTablesParamsWords,
  offLvl : wordWords,
  ell : wordWords

instance : WordEncoding LevelTabsParams := ⟨10, levelTabsParamsWords⟩

/-- Word span `[base + offLvl, base + offLvl + packedWords (ell + 2) ell w)` of `LevelTabs`. -/
@[expose, region_simps] def LevelTabsParams.region (ltp : LevelTabsParams) : Set ℕ :=
  Set.Ico (ltp.frp.base + ltp.offLvl)
    (ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell ltp.frp.w)

/-- Word-size safety envelope for `ltp : LevelTabsParams` on a `w`-bit Word RAM. -/
structure LevelTabsEnv (w : ℕ) (ltp : LevelTabsParams) : Prop where
  /-- Embedded Four-Russians word width matches `w`. -/
  w_eq : ltp.frp.w = w
  /-- Scale exponent satisfies `65 ≤ ell`. -/
  ell_ge : 65 ≤ ltp.ell
  /-- Four-Russians block width exceeds `8 * ell`. -/
  eight_ell_lt_b : 8 * ltp.ell < ltp.frp.b
  /-- Four blocks fit strictly inside a machine word `w`. -/
  four_b_lt_w : 4 * ltp.frp.b < w
  /-- `LevelTabs` (`AuxRegion 1`) fits in `w`-bit word addresses. -/
  fits_lvl : Fits w (ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w)

/-- Positivity `0 < w` recovered from `LevelTabsEnv`. -/
theorem LevelTabsEnv.w_pos {w : ℕ} {ltp : LevelTabsParams} (h : LevelTabsEnv w ltp) : 0 < w := by
  have := h.eight_ell_lt_b
  have := h.four_b_lt_w
  omega

/-- Combined `LevelTabsEnv`, Four-Russians validity, and frontier safety precondition for
`initLevelTabsGenProg`. -/
@[expose] def LevelTabsPre (w : ℕ) (ltp : LevelTabsParams) (s : Memory.State) : Prop :=
  LevelTabsEnv w ltp ∧ ltp.frp.Valid s.frontier ∧
    ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w ≤ s.frontier

/-- Representation invariant stating that `AuxRegion 1` stores `Nat.iterLog (j + 1) (2 ^ (6 * ell))`
at `j < ell`, `P.depth` at `ell`, and `P.capBits` at `ell + 1`. -/
@[expose] def LevelTabsRep (ltp : LevelTabsParams) (k : ℕ) (mem : ℕ → ℕ) : Prop :=
  let P := BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)
  (∀ j < ltp.ell,
    readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w mem j =
      Nat.iterLog (j + 1) (2 ^ (6 * ltp.ell))) ∧
  readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w mem ltp.ell = P.depth ∧
  readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w mem (ltp.ell + 1) = P.capBits

private def initLevelTabsStepGenProg : LevelTabsParams × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (ltp, ((j, cur), starPred)) => do
    let frp := ltp.frp
    let _ ← Memory.read frp.base
    let limJ ← pure (ltp.ell - 1)
    if j < limJ then
      if cur < frp.powB then
        let nextStar ← pure (if 1 < cur then if starPred < ltp.ell then starPred + 1 else starPred
          else starPred)
        let nextCur ← log2SmallGenProg (frp, cur)
        if nextCur < frp.powB then
          let idx ← pure (j + 1)
          writePackedGenProg ((((frp.base, ltp.offLvl), (ltp.ell, frp.w)), idx), nextCur)
          pure ((idx, nextCur), nextStar)
        else
          pure ((j + 1, cur), starPred)
      else
        pure ((j + 1, cur), starPred)
    else
      pure ((j, cur), starPred)

private theorem one_le_memoryCost_initLevelTabsStep
    (d : LevelTabsParams × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (initLevelTabsStepGenProg d) s := by
  rcases d with ⟨ltp, ⟨⟨j, cur⟩, starPred⟩⟩
  exact one_le_memoryCost_liftBind _ _ s

private theorem realizesBounded_initLevelTabsStepGen :
    RealizesBounded .exact initLevelTabsStepGenProg
      (appendWords levelTabsParamsWords (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w (ltp, _) s => LevelTabsEnv w ltp ∧ ltp.frp.Valid s.frontier) (fun _ _ => 0) := by
  unfold initLevelTabsStepGenProg
  realize [realizesBounded_log2SmallGen, realizesBounded_writePackedGen]
  all_goals (
    rcases d with ⟨ltp, ⟨⟨j, cur⟩, starPred⟩⟩
    dsimp only at *
    obtain ⟨henv, hv⟩ := h
    have hw := henv.w_pos
    have hEq := henv.w_eq
    have hell := henv.ell_ge
    have h8e := henv.eight_ell_lt_b
    have h4b := henv.four_b_lt_w
    have hfitL := henv.fits_lvl
    have hpb_lt_w : ltp.frp.powB < 2 ^ w :=
      hv.powB_eq ▸ hEq ▸ hv.two_pow_b_lt_two_pow_w
    have hw_pow := @Nat.lt_two_pow_self w
    subst hEq)
  all_goals first
    | exact ⟨ltp.ell + 2, rfl, hw, by omega, by omega, hfitL⟩
    | omega
    | wram_omega

private def initLevelTabsIterGenProg :
    (LevelTabsParams × ((ℕ × ℕ) × ℕ)) × ℕ → Memory.Prog ((ℕ × ℕ) × ℕ)
  | ((ltp, st), fuel) => iterate initLevelTabsStepGenProg ltp fuel st

private theorem realizesBounded_initLevelTabsIterGen :
    RealizesBounded .exact initLevelTabsIterGenProg
      ((((levelTabsParamsWords.prodMap (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))).trans
        (Fin.appendEquiv 10 3).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding).trans
          (Fin.appendEquiv (10 + 3) 1).toEmbedding)
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w d s =>
        let ((ltp, st), fuel) := d
        iterationSafe initLevelTabsStepGenProg
          (fun w' x s' => LevelTabsEnv w' x.1 ∧ x.1.frp.Valid s'.frontier) w ltp fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ levelTabsParamsWords (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
    realizesBounded_initLevelTabsStepGen one_le_memoryCost_initLevelTabsStep

private structure LevelTabsInitInv (ltp : LevelTabsParams) (s₀ : Memory.State)
    (i : ℕ) (st : (ℕ × ℕ) × ℕ) (t : Memory.State) : Prop where
  wf : Memory.WellFormed ltp.frp.w t
  fr : t.frontier = s₀.frontier
  j_eq : st.1.1 = i
  cur_eq : st.1.2 = Nat.iterLog (i + 1) (2 ^ (6 * ltp.ell))
  star_eq : st.2 + Nat.floorLogStar st.1.2 = Nat.floorLogStar (2 ^ (6 * ltp.ell)) - 1
  tab_eq : ∀ r < i + 1,
    readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w t.mem r =
      Nat.iterLog (r + 1) (2 ^ (6 * ltp.ell))

private theorem frTablesRep_of_modifies_region {ltp : LevelTabsParams} {s₀ t : Memory.State}
    (hw : 0 < ltp.frp.w) (hv₀ : ltp.frp.Valid s₀.frontier) (hrep₀ : FRTablesRep ltp.frp s₀.mem)
    (hdisj : Disjoint ltp.region ltp.frp.allRegion) (hmod : Memory.Modifies ltp.region s₀ t) :
    FRTablesRep ltp.frp t.mem :=
  FRTablesRep.congr hw hrep₀ fun a ha =>
    (hmod.mem_eq_of_not_mem (by
      rcases ha with (haP | haS) | haK
      · exact (Set.mem_Ico.mp haP).2.trans_le hv₀.pop_in_bounds
      · exact (Set.mem_Ico.mp haS).2.trans_le hv₀.sel_in_bounds
      · exact (Set.mem_Ico.mp haK).2.trans_le hv₀.kick_in_bounds)
      fun hreg => Set.disjoint_left.mp hdisj hreg ha).symm

private theorem starPred_step_eq {ell cur starPred total : ℕ}
    (hstar : starPred + Nat.floorLogStar cur = total) (hlt : total < ell) :
    (if 1 < cur then if starPred < ell then starPred + 1 else starPred else starPred) +
      Nat.floorLogStar (Nat.log 2 cur) = total := by
  by_cases hc1 : 1 < cur
  · simp only [hc1, show starPred < ell by omega, ↓reduceIte]
    have hstep := Nat.floorLogStar_of_gt_one hc1
    omega
  · simp only [hc1, ↓reduceIte]
    have h0a : Nat.floorLogStar cur = 0 := Nat.floorLogStar_of_le_one (by omega)
    have h0b : Nat.floorLogStar (Nat.log 2 cur) = 0 :=
      Nat.floorLogStar_of_le_one (by
        have := Nat.log_le_self 2 cur
        omega)
    omega

private theorem initLevelTabsStep_framedTriple {w : ℕ} {ltp : LevelTabsParams} {s₀ t : Memory.State}
    (hpre : LevelTabsPre w ltp s₀) (hrep₀ : FRTablesRep ltp.frp s₀.mem)
    (hdisj : Disjoint ltp.region ltp.frp.allRegion) {i : ℕ} (hi : i < ltp.ell - 1)
    {st : (ℕ × ℕ) × ℕ} (hinv : LevelTabsInitInv ltp s₀ i st t)
    (hmod : Memory.Modifies ltp.region s₀ t) :
    Memory.FramedTriple w t (initLevelTabsStepGenProg (ltp, st)) 9 ltp.region
      (LevelTabsInitInv ltp s₀ (i + 1)) := by
  obtain ⟨henv, hv₀, haL₀⟩ := hpre
  have hw := henv.w_pos
  have hEq := henv.w_eq
  have hell := henv.ell_ge
  have h8e := henv.eight_ell_lt_b
  have h4b := henv.four_b_lt_w
  subst hEq
  rcases st with ⟨⟨jSt, cur⟩, starPred⟩
  obtain ⟨hwf_t, hfr_t, hj_eq, hcur_eq, hstar_s, htab_t⟩ := hinv
  dsimp only at hj_eq hcur_eq hstar_s
  subst jSt
  have hrep_t : FRTablesRep ltp.frp t.mem :=
    frTablesRep_of_modifies_region hw hv₀ hrep₀ hdisj hmod
  have hcur_le : cur ≤ 6 * ltp.ell := hcur_eq ▸ (Nat.iterLog_anti_left (j := 1) (k := i + 1)
    (2 ^ (6 * ltp.ell)) (by omega)).trans_eq
    (by rw [Nat.iterLog_succ, Nat.iterLog_zero, Nat.log_pow Nat.one_lt_two])
  have hcur_powB : cur < ltp.frp.powB := hcur_le.trans_lt (hv₀.powB_eq ▸
    ((six_mul_lt_two_pow (by omega)).trans_le (Nat.pow_le_pow_right two_pos (by omega))))
  have hnext_eq : Nat.log 2 cur = Nat.iterLog (i + 2) (2 ^ (6 * ltp.ell)) := by
    rw [show i + 2 = (i + 1) + 1 by omega, Nat.iterLog_succ, hcur_eq]
  have hnext_powB : Nat.log 2 cur < ltp.frp.powB := (Nat.log_le_self 2 cur).trans_lt hcur_powB
  have hnext_powE : Nat.log 2 cur < 2 ^ ltp.ell :=
    ((Nat.log_le_self 2 cur).trans hcur_le).trans_lt (six_mul_lt_two_pow (by omega))
  have hlg := (framedTriple_log2SmallGen (hfr_t ▸ hv₀) hrep_t hcur_powB).mono
    (Q' := fun res s' => res = Nat.log 2 cur ∧ s' = t) le_rfl fun _ _ h => ⟨h.2, h.1⟩
  have hwr := framedTriple_writePackedGen (base := ltp.frp.base) (offset := ltp.offLvl)
    (N := ltp.ell + 2) (k := ltp.ell) (idx := i + 1) (val := Nat.log 2 cur)
    hw (by omega : ltp.ell ≤ ltp.frp.w) (by omega) hwf_t (hfr_t ▸ haL₀) Set.Subset.rfl
  have hbase_t : ltp.frp.base < t.frontier := by
    have h2 : 2 ≤ packedWords (ltp.ell + 2) ltp.ell ltp.frp.w := by
      unfold packedWords
      exact Nat.le_add_left 2 _
    omega
  have hstar_lt := floorLogStar_cubby_lt (by omega : 6 ≤ ltp.ell)
  have htot_lt : Nat.floorLogStar (2 ^ (6 * ltp.ell)) - 1 < ltp.ell := by omega
  have hstar_next := starPred_step_eq hstar_s htot_lt
  unfold initLevelTabsStepGenProg
  simp only [pure_bind, hi, hcur_powB, ↓reduceIte]
  refine Memory.FramedTriple.read_bind hbase_t (c := 8) ?_
  refine Memory.FramedTriple.call_eq hlg (Set.empty_subset _) (c₂ := 4) ?_
  simp only [hnext_powB, ↓reduceIte]
  refine Memory.FramedTriple.bind_same (c₂ := 0) (hwr.mono le_rfl fun _ _ ⟨_, ht'⟩ => ?_)
  rw [ht']
  refine Memory.FramedTriple.pure (c := 0) ?_
  refine ⟨wellFormed_writePacked (by omega) hwf_t, hfr_t, rfl,
    hnext_eq, hstar_next, fun r hr => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr_lt | rfl
  · rw [readPacked_writePacked_of_ne hw _ hr_lt.ne _]
    exact htab_t r hr_lt
  · exact (readPacked_writePacked_self _ _ _ _ _ hnext_powE).trans hnext_eq

private theorem initLevelTabsIter_framedTriple {w : ℕ} {ltp : LevelTabsParams}
    {s₀ s₁ : Memory.State} (hpre : LevelTabsPre w ltp s₀) (hrep₀ : FRTablesRep ltp.frp s₀.mem)
    (hdisj : Disjoint ltp.region ltp.frp.allRegion) (hs₁_mod : Memory.Modifies ltp.region s₀ s₁)
    (hinv₀ : LevelTabsInitInv ltp s₀ 0 ((0, 6 * ltp.ell), 0) s₁) :
    iterationSafe initLevelTabsStepGenProg
        (fun w' x s' => LevelTabsEnv w' x.1 ∧ x.1.frp.Valid s'.frontier) w ltp (ltp.ell - 1)
        ((0, 6 * ltp.ell), 0) s₁ ∧
      Memory.FramedTriple w s₁ (initLevelTabsIterGenProg ((ltp, ((0, 6 * ltp.ell), 0)),
        ltp.ell - 1)) (9 * (ltp.ell - 1)) ltp.region
        (fun st t => LevelTabsInitInv ltp s₀ (ltp.ell - 1) st t) := by
  refine Memory.FramedTriple.iterate (LevelTabsInitInv ltp s₀) hinv₀
    (fun k hk st t hinv hm => ?_) fun _ _ hinv _ => hinv
  exact ⟨⟨hpre.1, hinv.fr ▸ hpre.2.1⟩,
    initLevelTabsStep_framedTriple hpre hrep₀ hdisj hk hinv (hs₁_mod.trans hm)⟩

/-- Width-free Word-RAM initialization of `LevelTabs` (`AuxRegion 1`) for kick-depth parameter
`d.2 = k`: stores `Nat.iterLog (j + 1) (2 ^ (6 * ell))` at `j < ell`, `P.depth` at `ell`, and
`P.capBits` at `ell + 1`. -/
def initLevelTabsGenProg : LevelTabsParams × ℕ → Memory.Prog Unit
  | (ltp, k) => do
    let frp := ltp.frp
    let cur0 ← pure (6 * ltp.ell)
    writePackedGenProg ((((frp.base, ltp.offLvl), (ltp.ell, frp.w)), 0), cur0)
    let lim ← pure (ltp.ell - 1)
    let out ← initLevelTabsIterGenProg ((ltp, ((0, cur0), 0)), lim)
    let depthVal ← pure (if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2)
    writePackedGenProg ((((frp.base, ltp.offLvl), (ltp.ell, frp.w)), ltp.ell), depthVal)
    let lv1 ← readPackedGenProg (((frp.base, ltp.offLvl), (ltp.ell, frp.w)), 1)
    let capVal ← pure (if depthVal = 0 then 0
      else if lv1 < ltp.ell then 2 * lv1 else 0)
    writePackedGenProg ((((frp.base, ltp.offLvl), (ltp.ell, frp.w)), ltp.ell + 1), capVal)

private theorem initLevelTabs_inv0 {w : ℕ} {ltp : LevelTabsParams} {s₀ : Memory.State}
    (henv : LevelTabsEnv w ltp) (hwf : Memory.WellFormed w s₀) :
    LevelTabsInitInv ltp s₀ 0 ((0, 6 * ltp.ell), 0)
      ⟨writePacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w s₀.mem 0 (6 * ltp.ell),
        s₀.frontier⟩ := by
  have hEq := henv.w_eq
  have hell := henv.ell_ge
  have h8e := henv.eight_ell_lt_b
  have h4b := henv.four_b_lt_w
  subst hEq
  have h6e_powE : 6 * ltp.ell < 2 ^ ltp.ell := six_mul_lt_two_pow (by omega)
  refine ⟨wellFormed_writePacked (by omega) hwf, rfl, rfl, ?_, ?_, fun r hr => ?_⟩
  · rw [Nat.iterLog_succ, Nat.iterLog_zero, Nat.log_pow Nat.one_lt_two]
  · dsimp only
    rw [Nat.floorLogStar_of_gt_one (Nat.one_lt_two_pow (by omega)), Nat.log_pow Nat.one_lt_two]
    omega
  · rw [Nat.lt_one_iff.mp hr, readPacked_writePacked_self _ _ _ _ _ h6e_powE,
      Nat.iterLog_succ, Nat.iterLog_zero, Nat.log_pow Nat.one_lt_two]

private theorem levelTabsInitInv_out_eq {ltp : LevelTabsParams} {s₀ t : Memory.State}
    {out : (ℕ × ℕ) × ℕ} (hell : 65 ≤ ltp.ell)
    (hinv : LevelTabsInitInv ltp s₀ (ltp.ell - 1) out t) :
    out.2 = Nat.floorLogStar (2 ^ (6 * ltp.ell)) - 1 := by
  have hstar_lt := floorLogStar_cubby_lt (by omega : 6 ≤ ltp.ell)
  have hfl0 : Nat.floorLogStar out.1.2 = 0 := Nat.floorLogStar_of_le_one (by
    rw [hinv.cur_eq, show ltp.ell - 1 + 1 = ltp.ell by omega]
    exact Nat.floorLogStar_le_iff.mp hstar_lt.le)
  have hsq := hinv.star_eq
  rw [hfl0, Nat.add_zero] at hsq
  exact hsq

private theorem initLevelTabs_post_of_inv {w k : ℕ} {ltp : LevelTabsParams}
    {s₀ t₂ t₃ t₄ : Memory.State} {out : (ℕ × ℕ) × ℕ}
    (henv : LevelTabsEnv w ltp) (hinv : LevelTabsInitInv ltp s₀ (ltp.ell - 1) out t₂)
    (ht₄ : t₄ = ⟨writePacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w t₃.mem (ltp.ell + 1)
      (if (if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2) = 0 then 0
       else if readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w t₃.mem 1 < ltp.ell then
         2 * readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w t₃.mem 1
       else 0), t₃.frontier⟩)
    (ht₃_mem : ∀ j < ltp.ell,
      readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w t₃.mem j =
        Nat.iterLog (j + 1) (2 ^ (6 * ltp.ell)))
    (ht₃_ell : readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w t₃.mem ltp.ell =
      if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2) :
    LevelTabsRep ltp k t₄.mem := by
  have hw := henv.w_pos
  have hEq := henv.w_eq
  have hell := henv.ell_ge
  subst hEq
  have hstar_out := levelTabsInitInv_out_eq hell hinv
  have hk_simp : (if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2) =
      if k - 1 ≤ out.2 then k - 1 else out.2 := by
    rcases k with _ | k' <;> simp only [↓reduceIte, Nat.zero_sub, Nat.zero_le, Nat.succ_ne_zero]
  have hdepth_eq : (if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2) =
      (BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)).depth := by
    rw [hk_simp]
    change _ = BallsToSlots.KickTree.effectiveDepth (6 * ltp.ell) (cubbyKickDepth k)
    unfold BallsToSlots.KickTree.effectiveDepth cubbyKickDepth
    rw [ite_eq_right (by omega : ¬(6 * ltp.ell < 32)), hstar_out]
    rfl
  have hl2_eq : readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w t₃.mem 1 =
      Nat.iterLog 2 (2 ^ (6 * ltp.ell)) := ht₃_mem 1 (by omega)
  have hl2_lt_e := iterLog_cubby_lt (by omega : 6 ≤ ltp.ell) (d := 1) le_rfl
  have hcap_eq : (if (if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2) = 0 then 0
      else if Nat.iterLog 2 (2 ^ (6 * ltp.ell)) < ltp.ell then
        2 * Nat.iterLog 2 (2 ^ (6 * ltp.ell)) else 0) =
      (BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)).capBits := by
    rw [hdepth_eq]
    change _ = if (BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)).depth
      = 0 then 0 else 2 * Nat.iterLog 2 (2 ^ (6 * ltp.ell))
    by_cases h0 :
        (BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)).depth = 0 <;>
      simp only [h0, ↓reduceIte, hl2_lt_e]
  have hcap_powE : (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).capBits < 2 ^ ltp.ell :=
    (cubbyCapBits_lt_two_mul_ell (by omega) k).trans (Nat.two_mul_lt_two_pow (by omega))
  subst ht₄
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · rw [readPacked_writePacked_of_ne hw _ (by omega) _]
    exact ht₃_mem j hj
  · rw [readPacked_writePacked_of_ne hw _ (by omega) _, ht₃_ell, hdepth_eq]
  · rw [hl2_eq, readPacked_writePacked_self _ _ _ _ _ (hcap_eq ▸ hcap_powE), hcap_eq]

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`initLevelTabsGenProg`. -/
theorem realizesBounded_initLevelTabsGen :
    RealizesBounded .exact initLevelTabsGenProg
      (appendWords levelTabsParamsWords wordWords) (WordEncoding.encode (α := Unit))
      (fun w (ltp, _) s =>
        LevelTabsPre w ltp s ∧ FRTablesRep ltp.frp s.mem ∧
          Disjoint ltp.region ltp.frp.allRegion)
      (fun _ _ => 0) := by
  unfold initLevelTabsGenProg
  realize [realizesBounded_writePackedGen, realizesBounded_initLevelTabsIterGen,
    realizesBounded_readPackedGen]
  all_goals (
    rcases d with ⟨ltp, k⟩
    dsimp only at *
    obtain ⟨hpre, hrep, hdisj⟩ := h
    obtain ⟨henv, hv, haL⟩ := hpre
    have hw := henv.w_pos
    have hEq := henv.w_eq
    have hell := henv.ell_ge
    have h8e := henv.eight_ell_lt_b
    have h4b := henv.four_b_lt_w
    have hfitL := henv.fits_lvl
    have hw_pow := @Nat.lt_two_pow_self w
    have hwf0 : Memory.WellFormed ltp.frp.w s := hEq ▸ hmem
    subst hEq
    have hwr0 := framedTriple_writePackedGen (base := ltp.frp.base) (offset := ltp.offLvl)
      (N := ltp.ell + 2) (k := ltp.ell) (idx := 0) (val := 6 * ltp.ell)
      hw (by omega : ltp.ell ≤ ltp.frp.w) (by omega) hwf0 haL Set.Subset.rfl
    obtain ⟨_, s₁, _, _, _, hmod₁, _, hs₁_eq⟩ := hwr0.exists_eq)
  all_goals first
    | exact ⟨ltp.ell + 2, rfl, hw, by omega, by omega, hfitL⟩
    | (try unfold writePackedGenProg
       rw [clientState_writePackedProg]
       exact (initLevelTabsIter_framedTriple ⟨henv, hv, haL⟩ hrep hdisj (hs₁_eq ▸ hmod₁)
         (initLevelTabs_inv0 henv hwf0)).1)
    | (unfold Fits at *
       omega)

/-- Framed specification of `initLevelTabsGenProg`: writes `LevelTabsRep ltp k` inside `ltp.region`
in at most `9 * ltp.ell + 5` memory operations, preserving `s₀.frontier`, `Memory.WellFormed`, and
`FRTablesRep ltp.frp` when `ltp.region` is disjoint from `ltp.frp.allRegion`. -/
theorem framedTriple_initLevelTabsGen {w k : ℕ} {ltp : LevelTabsParams} {s₀ : Memory.State}
    (hpre : LevelTabsPre w ltp s₀) (hrep : FRTablesRep ltp.frp s₀.mem)
    (hwf : Memory.WellFormed w s₀) (hdisj : Disjoint ltp.region ltp.frp.allRegion) :
    Memory.FramedTriple w s₀ (initLevelTabsGenProg (ltp, k)) (9 * ltp.ell + 5) ltp.region
      fun _ t =>
        LevelTabsRep ltp k t.mem ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        FRTablesRep ltp.frp t.mem := by
  obtain ⟨henv, hv₀, haL₀⟩ := hpre
  have hEq := henv.w_eq
  subst hEq
  have ⟨hw, hell, h8e, h4b⟩ : 0 < ltp.frp.w ∧ 65 ≤ ltp.ell ∧ 8 * ltp.ell < ltp.frp.b ∧
      4 * ltp.frp.b < ltp.frp.w :=
    ⟨henv.w_pos, henv.ell_ge, henv.eight_ell_lt_b, henv.four_b_lt_w⟩
  have hwr0 := framedTriple_writePackedGen (base := ltp.frp.base) (offset := ltp.offLvl)
    (N := ltp.ell + 2) (k := ltp.ell) (idx := 0) (val := 6 * ltp.ell)
    hw (by omega : ltp.ell ≤ ltp.frp.w) (by omega) hwf haL₀ Set.Subset.rfl
  obtain ⟨_, s₁, _, _, hwr0_ft, hmod₁, _, hs₁_eq⟩ := hwr0.exists_eq
  have ⟨_, hit_ft⟩ := initLevelTabsIter_framedTriple ⟨henv, hv₀, haL₀⟩ hrep hdisj (hs₁_eq ▸ hmod₁)
    (initLevelTabs_inv0 henv hwf)
  obtain ⟨out, s₂, -, -, hit_step, hmod₂, hinv₂⟩ := (hs₁_eq ▸ hit_ft).exists_eq
  have hdepth_powE : (if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2) <
      2 ^ ltp.ell := by
    have hstar_lt := floorLogStar_cubby_lt (by omega : 6 ≤ ltp.ell)
    rw [levelTabsInitInv_out_eq hell hinv₂]
    have hle : (if k = 0 then 0 else if k - 1 ≤ Nat.floorLogStar (2 ^ (6 * ltp.ell)) - 1
        then k - 1 else Nat.floorLogStar (2 ^ (6 * ltp.ell)) - 1) ≤
        Nat.floorLogStar (2 ^ (6 * ltp.ell)) - 1 := by
      split_ifs <;> omega
    exact (hle.trans_lt (by omega : Nat.floorLogStar (2 ^ (6 * ltp.ell)) - 1 < ltp.ell)).trans
      Nat.lt_two_pow_self
  have hwrE := framedTriple_writePackedGen (base := ltp.frp.base) (offset := ltp.offLvl)
    (N := ltp.ell + 2) (k := ltp.ell) (idx := ltp.ell)
    (val := if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2)
    hw (by omega : ltp.ell ≤ ltp.frp.w) (by omega) hinv₂.wf (hinv₂.fr ▸ haL₀) Set.Subset.rfl
  obtain ⟨_, s₃, _, _, hwrE_ft, hmod₃, _, hs₃_eq⟩ := hwrE.exists_eq
  have hwf₃ : Memory.WellFormed ltp.frp.w s₃ := hs₃_eq ▸ wellFormed_writePacked (by omega) hinv₂.wf
  have hrd1 := framedTriple_readPackedGen (w := ltp.frp.w) (base := ltp.frp.base)
    (offset := ltp.offLvl) (N := ltp.ell + 2) (k := ltp.ell) (idx := 1) (s := s₃)
    hw (by omega) (hs₃_eq ▸ hinv₂.fr ▸ haL₀)
  have hwrC := framedTriple_writePackedGen (base := ltp.frp.base) (offset := ltp.offLvl)
    (N := ltp.ell + 2) (k := ltp.ell) (idx := ltp.ell + 1)
    (val := if (if k = 0 then 0 else if k - 1 ≤ out.2 then k - 1 else out.2) = 0 then 0
      else if readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w s₃.mem 1 < ltp.ell then
        2 * readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w s₃.mem 1
      else 0) hw (by omega : ltp.ell ≤ ltp.frp.w) (by omega) hwf₃
    (hs₃_eq ▸ hinv₂.fr ▸ haL₀) Set.Subset.rfl
  obtain ⟨_, s₄, _, _, hwrC_ft, hmod₄, _, hs₄_eq⟩ := hwrC.exists_eq
  have hfr_rep₄ : FRTablesRep ltp.frp s₄.mem := frTablesRep_of_modifies_region hw hv₀ hrep hdisj
    ((hmod₁.trans hmod₂).trans (hmod₃.trans hmod₄))
  unfold initLevelTabsGenProg
  simp only [pure_bind]
  refine (Memory.FramedTriple.call_eq hwr0_ft Set.Subset.rfl (c₂ := 9 * (ltp.ell - 1) + 10) ?_).mono
    (by omega) fun _ _ h => h
  refine Memory.FramedTriple.call_eq hit_step Set.Subset.rfl (c₂ := 10) ?_
  refine Memory.FramedTriple.call_eq hwrE_ft Set.Subset.rfl (c₂ := 6) ?_
  refine Memory.FramedTriple.call_eq hrd1 (Set.empty_subset _) (c₂ := 4) ?_
  exact hwrC_ft.mono le_rfl fun _ _ ⟨_, ht⟩ => by
    rw [ht]
    exact ⟨initLevelTabs_post_of_inv henv hinv₂ hs₄_eq
      (fun j hj => by
        rw [hs₃_eq, readPacked_writePacked_of_ne hw _ (by omega) _]
        exact hinv₂.tab_eq j (by omega))
      (by rw [hs₃_eq, readPacked_writePacked_self _ _ _ _ _ hdepth_powE]),
      by rw [hs₄_eq, hs₃_eq, hinv₂.fr],
      hs₄_eq ▸ wellFormed_writePacked (by omega) hwf₃, hfr_rep₄⟩

/-- Specification corollary of `framedTriple_initLevelTabsGen`. -/
theorem initLevelTabsGenProg_spec {w k : ℕ} {ltp : LevelTabsParams} {s₀ : Memory.State}
    (hpre : LevelTabsPre w ltp s₀) (hrep : FRTablesRep ltp.frp s₀.mem)
    (hwf : Memory.WellFormed w s₀) (hdisj : Disjoint ltp.region ltp.frp.allRegion) :
    let prog := initLevelTabsGenProg (ltp, k)
    let s₁ := (Memory.spec 0).clientState s₀ prog
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
      memoryCost prog s₀ ≤ 9 * ltp.ell + 5 ∧
      Memory.WellFormed w s₁ ∧ s₁.frontier = s₀.frontier ∧
      (∀ a, a ∉ ltp.region → s₁.mem a = s₀.mem a) ∧
      LevelTabsRep ltp k s₁.mem := by
  have hft := framedTriple_initLevelTabsGen (k := k) hpre hrep hwf hdisj
  have ⟨hlvl, hfr, hwf₁, _⟩ := hft.post
  have hfr_w : ((Memory.spec w).clientState s₀ (initLevelTabsGenProg (ltp, k))).frontier =
      s₀.frontier := hfr
  refine ⟨hft.validHistory, ?_, ?_, ?_, fun a ha => ?_, ?_⟩
  · rw [memoryCost_eq_totalCost w]
    exact hft.cost_le
  · rwa [← clientState_width w]
  · rwa [← clientState_width w]
  · rw [← clientState_width w]
    exact hft.mem_eq_of_frontier_eq hfr_w a ha
  · rwa [← clientState_width w]

/-! ### 3. `LevelTabs` readers and `cubbyDepthCapGenProg` -/

/-- `O(1)` Word-RAM reader of `P.depth` (`LevelTabs[ell]`). -/
def readCubbyDepthGenProg (ltp : LevelTabsParams) : Memory.Prog ℕ :=
  readPackedGenProg (((ltp.frp.base, ltp.offLvl), (ltp.ell, ltp.frp.w)), ltp.ell)

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`readCubbyDepthGenProg`. -/
theorem realizesBounded_readCubbyDepthGen :
    RealizesBounded .exact readCubbyDepthGenProg levelTabsParamsWords
      (WordEncoding.encode (α := ℕ))
      (fun w ltp _ => LevelTabsEnv w ltp) (fun _ _ => 0) := by
  unfold readCubbyDepthGenProg
  realize [realizesBounded_readPackedGen]
  have hw := h.w_pos
  have h8e := h.eight_ell_lt_b
  have h4b := h.four_b_lt_w
  exact ⟨d.ell + 2, h.w_eq.symm, hw, by omega, by omega, h.w_eq ▸ h.fits_lvl⟩

/-- Framed specification of `readCubbyDepthGenProg`: reads `P.depth` with memory cost
(`Memory.charge`) at most `2` and empty frame `∅`. -/
theorem framedTriple_readCubbyDepthGen {w k : ℕ} {ltp : LevelTabsParams} {s : Memory.State}
    (henv : LevelTabsEnv w ltp) (hlvl_rep : LevelTabsRep ltp k s.mem)
    (haL : ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w ≤ s.frontier) :
    Memory.FramedTriple w s (readCubbyDepthGenProg ltp) 2 ∅ fun res t =>
      t = s ∧ res =
        (BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)).depth := by
  have hw := henv.w_pos
  have hEq := henv.w_eq
  subst hEq
  have hrd := framedTriple_readPackedGen (w := ltp.frp.w) (base := ltp.frp.base)
    (offset := ltp.offLvl) (N := ltp.ell + 2) (k := ltp.ell) (idx := ltp.ell) (s := s)
    hw (by omega) haL
  exact hrd.mono le_rfl fun _ _ ⟨hr, ht⟩ => ⟨ht, hr.trans hlvl_rep.2.1⟩

/-- `O(1)` Word-RAM reader returning `0` when `d.2 = 0` and `P.binSize d`
(`= 2 ^ (6 * LevelTabs[d.2])`) when `1 ≤ d.2 ≤ P.depth < ltp.ell`. -/
def readCubbyOptBinSizeGenProg (d : LevelTabsParams × ℕ) : Memory.Prog ℕ := do
  let ltp := d.1
  let dVal := d.2
  if dVal = 0 then
    pure 0
  else if dVal < ltp.ell then
    let lv ← readPackedGenProg (((ltp.frp.base, ltp.offLvl), (ltp.ell, ltp.frp.w)), dVal)
    if lv < ltp.ell then
      let sh ← pure (6 * lv)
      pure (1 <<< sh)
    else
      pure 0
  else
    pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`readCubbyOptBinSizeGenProg`. -/
theorem realizesBounded_readCubbyOptBinSizeGen :
    RealizesBounded .exact readCubbyOptBinSizeGenProg
      (appendWords levelTabsParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w d _ => LevelTabsEnv w d.1) (fun _ _ => 0) := by
  unfold readCubbyOptBinSizeGenProg
  realize [realizesBounded_readPackedGen]
  all_goals (
    have hw := h.w_pos
    have hEq := h.w_eq
    have hell := h.ell_ge
    have h8e := h.eight_ell_lt_b
    have h4b := h.four_b_lt_w
    have hfitL := h.fits_lvl
    subst hEq
    have hw_pow := @Nat.lt_two_pow_self d.1.frp.w)
  all_goals first
    | exact ⟨d.1.ell + 2, rfl, hw, by omega, by omega, hfitL⟩
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | wram_omega

/-- Framed specification of `readCubbyOptBinSizeGenProg`: returns `if d_lvl.val = 0 then 0 else
P.binSize d_lvl` with memory cost (`Memory.charge`) at most `2` and empty frame `∅`. -/
theorem framedTriple_readCubbyOptBinSizeGen {w k : ℕ} {ltp : LevelTabsParams} {s : Memory.State}
    (henv : LevelTabsEnv w ltp) (hlvl_rep : LevelTabsRep ltp k s.mem)
    (haL : ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w ≤ s.frontier)
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)
    Memory.FramedTriple w s (readCubbyOptBinSizeGenProg (ltp, d_lvl.val)) 2 ∅ fun res t =>
      t = s ∧ res = if d_lvl.val = 0 then 0 else P.binSize d_lvl := by
  have hw := henv.w_pos
  have hEq := henv.w_eq
  have := henv.ell_ge
  subst hEq
  by_cases hd0 : d_lvl.val = 0
  · unfold readCubbyOptBinSizeGenProg
    simp only [hd0, ↓reduceIte]
    framed_triple
  · have hd_lt_e : d_lvl.val < ltp.ell :=
      (Nat.le_of_lt_succ d_lvl.isLt).trans_lt (cubbyDepth_lt_ell (by omega) k)
    have hlv_eq : readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w s.mem d_lvl.val =
        Nat.iterLog (d_lvl.val + 1) (2 ^ (6 * ltp.ell)) := hlvl_rep.1 d_lvl.val hd_lt_e
    have hlv_lt_e := iterLog_cubby_lt (ell := ltp.ell) (by omega) (by omega : 1 ≤ d_lvl.val)
    have h1_eq : (1 <<< (6 * Nat.iterLog (d_lvl.val + 1) (2 ^ (6 * ltp.ell)))) =
        (BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)).binSize d_lvl := by
      rcases d_lvl with ⟨_ | d', hd'⟩
      · exact absurd rfl hd0
      · rw [Nat.shiftLeft_eq, one_mul]
        rfl
    have hrd := framedTriple_readPackedGen (w := ltp.frp.w) (base := ltp.frp.base)
      (offset := ltp.offLvl) (N := ltp.ell + 2) (k := ltp.ell) (idx := d_lvl.val) (s := s)
      hw (by omega) haL
    unfold readCubbyOptBinSizeGenProg
    dsimp only
    rw [ite_eq_right hd0, ite_eq_left hd_lt_e]
    refine Memory.FramedTriple.call_eq hrd (Set.empty_subset _) (c₂ := 0) ?_
    simp only [hlv_eq, hlv_lt_e, ↓reduceIte, pure_bind, h1_eq, hd0]
    framed_triple

/-- Pure read-only specification corollary of `framedTriple_readCubbyOptBinSizeGen`. -/
theorem readCubbyOptBinSizeGenProg_spec {w k : ℕ} {ltp : LevelTabsParams} {s : Memory.State}
    (henv : LevelTabsEnv w ltp) (hlvl_rep : LevelTabsRep ltp k s.mem)
    (haL : ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w ≤ s.frontier)
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)
    FRQuerySpec w s (readCubbyOptBinSizeGenProg (ltp, d_lvl.val))
      (if d_lvl.val = 0 then 0 else P.binSize d_lvl) :=
  FRQuerySpec.of_framedTriple (framedTriple_readCubbyOptBinSizeGen henv hlvl_rep haL d_lvl)

/-- Eleven-word input record `(ltp, capHash)` for `cubbyDepthCapGenProg`. -/
structure CubbyDepthCapInput where
  /-- `LevelTabs` (`AuxRegion 1`) parameter descriptor. -/
  ltp : LevelTabsParams
  /-- Precomputed depth-cap hash value `(P.capHash hx).val`. -/
  capHash : ℕ
deriving Repr, DecidableEq

/-- Explicit 11-word left-associated encoding of `CubbyDepthCapInput`. -/
word_enc_structure cubbyDepthCapInputWords : CubbyDepthCapInput where
  ltp : levelTabsParamsWords,
  capHash : wordWords

instance : WordEncoding CubbyDepthCapInput := ⟨11, cubbyDepthCapInputWords⟩

private def depthCapStepGenProg : (CubbyDepthCapInput × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((inp, D), (i, best)) => do
    let ltp := inp.ltp
    let _ ← Memory.read ltp.frp.base
    if i < D then
      if i + 1 < ltp.ell then
        let idx ← pure (i + 1)
        let lv ← readPackedGenProg (((ltp.frp.base, ltp.offLvl), (ltp.ell, ltp.frp.w)), idx)
        if lv < ltp.ell then
          let capExp ← pure (2 * lv)
          let mask ← pure ((1 <<< capExp) - 1)
          let rem ← pure (inp.capHash &&& mask)
          let nextBest ← pure (if best = D then if rem = 0 then i else D else best)
          pure (i + 1, nextBest)
        else
          pure (i + 1, best)
      else
        pure (i + 1, best)
    else
      pure (i, best)

private theorem one_le_memoryCost_depthCapStep
    (d : (CubbyDepthCapInput × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (depthCapStepGenProg d) s := by
  rcases d with ⟨⟨inp, D⟩, ⟨i, best⟩⟩
  exact one_le_memoryCost_liftBind _ _ s

private theorem realizesBounded_depthCapStepGen :
    RealizesBounded .exact depthCapStepGenProg
      (appendWords (appendWords cubbyDepthCapInputWords wordWords)
        (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((inp, D), _) _ => LevelTabsEnv w inp.ltp ∧ D < inp.ltp.ell) (fun _ _ => 0) := by
  unfold depthCapStepGenProg
  realize [realizesBounded_readPackedGen]
  all_goals (
    rcases d with ⟨⟨inp, D⟩, ⟨i, best⟩⟩
    dsimp only at *
    obtain ⟨henv, hD⟩ := h
    have hw := henv.w_pos
    have hEq := henv.w_eq
    have hell := henv.ell_ge
    have h8e := henv.eight_ell_lt_b
    have h4b := henv.four_b_lt_w
    have hfitL := henv.fits_lvl
    subst hEq
    have hw_pow := @Nat.lt_two_pow_self inp.ltp.frp.w)
  all_goals first
    | exact ⟨inp.ltp.ell + 2, rfl, hw, by omega, by omega, hfitL⟩
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.one_le_two_pow)
    | (rw [Nat.shiftLeft_eq, one_mul]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | wram_omega

private def depthCapIterGenProg :
    ((CubbyDepthCapInput × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((env, st), fuel) => iterate depthCapStepGenProg env fuel st

private theorem realizesBounded_depthCapIterGen :
    RealizesBounded .exact depthCapIterGenProg
      ((((appendWords cubbyDepthCapInputWords wordWords).prodMap
        (WordEncoding.encode (α := ℕ × ℕ))).trans
          (Fin.appendEquiv 12 2).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding |>.trans
          (Fin.appendEquiv (12 + 2) 1).toEmbedding)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((env, st), fuel) s =>
        iterationSafe depthCapStepGenProg
          (fun w' x _ => LevelTabsEnv w' x.1.1.ltp ∧ x.1.2 < x.1.1.ltp.ell) w env fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (appendWords cubbyDepthCapInputWords wordWords)
    (WordEncoding.encode (α := ℕ × ℕ)) realizesBounded_depthCapStepGen
    one_le_memoryCost_depthCapStep

private theorem depthCapStep_framedTriple {w k : ℕ} {ltp : LevelTabsParams} {s : Memory.State}
    (henv : LevelTabsEnv w ltp) (hlvl_rep : LevelTabsRep ltp k s.mem)
    (haL : ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w ≤ s.frontier)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).hashBits))
    {i : ℕ} (hi : i < (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).depth)
    {best : ℕ} :
    let P := BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)
    let pred : Fin P.depth → Bool := fun d_fin =>
      decide ((P.capHash hx).val % 2 ^ P.capExp d_fin = 0)
    Memory.FramedTriple w s (depthCapStepGenProg ((⟨ltp, (P.capHash hx).val⟩, P.depth), (i, best)))
      3 ∅ fun st t => t = s ∧ st.1 = i + 1 ∧
        st.2 = if best = P.depth then (if pred ⟨i, hi⟩ then i else P.depth) else best := by
  have hw := henv.w_pos
  have hEq := henv.w_eq
  have := henv.ell_ge
  subst hEq
  have hi1_e : i + 1 < ltp.ell := Nat.lt_of_le_of_lt hi (cubbyDepth_lt_ell (by omega) k)
  have hlv_eq : readPacked (ltp.frp.base + ltp.offLvl) ltp.ell ltp.frp.w s.mem (i + 1) =
      Nat.iterLog (i + 2) (2 ^ (6 * ltp.ell)) := hlvl_rep.1 (i + 1) hi1_e
  have hlv_lt_e : Nat.iterLog (i + 2) (2 ^ (6 * ltp.ell)) < ltp.ell :=
    iterLog_cubby_lt (by omega) (d := i + 1) (by omega)
  have hrem_iff : ((BallsToSlots.KickTree.standardParams (6 * ltp.ell)
        (cubbyKickDepth k)).capHash hx).val &&&
      ((1 <<< (2 * Nat.iterLog (i + 2) (2 ^ (6 * ltp.ell)))) - 1) = 0 ↔
      decide (((BallsToSlots.KickTree.standardParams (6 * ltp.ell)
        (cubbyKickDepth k)).capHash hx).val % 2 ^ (BallsToSlots.KickTree.standardParams
        (6 * ltp.ell) (cubbyKickDepth k)).capExp ⟨i, hi⟩ = 0) = true := by
    rw [decide_eq_true_eq, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  have hbase_s : ltp.frp.base < s.frontier := by
    have h2 : 2 ≤ packedWords (ltp.ell + 2) ltp.ell ltp.frp.w := by
      unfold packedWords
      exact Nat.le_add_left 2 _
    omega
  have hrd := framedTriple_readPackedGen (w := ltp.frp.w) (base := ltp.frp.base)
    (offset := ltp.offLvl) (N := ltp.ell + 2) (k := ltp.ell) (idx := i + 1) (s := s)
    hw (by omega) haL
  unfold depthCapStepGenProg
  simp only [pure_bind, hi, hi1_e, ↓reduceIte]
  refine Memory.FramedTriple.read_bind hbase_s (c := 2) ?_
  refine Memory.FramedTriple.call_eq hrd (Set.empty_subset _) (c₂ := 0) ?_
  simp only [hlv_eq, hlv_lt_e, ↓reduceIte]
  by_cases hrem : ((BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).capHash hx).val &&&
      ((1 <<< (2 * Nat.iterLog (i + 2) (2 ^ (6 * ltp.ell)))) - 1) = 0
  · simp only [hrem, hrem_iff.mp hrem, ↓reduceIte]
    framed_triple
  · simp only [hrem, Bool.eq_false_iff.mpr (mt hrem_iff.mpr hrem), ↓reduceIte]
    framed_triple

private theorem depthCapIter_framedTriple {w k : ℕ} {ltp : LevelTabsParams} {s : Memory.State}
    (henv : LevelTabsEnv w ltp) (hlvl_rep : LevelTabsRep ltp k s.mem)
    (haL : ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w ≤ s.frontier)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).hashBits)) :
    let P := BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)
    let env : CubbyDepthCapInput × ℕ := (⟨ltp, (P.capHash hx).val⟩, P.depth)
    iterationSafe depthCapStepGenProg
        (fun w' x _ => LevelTabsEnv w' x.1.1.ltp ∧ x.1.2 < x.1.1.ltp.ell)
        w env P.depth (0, P.depth) s ∧
      Memory.FramedTriple w s (depthCapIterGenProg ((env, (0, P.depth)), P.depth))
        (3 * P.depth) ∅ fun out t => t = s ∧ out.2 = (P.depthCap hx).val := by
  intro P env
  dsimp only [P] at *
  have := henv.ell_ge
  let cap := ((BallsToSlots.KickTree.standardParams (6 * ltp.ell)
    (cubbyKickDepth k)).depthCap hx).val
  let inv (i : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
    t = s ∧ st.1 = i ∧ st.2 = if cap < i then cap else
      (BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)).depth
  refine Memory.FramedTriple.iterate inv ⟨rfl, rfl, rfl⟩
    (fun i hi st t ⟨ht_s, hst1, hst2⟩ _ => ?_) fun out t ⟨ht_s, _, hst2⟩ _ => ?_
  · rcases st with ⟨iSt, best⟩
    dsimp only at hst1 hst2
    subst t
    subst iSt
    refine ⟨⟨henv, cubbyDepth_lt_ell (by omega : 0 < ltp.ell) k⟩, ?_⟩
    refine (depthCapStep_framedTriple henv hlvl_rep haL hx hi).mono le_rfl
      fun st' t' ⟨ht', h1, h2⟩ => ⟨ht', h1, ?_⟩
    dsimp only at h2
    rw [h2, hst2]
    have hiff := (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).depthCap_lt_succ_iff hx ⟨i, hi⟩
    by_cases hlt : cap < i
    · have hne : cap ≠ (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
          (cubbyKickDepth k)).depth := by omega
      have hlt1 : cap < i + 1 := by omega
      simp only [hlt, hlt1, ↓reduceIte, hne]
    · simp only [hlt, ↓reduceIte]
      by_cases hmod :
          ((BallsToSlots.KickTree.standardParams (6 * ltp.ell)
              (cubbyKickDepth k)).capHash hx).val %
            2 ^ (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
              (cubbyKickDepth k)).capExp ⟨i, hi⟩ = 0
      · have hlt1 : cap < i + 1 := hiff.mpr hmod
        have hcap_eq : cap = i := by omega
        simp only [hmod, decide_true, ↓reduceIte, hcap_eq, Nat.lt_succ_self]
      · have hnlt1 : ¬(cap < i + 1) := mt hiff.mp hmod
        simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte, hnlt1]
  · refine ⟨ht_s, hst2.trans ?_⟩
    have hle : cap ≤ (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
        (cubbyKickDepth k)).depth :=
      Nat.lt_succ_iff.mp ((BallsToSlots.KickTree.standardParams (6 * ltp.ell)
        (cubbyKickDepth k)).depthCap hx).isLt
    split_ifs with hlt
    · rfl
    · exact (le_antisymm hle (Nat.not_lt.mp hlt)).symm

/-- Width-free `O(P.depth + 1)` Word-RAM subroutine computing `(P.depthCap hx).val` from
`LevelTabs` (`AuxRegion 1`) and `(P.capHash hx).val`. -/
def cubbyDepthCapGenProg : CubbyDepthCapInput → Memory.Prog ℕ
  | inp => do
    let D ← readCubbyDepthGenProg inp.ltp
    if D < inp.ltp.ell then
      let c0 ← pure 0
      let out ← depthCapIterGenProg (((inp, D), (c0, D)), D)
      pure out.2
    else
      pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`cubbyDepthCapGenProg`. -/
theorem realizesBounded_cubbyDepthCapGen :
    RealizesBounded .exact cubbyDepthCapGenProg cubbyDepthCapInputWords
      (WordEncoding.encode (α := ℕ))
      (fun w inp _ => LevelTabsEnv w inp.ltp) (fun _ _ => 0) := by
  unfold cubbyDepthCapGenProg
  realize [realizesBounded_readCubbyDepthGen, realizesBounded_depthCapIterGen]
  all_goals first
    | exact h
    | (have hD : (Memory.spec 0).clientResult s (readCubbyDepthGenProg d.ltp) < d.ltp.ell := by
        assumption
       exact iterationSafe_of_invariant (fun _ _ _ => True) trivial
         fun _ _ _ _ _ => ⟨⟨h, hD⟩, trivial⟩)

/-- Framed specification of `cubbyDepthCapGenProg`: returns `(P.depthCap hx).val` with memory cost
(`Memory.charge`) at most `3 * P.depth + 2` and empty frame `∅`. -/
theorem framedTriple_cubbyDepthCapGen {w k : ℕ} {ltp : LevelTabsParams} {s : Memory.State}
    (henv : LevelTabsEnv w ltp) (hlvl_rep : LevelTabsRep ltp k s.mem)
    (haL : ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w ≤ s.frontier)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).hashBits)) :
    let P := BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)
    Memory.FramedTriple w s (cubbyDepthCapGenProg ⟨ltp, (P.capHash hx).val⟩)
      (3 * P.depth + 2) ∅ fun res t => t = s ∧ res = (P.depthCap hx).val := by
  have hell := henv.ell_ge
  have hD_lt_e :
      (BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)).depth < ltp.ell :=
    cubbyDepth_lt_ell (by omega) k
  have hD := framedTriple_readCubbyDepthGen henv hlvl_rep haL
  have ⟨_, hit⟩ := depthCapIter_framedTriple henv hlvl_rep haL hx
  unfold cubbyDepthCapGenProg
  refine (Memory.FramedTriple.call_eq (hD.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) (c₂ := 3 * (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).depth) ?_).mono (Nat.add_comm 2 _).le fun _ _ h => h
  simp only [hD_lt_e, ↓reduceIte, pure_bind]
  refine Memory.FramedTriple.bind_same (c₂ := 0) (hit.mono le_rfl fun out t ⟨ht, hout⟩ => ?_)
  rw [ht]
  exact Memory.FramedTriple.pure (c := 0) ⟨rfl, hout⟩

/-- Pure read-only specification corollary of `framedTriple_cubbyDepthCapGen`. -/
theorem cubbyDepthCapGenProg_spec {w k : ℕ} {ltp : LevelTabsParams} {s : Memory.State}
    (henv : LevelTabsEnv w ltp) (hlvl_rep : LevelTabsRep ltp k s.mem)
    (haL : ltp.frp.base + ltp.offLvl + packedWords (ltp.ell + 2) ltp.ell w ≤ s.frontier)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * ltp.ell)
      (cubbyKickDepth k)).hashBits)) :
    let P := BallsToSlots.KickTree.standardParams (6 * ltp.ell) (cubbyKickDepth k)
    FRQuerySpec w s (cubbyDepthCapGenProg ⟨ltp, (P.capHash hx).val⟩) (P.depthCap hx).val :=
  FRQuerySpec.of_framedTriple (framedTriple_cubbyDepthCapGen henv hlvl_rep haL hx)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
