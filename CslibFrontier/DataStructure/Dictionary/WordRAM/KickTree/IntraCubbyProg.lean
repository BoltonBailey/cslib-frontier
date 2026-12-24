/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.LevelTabsProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRead
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Find
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ExtractSubArrayProg
import CslibFrontier.Tactic.Realize

/-!
# Intra-Cubby Priority-Kick Word-RAM Subroutines (`IntraCubbyProg`)

This module compiles the intra-cubby `BallsToSlots.KickTree` priority-kick subroutines for the
large-capacity quotiented `k`-kick tree (`kickThreshold c ≤ n_max`) onto the Word RAM over
`LevelTabsProg` (`AuxRegion 1`), `RadixFreeTree.Find` (`AuxRegions 8..13`), `VarBitArrayRead`
(`AuxRegions 14..16`, `instIdx = 0`), and `ExtractSubArrayProg` (`FourRussiansProg` `select1` +
`findKick`):

1. **Co-Depth Sub-Chunk Fit & Invariant (`coDepthOf`, `FreeDepthZero`)**:
   stores per-slot co-depths `coDepthOf st r` (`0` if free or at bottom depth, `P.depth - slotDepth`
   otherwise) in sub-chunks of size `cubbyCoDepthG ell`, proving `G + 5 * nibblePref A G ≤ b / 2`
   deterministically under `IntraCubbyEnv`.
2. **Unified Runtime Context (`IntraCubbyCtx`, `IntraCubbyEnv`, `IntraCubbyPre`)**: bundles
   `FRTablesParams`, auxiliary stride, `SlotMeta` offset, `ell`, `coDepthG`, `nodeChunks`,
   `numCubbies`, `maxNodeIdx`, and `maxPages`, projecting cleanly to `ltp`, `ftp`, and `coVBA`.
3. **Width-Free Intra-Cubby Subroutines**:
   - `cubbyFindKickGenProg`: refines `(P.findKick st hx d_lvl).map Fin.val` in
     `≤ 42 * icx.nodeChunks + 16` (`O(nodeChunks)`) memory charges by combining
     `freeTreeFindInRangeGenProg` with `cubbyFindCoDepthGenProg` (`vbaReadSubChunkWordsGenProg` +
     `extractSubArrayPackedGenProg` + `lookupFindKickProg`).
   - `cubbyBinSatGenProg`: refines `if P.binSaturated st hx d_lvl then 1 else 0` in
     `≤ 42 * icx.nodeChunks + 16` (`O(nodeChunks)`) memory charges, scanning the free-slot tree
     once and querying the co-depth sub-chunk only when no free slot exists at `d_lvl ≠ 0`.
   - `cubbyGreedyDepthGenProg`: refines `(P.greedyUnsatDepth st hx).val` in
     `≤ (42 * icx.nodeChunks + 17) * P.depth + 2` (`O(1 + nodeChunks * P.depth)`) memory charges
     (`k = 1` admits `P.depth = 0`, where `readCubbyDepthGenProg` still incurs `2` memory charges).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.coDepthOf`, `FreeDepthZero`: per-slot co-depth
  encoding and free-slot zero-depth invariant.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.IntraCubbyCtx`, `intraCubbyCtxWords`,
  `IntraCubbyEnv`, `IntraCubbyPre`, `CubbyQueryInput`, `cubbyQueryInputWords`, `CubbyLevelInput`,
  `cubbyLevelInputWords`: runtime context, safety envelope/precondition, and input records.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.cubbyFindKickGenProg`, `cubbyBinSatGenProg`,
  `cubbyGreedyDepthGenProg`: width-free Word-RAM intra-cubby priority-kick subroutines.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.coDepthOf_le_depth`,
  `IntraCubbyEnv.ltpEnv`, `IntraCubbyPre.haL`, `IntraCubbyPre.haT`, `IntraCubbyPre.ftp_valid`,
  `IntraCubbyPre.coVBA_pre`: co-depth range bound and derived projection invariants.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizesBounded_cubbyFindKickGen`,
  `realizesBounded_cubbyBinSatGen`, `realizesBounded_cubbyGreedyDepthGen`: frontier-bounded
  `RealizesBounded .exact` (`¬ReadsWidth`, zero auxiliary local work) certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.framedTriple_cubbyFindKickGen`,
  `framedTriple_cubbyBinSatGen`, `framedTriple_cubbyGreedyDepthGen`: read-only (`∅`-frame)
  `Memory.FramedTriple` specifications refining `findKick`, `binSaturated`, and
  `greedyUnsatDepth`.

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
open Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice
open Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree
open Finset

/-! ### 1. Co-depth sub-chunk fit, `coDepthOf`, and `FreeDepthZero` -/

private theorem sixteen_mul_le_two_pow : ∀ x : ℕ, 7 ≤ x → 16 * x ≤ 2 ^ x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [Nat.pow_succ]
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

private theorem nibbleSize_le_div16_of_lt {ell v : ℕ} (hell : 65 ≤ ell) (hv : v < ell) :
    nibbleSize v ≤ ell / 16 := by
  have h4 := four_mul_nibbleSize_le v
  split_ifs at h4 with hv0
  · omega
  · by_contra hgt
    have h64 := (Nat.mul_le_mul_left 16 (by omega : 4 * (ell / 16) ≤ Nat.log 2 v)).trans
      ((sixteen_mul_le_two_pow _ (by omega)).trans (Nat.pow_log_le_self 2 hv0))
    omega

private theorem nibblePref_five_le_half {b ell G : ℕ} (hell : 65 ≤ ell)
    (hpow7_b : 65536 * ell ^ 7 ≤ b) (hG_ub : G ≤ 46656 * ell ^ 6)
    (A : MiniArray ℕ G) (hlt : ∀ j : Fin G, A.read j < ell) :
    G + 5 * nibblePref A G ≤ b / 2 := by
  have hpref : nibblePref A G ≤ G * (ell / 16) := nibblePref_full_eq_sum A ▸
    (Finset.sum_le_sum fun j _ => nibbleSize_le_div16_of_lt hell (hlt j)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul])
  have h5_pref : 16 * (5 * nibblePref A G) ≤ 5 * G * ell :=
    ((Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 5 hpref)).trans_eq (by
      rw [Nat.mul_left_comm 16 5, Nat.mul_left_comm 16 G, ← Nat.mul_assoc 5 G])).trans
      (Nat.mul_le_mul_left _ (Nat.mul_div_le ell 16))
  have h67 : 65 * ell ^ 6 ≤ ell ^ 7 :=
    (Nat.mul_le_mul_right _ hell).trans_eq (by rw [Nat.mul_comm, ← Nat.pow_succ])
  have h5G_7 : 5 * G * ell ≤ 233280 * ell ^ 7 :=
    (Nat.mul_le_mul_right ell (Nat.mul_le_mul_left 5 hG_ub)).trans_eq (by
      rw [← Nat.mul_assoc 5 46656, Nat.mul_assoc 233280, ← Nat.pow_succ])
  exact (by omega : G + 5 * nibblePref A G ≤ 32768 * ell ^ 7).trans
    ((Nat.le_div_iff_mul_le two_pos).mpr (by omega))

/-- Per-slot co-depth stored in the intra-cubby co-depth `VarBitArray`: `0` on free slots and on
bottom-depth (`slotDepth = P.depth`) occupants, and `P.depth - (st.slotDepth r).val` (`≥ 1`) on
shallower occupants. -/
@[expose] def coDepthOf {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) (r : Fin P.slotCount) : ℕ :=
  if (st.assignment.occupant r).isSome then P.depth - (st.slotDepth r).val else 0

/-- Every slot's co-depth is bounded by `P.depth`. -/
theorem coDepthOf_le_depth {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) (r : Fin P.slotCount) :
    coDepthOf st r ≤ P.depth := by
  unfold coDepthOf
  split_ifs <;> omega

/-- Free-slot zero-depth invariant (`(st.assignment.occupant r).isNone → (st.slotDepth r).val = 0`),
maintained across `State.empty`, `State.delete`, and `State.put` of absent balls. -/
@[expose] def FreeDepthZero {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) : Prop :=
  ∀ r : Fin P.slotCount, (st.assignment.occupant r).isNone = true → (st.slotDepth r).val = 0

/-- The empty `BallsToSlots.KickTree.State` satisfies `FreeDepthZero`. -/
theorem FreeDepthZero.empty (P : BallsToSlots.KickTree.Params) (α : Type*) :
    FreeDepthZero (BallsToSlots.KickTree.State.empty P α) :=
  fun _ _ => rfl

/-- Deleting a ball preserves `FreeDepthZero`. -/
theorem FreeDepthZero.delete {P : BallsToSlots.KickTree.Params} {α : Type*} [DecidableEq α]
    {st : BallsToSlots.KickTree.State P α} (h : FreeDepthZero st) (x : α) :
    FreeDepthZero (st.delete x) := by
  intro r hr
  unfold BallsToSlots.KickTree.State.delete BallsToSlots.SlotAssignment.delete at hr ⊢
  dsimp only at hr ⊢
  split_ifs at hr ⊢
  · rfl
  · exact h r hr

/-- Inserting an absent ball `y` at slot `r` preserves `FreeDepthZero`. -/
theorem FreeDepthZero.put {P : BallsToSlots.KickTree.Params} {α : Type*} [DecidableEq α]
    {st : BallsToSlots.KickTree.State P α} (h : FreeDepthZero st)
    {r : Fin P.slotCount} {y : α} (hy : ∀ r', st.assignment.occupant r' ≠ some y)
    (d : Fin (P.depth + 1)) :
    FreeDepthZero (st.put r y d) := by
  intro r' hr'
  unfold BallsToSlots.KickTree.State.put at hr' ⊢
  rw [st.assignment.occupant_put_of_absent r hy] at hr'
  rcases eq_or_ne r' r with rfl | hne
  · rw [Function.update_self] at hr'
    cases hr'
  · rw [Function.update_of_ne hne] at hr'
    dsimp only
    rw [Function.update_of_ne hne]
    exact h r' hr'

private theorem slotDepth_lt_iff_free_or_coDepth {P : BallsToSlots.KickTree.Params} {α : Type*}
    {st : BallsToSlots.KickTree.State P α} (hfree0 : FreeDepthZero st)
    {d : Fin (P.depth + 1)} (hd : d.val ≠ 0) (r : Fin P.slotCount) :
    (st.slotDepth r < d) ↔
      ((st.assignment.occupant r).isNone = true ∨ P.depth + 1 - d.val ≤ coDepthOf st r) := by
  have hd_le : d.val ≤ P.depth := Nat.le_of_lt_succ d.isLt
  have hr_le : (st.slotDepth r).val ≤ P.depth := Nat.le_of_lt_succ (st.slotDepth r).isLt
  rw [Fin.lt_def]
  cases hocc : st.assignment.occupant r with
  | none =>
    have hz : (st.slotDepth r).val = 0 := hfree0 r (by simp only [hocc, Option.isNone_none])
    simp only [Option.isNone_none, true_or, iff_true, hz]
    omega
  | some _ =>
    unfold coDepthOf
    simp only [hocc, Option.isNone_some, Bool.false_eq_true, Option.isSome_some, ↓reduceIte,
      false_or]
    omega

/-! ### 2. `IntraCubbyCtx`, `IntraCubbyEnv`, `IntraCubbyPre`, and Input Records -/

/-- Unified 16-word runtime context for intra-cubby priority-kick subroutines (`AuxRegion 1`
`LevelTabs`, `AuxRegions 8..13` `FreeSlotTree`, and `AuxRegions 14..16` co-depth `VarBitArray` at
`instIdx = 0`). -/
structure IntraCubbyCtx where
  /-- Four-Russians table parameters (`offPop = offAuxRegion c w n_max 0`). -/
  frp : FRTablesParams
  /-- Word stride `auxRegionWords w n_max` per `AuxRegion`. -/
  regWords : ℕ
  /-- Word offset `offMeta` of `SlotMeta` page pool relative to `frp.base`. -/
  offMeta : ℕ
  /-- Scale exponent `Dynamic.logLogFactor n_max`. -/
  ell : ℕ
  /-- Elevated-bin sub-chunk size `cubbyCoDepthG ell`. -/
  coDepthG : ℕ
  /-- Number of `frp.b`-bit chunks covering `2 ^ ell` in `FreeSlotTree`. -/
  nodeChunks : ℕ
  /-- Total Zone-1 cubbies `totalCubbies n_max`. -/
  numCubbies : ℕ
  /-- Maximum level-`0` node index for `FreeSlotTree`. -/
  maxNodeIdx : ℕ
  /-- Maximum pages per `VarBitArray` slice in `SlotMeta`. -/
  maxPages : ℕ
deriving Repr, DecidableEq

/-- Explicit 16-word left-associated register encoding of `IntraCubbyCtx`. -/
word_enc_structure intraCubbyCtxWords : IntraCubbyCtx where
  frp : frTablesParamsWords,
  regWords : wordWords,
  offMeta : wordWords,
  ell : wordWords,
  coDepthG : wordWords,
  nodeChunks : wordWords,
  numCubbies : wordWords,
  maxNodeIdx : wordWords,
  maxPages : wordWords

instance : WordEncoding IntraCubbyCtx := ⟨16, intraCubbyCtxWords⟩

/-- `LevelTabsParams` projection (`AuxRegion 1`) from `IntraCubbyCtx`. -/
abbrev IntraCubbyCtx.ltp (c : IntraCubbyCtx) : LevelTabsParams :=
  ⟨c.frp, c.frp.offPop + c.regWords, c.ell⟩

/-- `FreeTreeParams` projection (`AuxRegions 8..13`) from `IntraCubbyCtx`. -/
abbrev IntraCubbyCtx.ftp (c : IntraCubbyCtx) : FreeTreeParams :=
  ⟨c.frp, 1 <<< c.ell, c.nodeChunks, c.frp.offPop + 8 * c.regWords, c.regWords, c.maxNodeIdx⟩

/-- Co-depth `VBAParams` projection (`AuxRegions 14..16`, `instIdx = 0`) from `IntraCubbyCtx`. -/
abbrev IntraCubbyCtx.coVBA (c : IntraCubbyCtx) : VBAParams :=
  ⟨c.frp, c.coDepthG, c.ell, c.numCubbies, c.frp.offPop + 14 * c.regWords, c.regWords,
    c.offMeta, 0, c.maxPages⟩

/-- State-independent Word-RAM safety envelope for `IntraCubbyCtx`. -/
structure IntraCubbyEnv (w : ℕ) (icx : IntraCubbyCtx) : Prop where
  /-- Embedded co-depth `VarBitArray` (`AuxRegions 14..16`, `instIdx = 0`) envelope. -/
  coEnv : VBAEnv w icx.coVBA
  /-- Elevated-bin sub-chunk size matches `cubbyCoDepthG icx.ell`. -/
  coDepthG_eq : icx.coDepthG = cubbyCoDepthG icx.ell
  /-- Four-Russians block width dominates `65536 * icx.ell ^ 7`. -/
  pow7_le_b : 65536 * icx.ell ^ 7 ≤ icx.frp.b
  /-- Free-tree branching factor `1 <<< icx.ell` fits inside `icx.nodeChunks` chunks. -/
  B_le_chunks : (1 <<< icx.ell) ≤ icx.nodeChunks * icx.frp.b
  /-- Free-tree chunk scan bit offset fits in a `w`-bit word. -/
  chunks_fit : icx.nodeChunks * icx.frp.b < 2 ^ w
  /-- Level stride covers `(icx.maxNodeIdx + 1) * (1 <<< icx.ell)` bits with 2-word padding. -/
  regWords_ge : ((icx.maxNodeIdx + 1) * (1 <<< icx.ell)) / w + 2 ≤ icx.regWords
  /-- All `icx.numCubbies` cubbies fit inside the `maxNodeIdx` leaf span. -/
  cubbies_le_tree : icx.numCubbies * (1 <<< icx.ell) ^ 6 ≤ (icx.maxNodeIdx + 1) * (1 <<< icx.ell)
  /-- Total leaf index range `(icx.maxNodeIdx + 1) * (1 <<< icx.ell)` fits in a `w`-bit word. -/
  maxNode_fit : (icx.maxNodeIdx + 1) * (1 <<< icx.ell) < 2 ^ w
  /-- Tree regions (`AuxRegions 8..13`) are disjoint from `icx.frp.allRegion`. -/
  disj_tree_fr : Disjoint icx.ftp.treeRegion icx.frp.allRegion

private theorem lvl_end_le_coAux_end {w : ℕ} {icx : IntraCubbyCtx} (henv : IntraCubbyEnv w icx) :
    icx.frp.base + icx.ltp.offLvl + packedWords (icx.ell + 2) icx.ell w ≤
      icx.frp.base + icx.coVBA.offAux + 3 * icx.regWords := by
  have hell : 65 ≤ icx.ell := henv.coEnv.ell_ge
  have h64b : 64 * icx.frp.b < w := henv.coEnv.ptrBits_lt_w
  have hpow7 : 65536 * icx.ell ^ 7 ≤ icx.frp.b := henv.pow7_le_b
  have h27 : icx.ell ^ 2 ≤ icx.ell ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmul : (icx.ell + 2) * icx.ell ≤ 2 * icx.ell ^ 2 := by
    rw [sq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right icx.ell (by omega)
  have hdiv : ((icx.ell + 2) * icx.ell + w - 1) / w < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hreg : 2 ≤ icx.regWords := le_trans (Nat.le_add_left 2 _) henv.regWords_ge
  dsimp only [IntraCubbyCtx.ltp, IntraCubbyCtx.coVBA]
  unfold packedWords
  omega

/-- Derived `LevelTabsEnv` (`AuxRegion 1`) safety envelope from `IntraCubbyEnv`. -/
theorem IntraCubbyEnv.ltpEnv {w : ℕ} {icx : IntraCubbyCtx} (henv : IntraCubbyEnv w icx) :
    LevelTabsEnv w icx.ltp :=
  have h64e : 64 * icx.ell < icx.frp.b := henv.coEnv.ell_mul_lt_b
  have h64b : 64 * icx.frp.b < w := henv.coEnv.ptrBits_lt_w
  ⟨henv.coEnv.w_eq, henv.coEnv.ell_ge, show 8 * icx.ell < icx.frp.b by omega,
    show 4 * icx.frp.b < w by omega, (lvl_end_le_coAux_end henv).trans_lt henv.coEnv.fits_aux⟩

/-- Positivity `0 < icx.coDepthG` recovered from `IntraCubbyEnv`. -/
theorem IntraCubbyEnv.coDepthG_pos {w : ℕ} {icx : IntraCubbyCtx} (henv : IntraCubbyEnv w icx) :
    0 < icx.coDepthG :=
  lt_of_lt_of_le (by decide) henv.coEnv.G_ge

/-- Frontier-bounded safety precondition for intra-cubby Word-RAM subroutines. -/
structure IntraCubbyPre (w : ℕ) (icx : IntraCubbyCtx) (s : Memory.State) : Prop where
  /-- State-independent word-size safety envelope. -/
  env : IntraCubbyEnv w icx
  /-- Four-Russians tables are valid against `s.frontier`. -/
  frpValid : icx.frp.Valid s.frontier
  /-- Co-depth `VarBitArray` auxiliary regions (`AuxRegions 14..16`) lie below `s.frontier`. -/
  haCoA : icx.frp.base + icx.coVBA.offAux + 3 * icx.regWords ≤ s.frontier
  /-- Co-depth `VarBitArray` slice of `SlotMeta` lies below `s.frontier`. -/
  haM : icx.frp.base + icx.offMeta +
    (icx.maxPages * vbaPageBits icx.ell) / w + 2 ≤ s.frontier

/-- `IntraCubbyPre` is preserved by any state transition that does not shrink `frontier`. -/
theorem IntraCubbyPre.of_frontier_le {w : ℕ} {icx : IntraCubbyCtx} {s t : Memory.State}
    (hpre : IntraCubbyPre w icx s) (hle : s.frontier ≤ t.frontier) :
    IntraCubbyPre w icx t :=
  ⟨hpre.env, hpre.frpValid.mono hle, hpre.haCoA.trans hle, hpre.haM.trans hle⟩

/-- Derived frontier bound for the six `FreeSlotTree` regions (`AuxRegions 8..13`). -/
theorem IntraCubbyPre.haT {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) :
    icx.frp.base + icx.ftp.offTree + 6 * icx.regWords ≤ s.frontier := by
  have h := hpre.haCoA
  dsimp only [IntraCubbyCtx.ftp, IntraCubbyCtx.coVBA] at h ⊢
  omega

/-- Derived frontier bound for `LevelTabs` (`AuxRegion 1`). -/
theorem IntraCubbyPre.haL {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) :
    icx.frp.base + icx.ltp.offLvl + packedWords (icx.ell + 2) icx.ell w ≤ s.frontier :=
  (lvl_end_le_coAux_end hpre.env).trans hpre.haCoA

private theorem ftp_B_pow6_eq {ell : ℕ} : (1 <<< ell) ^ 6 = 2 ^ (6 * ell) := by
  rw [Nat.one_shiftLeft, ← Nat.pow_mul, Nat.mul_comm]

/-- Derived `FreeTreeParams.Valid` for `icx.ftp` from `IntraCubbyPre`. -/
theorem IntraCubbyPre.ftp_valid {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) : icx.ftp.Valid s.frontier := by
  have henv := hpre.env
  have hEq := henv.ltpEnv.w_eq
  have hB_pos : 0 < icx.ftp.B := by
    dsimp only [IntraCubbyCtx.ftp]
    rw [Nat.one_shiftLeft]
    exact Nat.two_pow_pos _
  have hB6_lt : icx.ftp.B ^ 6 < 2 ^ icx.frp.w := by
    change (1 <<< icx.ell) ^ 6 < 2 ^ icx.frp.w
    rw [ftp_B_pow6_eq]
    exact hEq ▸ henv.coEnv.sixEll_lt_two_pow_w
  exact ⟨hpre.frpValid, hB_pos, henv.B_le_chunks, hEq ▸ henv.chunks_fit, hB6_lt,
    hEq ▸ henv.maxNode_fit, hEq ▸ henv.regWords_ge, hpre.haT, henv.disj_tree_fr⟩

/-- Derived `VBAPre` for `icx.coVBA` from `IntraCubbyPre`. -/
theorem IntraCubbyPre.coVBA_pre {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) : VBAPre w icx.coVBA s := by
  refine ⟨hpre.env.coEnv, hpre.frpValid, hpre.haCoA, ?_⟩
  dsimp only [IntraCubbyCtx.coVBA]
  rw [Nat.zero_add, Nat.one_mul]
  exact hpre.haM

private theorem intraCubbyPre_arith_bounds {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) :
    icx.frp.w = w ∧ 0 < icx.frp.w ∧ 65 ≤ icx.ell ∧
      8 * icx.ell < icx.frp.b ∧ 4 * icx.frp.b < icx.frp.w :=
  let h := hpre.env.ltpEnv
  ⟨h.w_eq, h.w_eq.symm ▸ h.w_pos, h.ell_ge, h.eight_ell_lt_b, h.w_eq.symm ▸ h.four_b_lt_w⟩

private theorem ft_readOnly_call {α β : Type} {w c₁ c₂ c : ℕ} {s : Memory.State}
    {p : Memory.Prog α} {a : α} {k : α → Memory.Prog β} {Q : β → Memory.State → Prop}
    (hc : c₁ + c₂ ≤ c)
    (hp : Memory.FramedTriple w s p c₁ ∅ fun r t => t = s ∧ r = a)
    (hk : Memory.FramedTriple w s (k a) c₂ ∅ Q) :
    Memory.FramedTriple w s (p >>= k) c ∅ Q :=
  (Memory.FramedTriple.call_eq (hp.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)
    (Set.empty_subset _) hk).mono hc fun _ _ h => h

/-- Input record `(icx, fc, sPref)` for cubby-level queries. -/
structure CubbyQueryInput where
  /-- Intra-cubby runtime context. -/
  icx : IntraCubbyCtx
  /-- Cubby index `fc < icx.numCubbies`. -/
  fc : ℕ
  /-- Intra-cubby preferred slot `sPref < 2 ^ (6 * icx.ell)`. -/
  sPref : ℕ
deriving Repr, DecidableEq

/-- Explicit 18-word left-associated register encoding of `CubbyQueryInput`. -/
word_enc_structure cubbyQueryInputWords : CubbyQueryInput where
  icx : intraCubbyCtxWords,
  fc : wordWords,
  sPref : wordWords

instance : WordEncoding CubbyQueryInput := ⟨18, cubbyQueryInputWords⟩

/-- Input record `(q, dVal)` for depth-specific intra-cubby queries. -/
structure CubbyLevelInput where
  /-- Cubby query context `(icx, fc, sPref)`. -/
  q : CubbyQueryInput
  /-- Priority depth `dVal ≤ P.depth`. -/
  dVal : ℕ
deriving Repr, DecidableEq

/-- Explicit 19-word left-associated register encoding of `CubbyLevelInput`. -/
word_enc_structure cubbyLevelInputWords : CubbyLevelInput where
  q : cubbyQueryInputWords,
  dVal : wordWords

instance : WordEncoding CubbyLevelInput := ⟨19, cubbyLevelInputWords⟩

/-! ### 3. Co-depth sub-array scan and `cubbyFindKickGenProg` -/

private theorem fin_find?_or_eq_merge_min {N : ℕ} (p q : Fin N → Bool) :
    (Fin.find? fun r => p r || q r).map Fin.val =
      Option.merge min ((Fin.find? p).map Fin.val) ((Fin.find? q).map Fin.val) := by
  cases hp : Fin.find? p <;> cases hq : Fin.find? q
  · have hnone : (Fin.find? fun r => p r || q r) = none :=
      Fin.find?_eq_none_iff.mpr fun r => by
        simp only [Fin.find?_eq_none_iff.mp hp r, Fin.find?_eq_none_iff.mp hq r, Bool.or_self]
    simp only [hnone, Option.map_none, Option.merge]
  · rename_i rq
    obtain ⟨hrq, hrq_min⟩ := Fin.find?_eq_some_iff.mp hq
    have hor : (Fin.find? fun r => p r || q r) = some rq := Fin.find?_eq_some_iff.mpr
      ⟨by simp only [hrq, Bool.or_true], fun r hr => by
        simp only [Fin.find?_eq_none_iff.mp hp r, Bool.false_or, hrq_min r hr]⟩
    simp only [hor, Option.map_none, Option.map_some, Option.merge]
  · rename_i rp
    obtain ⟨hrp, hrp_min⟩ := Fin.find?_eq_some_iff.mp hp
    have hor : (Fin.find? fun r => p r || q r) = some rp := Fin.find?_eq_some_iff.mpr
      ⟨by simp only [hrp, Bool.true_or], fun r hr => by
        simp only [Fin.find?_eq_none_iff.mp hq r, Bool.or_false, hrp_min r hr]⟩
    simp only [hor, Option.map_none, Option.map_some, Option.merge]
  · rename_i rp rq
    obtain ⟨hrp, hrp_min⟩ := Fin.find?_eq_some_iff.mp hp
    obtain ⟨hrq, hrq_min⟩ := Fin.find?_eq_some_iff.mp hq
    let rMin : Fin N := if rp ≤ rq then rp else rq
    have hrMin : (Fin.find? fun r => p r || q r) = some rMin :=
      Fin.find?_eq_some_iff.mpr ⟨by by_cases h : rp ≤ rq <;>
          simp only [rMin, h, ↓reduceIte, hrp, hrq, Bool.true_or, Bool.or_true],
        fun r hr => by
          have hle_p : rMin ≤ rp := by
            by_cases h : rp ≤ rq <;> simp only [rMin, h, ↓reduceIte] <;> omega
          have hle_q : rMin ≤ rq := by
            by_cases h : rp ≤ rq <;> simp only [rMin, h, ↓reduceIte, le_rfl]
          simp only [hrp_min r (hr.trans_le hle_p), hrq_min r (hr.trans_le hle_q), Bool.or_self]⟩
    rw [hrMin]
    simp only [Option.map_some, Option.merge, Nat.min_def, rMin]
    by_cases h1 : rp ≤ rq <;> by_cases h2 : rp.val ≤ rq.val <;> simp only [h1, h2, ↓reduceIte]
    · exact absurd (Fin.le_def.mp h1) h2
    · exact absurd (Fin.le_def.mpr h2) h1

private def cubbyFindCoDepthGenProg (d : (CubbyQueryInput × ℕ) × ℕ) :
    Memory.Prog (Option ℕ) := do
  let ((q, bS), thr) := d
  let icx := q.icx
  let fc := q.fc
  let sPref := q.sPref
  let coVBA : VBAParams := ⟨icx.frp, icx.coDepthG, icx.ell, icx.numCubbies,
    icx.frp.offPop + 14 * icx.regWords, icx.regWords, icx.offMeta, 0, icx.maxPages⟩
  let sh6 ← pure (6 * icx.ell)
  let cubbySz ← pure (1 <<< sh6)
  if 0 < bS then
    if bS < icx.frp.b then
      if thr < icx.frp.b then
        if fc < icx.numCubbies then
          if sPref < cubbySz then
            if 0 < icx.coDepthG then
              let qBin ← pure (sPref / bS)
              let binStart ← pure (qBin * bS)
              let globBin ← pure (fc * cubbySz + binStart)
              let sc ← pure (globBin / icx.coDepthG)
              let subStart ← pure (globBin % icx.coDepthG)
              let words ← vbaReadSubChunkWordsGenProg (coVBA, sc)
              let packed ← extractSubArrayPackedGenProg ⟨icx.frp, words.1, words.2, subStart, bS⟩
              if packed < icx.frp.powBHalf then
                let pos ← lookupFindKickProg (icx.frp, (packed, (bS, thr)))
                if pos < bS then
                  let rem ← pure (cubbySz - binStart)
                  if pos < rem then
                    let r ← pure (binStart + pos)
                    pure (some r)
                  else pure none
                else pure none
              else pure none
            else pure none
          else pure none
        else pure none
      else pure none
    else pure none
  else pure none

private theorem cubbyFindCoDepth_arith_fits {w ell numCubbies G fc sPref bS : ℕ}
    (htot_w : (numCubbies + 1) * 2 ^ (6 * ell) < 2 ^ w)
    (hfc : fc < numCubbies)
    (hsP : sPref < 1 <<< (6 * ell)) :
    let cubbySz := 1 <<< (6 * ell)
    let qBin := sPref / bS
    let binStart := qBin * bS
    let globBin := fc * cubbySz + binStart
    binStart ≤ cubbySz ∧
      qBin < 2 ^ w ∧
      binStart < 2 ^ w ∧
      globBin < 2 ^ w ∧
      globBin / G < 2 ^ w ∧
      globBin % G < 2 ^ w ∧
      (∀ pos, pos < cubbySz - binStart → binStart + pos < 2 ^ w) := by
  dsimp only
  have hs6_lt : 2 ^ (6 * ell) < 2 ^ w :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt htot_w
  have hbs_le : (sPref / bS) * bS ≤ sPref := Nat.div_mul_le_self _ _
  rw [Nat.one_shiftLeft] at hsP ⊢
  have hglob_lt : fc * 2 ^ (6 * ell) + (sPref / bS) * bS < 2 ^ w :=
    Nat.lt_trans (((Nat.add_lt_add_left (hbs_le.trans_lt hsP) (fc * 2 ^ (6 * ell))).trans_eq
      (Nat.add_one_mul fc _).symm).trans_le
      (Nat.mul_le_mul_right _ ((Nat.succ_le_of_lt hfc).trans (Nat.le_succ _)))) htot_w
  exact ⟨hbs_le.trans hsP.le, (Nat.div_le_self sPref bS).trans_lt (hsP.trans hs6_lt),
    hbs_le.trans_lt (hsP.trans hs6_lt), hglob_lt, (Nat.div_le_self _ _).trans_lt hglob_lt,
    (Nat.mod_le _ _).trans_lt hglob_lt,
    fun pos _ => (by omega : (sPref / bS) * bS + pos < 2 ^ (6 * ell)).trans hs6_lt⟩

private theorem realizesBounded_cubbyFindCoDepthGen :
    RealizesBounded .exact cubbyFindCoDepthGenProg
      (appendWords (appendWords cubbyQueryInputWords wordWords) wordWords)
      (WordEncoding.encode (α := Option ℕ))
      (fun w ((q, _), _) s => IntraCubbyPre w q.icx s)
      (fun _ _ => 0) := by
  unfold cubbyFindCoDepthGenProg
  realize [realizesBounded_vbaReadSubChunkWordsGen, realizes_extractSubArrayPackedGen,
    realizesBounded_lookupFindKick]
  all_goals
    rcases d with ⟨⟨q, bS⟩, thr⟩
    dsimp only [IntraCubbyCtx.ltp, IntraCubbyCtx.coVBA] at *
    obtain ⟨hEq, hw, _, h8e, h4b⟩ := intraCubbyPre_arith_bounds h
    subst hEq
    have hs6_lt : (1 <<< (6 * q.icx.ell)) < 2 ^ q.icx.frp.w :=
      Eq.mp (congrArg (· < _) (Nat.one_shiftLeft _).symm) h.env.coEnv.sixEll_lt_two_pow_w
    have h1_lt : 1 < 2 ^ q.icx.frp.w := Nat.pow_lt_pow_right Nat.one_lt_two hw
    have hca := h.env.coEnv.fits_aux
    have hw_pow := @Nat.lt_two_pow_self q.icx.frp.w
    dsimp only [IntraCubbyCtx.coVBA] at hca
  all_goals unfold Fits at *
  all_goals first
    | exact h.coVBA_pre
    | exact ⟨rfl, h.frpValid.mono (Memory.frontier_le_clientState _ _)⟩
    | exact h.frpValid.mono (le_trans (Memory.frontier_le_clientState _ _)
        (Memory.frontier_le_clientState _ _))
    | exact (by assumption)
    | (obtain ⟨h1, _, h3, h4, _, _, h7⟩ := cubbyFindCoDepth_arith_fits (G := q.icx.coDepthG)
         (bS := bS) h.env.coEnv.cubby_mul_lt_w (by assumption) (by assumption)
       first | exact h1 | exact h3 | exact h4 | exact h7 _ (by assumption))
    | omega

private theorem findKickPred_eq_decide {b G : ℕ} (A : MiniArray ℕ G) (hG_pos : 0 < G)
    (hfit : G + 5 * nibblePref A G ≤ b) (thr r : ℕ) (hr : r < G) :
    findKickPred b (packCombined4 A) G thr r = decide (thr ≤ A.read ⟨r, hr⟩) := by
  have hfit_d : G + nibblePref A G ≤ b := by omega
  have hm1 := nibblePref_mono A (by omega : r ≤ r + 1)
  have hmG := nibblePref_mono A (by omega : r + 1 ≤ G)
  have hex := extractSubChunkEntry_eq A ⟨r, hr⟩
  dsimp only [findKickPred] at hex ⊢
  rw [select1Entry_packCombined4_eq A hfit_d ⟨G - 1, Nat.sub_lt hG_pos Nat.one_pos⟩,
    Nat.sub_add_cancel hG_pos, show G - 1 + nibblePref A G + 1 = G + nibblePref A G by omega,
    (split_packCombined4_eq A).2, select1Entry_packCombined4_eq A hfit_d ⟨r, hr⟩]
  split_ifs with hr0
  · subst hr0
    simp only [Nat.zero_add, ↓reduceIte] at hex hm1 hmG ⊢
    simp only [hex, Nat.zero_le, (by omega : nibblePref A 1 ≤ b), true_and]
  · have hsp := select1Entry_packCombined4_eq A hfit_d ⟨r - 1, by omega⟩
    dsimp only at hsp
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)] at hsp
    simp only [hr0, ↓reduceIte] at hex
    simp only [hsp, hex, (by omega : r ≤ r - 1 + nibblePref A r + 1),
      (by omega : r - 1 + nibblePref A r + 1 ≤ r + nibblePref A (r + 1)),
      (by omega : r + nibblePref A (r + 1) ≤ b), true_and]

private theorem findKickPure_packCombined4_eq {b G : ℕ} (A : MiniArray ℕ G)
    (hfit : G + 5 * nibblePref A G ≤ b) (thr : ℕ) :
    findKickPure b (packCombined4 A) G thr =
      match Fin.find? (fun r : Fin G => decide (thr ≤ A.read r)) with
      | some r => r.val
      | none => b := by
  unfold findKickPure
  rcases Nat.eq_zero_or_pos G with rfl | hG_pos
  · simp only [↓reduceIte, Fin.find?_eq_none_iff.mpr (fun r => Fin.elim0 r)]
  · have hpred := findKickPred_eq_decide A hG_pos hfit thr
    simp only [hG_pos.ne', ↓reduceIte]
    cases hff : Fin.find? (fun r : Fin G => decide (thr ≤ A.read r)) with
    | none => exact congrArg (Option.getD · b) (List.find?_eq_none.mpr fun r hr => Bool.eq_false_iff
        |>.mp ((hpred r (List.mem_range.mp hr)).trans (Fin.find?_eq_none_iff.mp hff ⟨r, _⟩)))
    | some r₀ =>
      obtain ⟨hr₀, hmin⟩ := Fin.find?_eq_some_iff.mp hff
      exact congrArg (Option.getD · b) (List.find?_eq_some_iff_getElem.mpr
        ⟨by simp only [hpred _ r₀.isLt, hr₀], r₀.val, List.length_range.symm ▸ r₀.isLt,
          by simp only [List.getElem_range], fun k hk => by simp only [List.getElem_range,
            hpred _ (hk.trans r₀.isLt), hmin ⟨k, _⟩ hk, Bool.not_false]⟩)

private theorem fin_find?_interval_eq {N binStart bS : ℕ} (h : binStart + bS ≤ N)
    (inBin : Fin N → Bool)
    (hin : ∀ r : Fin N, inBin r = true ↔ binStart ≤ r.val ∧ r.val < binStart + bS)
    (Q : Fin N → Bool) (subQ : Fin bS → Bool)
    (hQ : ∀ j : Fin bS,
      subQ j = Q ⟨binStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le h⟩) :
    (Fin.find? fun r : Fin N => inBin r && Q r).map Fin.val =
      match Fin.find? subQ with | none => none | some j₀ => some (binStart + j₀.val) := by
  have hfalse (r : Fin N) (hf : ∀ h1 h2, subQ ⟨r.val - binStart,
      Nat.sub_lt_left_of_lt_add h1 h2⟩ = false) : (inBin r && Q r) = false :=
    (Bool.eq_false_or_eq_true (inBin r)).elim (fun hb => And.elim (fun h1 h2 => hb.symm ▸
      (Bool.true_and _).trans ((congrArg Q (Fin.ext (Nat.add_sub_of_le h1).symm :
        r = ⟨_, by omega⟩)).trans ((hQ ⟨_, by omega⟩).symm.trans (hf h1 h2)))) ((hin r).mp hb))
      fun hb => hb.symm ▸ Bool.false_and _
  cases hff : Fin.find? subQ with
  | none => exact Option.map_eq_none_iff.mpr (Fin.find?_eq_none_iff.mpr fun r =>
      hfalse r fun _ _ => Fin.find?_eq_none_iff.mp hff _)
  | some j₀ => exact congrArg (Option.map Fin.val) <| (Fin.find?_eq_some_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨(hin _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j₀.isLt _⟩,
        (hQ j₀).symm.trans (Fin.find?_eq_some_iff.mp hff).1⟩, fun r hr => hfalse r fun h1 _ =>
        (Fin.find?_eq_some_iff.mp hff).2 _ (Fin.lt_def.mpr (Nat.sub_lt_left_of_lt_add h1
          (Fin.lt_def.mp hr)))⟩ : Fin.find? _ = some ⟨_, by omega⟩)

private theorem merge_min_findFree_coDepth_eq_findKick {P : BallsToSlots.KickTree.Params}
    {α : Type*} {st : BallsToSlots.KickTree.State P α} (hfree0 : FreeDepthZero st)
    (hx : Fin (2 ^ P.hashBits)) {d : Fin (P.depth + 1)} (hd : d.val ≠ 0) :
    Option.merge min ((P.findFree st hx d).map Fin.val)
        ((Fin.find? fun r : Fin P.slotCount =>
          decide (P.InBin hx d r) && decide (P.depth + 1 - d.val ≤ coDepthOf st r)).map Fin.val) =
      (P.findKick st hx d).map Fin.val := by
  unfold BallsToSlots.KickTree.Params.findFree BallsToSlots.KickTree.Params.findKick
  rw [← fin_find?_or_eq_merge_min]
  refine congrArg (Option.map Fin.val) (congrArg Fin.find? (funext fun r => ?_))
  rw [← Bool.and_or_distrib_left]
  refine congrArg (decide (P.InBin hx d r) && ·) (Bool.eq_iff_iff.mpr ?_).symm
  rw [decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq]
  exact slotDepth_lt_iff_free_or_coDepth hfree0 hd r

private theorem cubbyBinSize_lt_b {w k : ℕ} {icx : IntraCubbyCtx} (henv : IntraCubbyEnv w icx)
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) (hd0 : d_lvl.val ≠ 0) :
    (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)).binSize d_lvl <
      icx.frp.b := by
  have hell : 65 ≤ icx.ell := henv.ltpEnv.ell_ge
  have hle_G : (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).binSize d_lvl ≤ cubbyCoDepthG icx.ell :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le (two_le_cubbyCoDepthG (by omega)))
      (cubbyBinSize_dvd_coDepthG d_lvl hd0)
  have hG_ub := cubbyCoDepthG_le (by omega : 0 < icx.ell)
  have h67 : 65 * icx.ell ^ 6 ≤ icx.ell ^ 7 :=
    (Nat.mul_le_mul_right _ hell).trans_eq (by rw [Nat.mul_comm, ← Nat.pow_succ])
  have hpos : 0 < icx.ell ^ 6 := Nat.pow_pos (by omega)
  have hpow : 46656 * icx.ell ^ 6 < 65536 * icx.ell ^ 7 := by omega
  exact (hle_G.trans hG_ub).trans_lt (hpow.trans_le henv.pow7_le_b)

private structure CubbyCoDepthSliceGeom (ell G cubbySz fc binStart bS sc subStart : ℕ) : Prop where
  bin_end_le : binStart + bS ≤ cubbySz
  sc_lt : sc < fc.succ * (cubbySz / G)
  sub_end_le : subStart + bS ≤ G

private theorem cubbyCoDepth_slice_geom {ell G fc sPref bS : ℕ}
    (hell : 65 ≤ ell) (hG_eq : G = cubbyCoDepthG ell)
    (hbS_dvd : bS ∣ G) (hsP : sPref < 2 ^ (6 * ell)) :
    CubbyCoDepthSliceGeom ell G (2 ^ (6 * ell)) fc ((sPref / bS) * bS) bS
      ((fc * 2 ^ (6 * ell) + (sPref / bS) * bS) / G)
      ((fc * 2 ^ (6 * ell) + (sPref / bS) * bS) % G) := by
  have hG_pos : 0 < G := hG_eq ▸ (by decide : 0 < 2).trans_le (two_le_cubbyCoDepthG (by omega))
  obtain ⟨mQ, hmQ⟩ := hG_eq ▸ cubbyCoDepthG_dvd (by omega : 6 ≤ ell)
  obtain ⟨mG, hmG⟩ := hbS_dvd
  have hmC : 2 ^ (6 * ell) = bS * (mG * mQ) := hmQ.trans (hmG ▸ Nat.mul_assoc bS mG mQ)
  refine ⟨(Nat.add_one_mul _ _).symm.trans_le ((Nat.mul_le_mul_right bS
      (Nat.div_lt_of_lt_mul (hmC ▸ hsP))).trans_eq (Nat.mul_comm _ bS ▸ hmC.symm)),
    hmQ ▸ (Nat.mul_div_cancel_left mQ hG_pos).symm ▸ Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_left_comm G fc.succ mQ, Nat.add_one_mul fc (G * mQ), ← hmQ]
      exact Nat.add_lt_add_left ((Nat.div_mul_le_self sPref bS).trans_lt hsP) _), ?_⟩
  rw [hmC, ← Nat.mul_assoc, Nat.mul_comm fc bS, Nat.mul_assoc bS, Nat.mul_comm (sPref / bS) bS,
    ← Nat.mul_add bS, hmG, Nat.mul_mod_mul_left, Nat.mul_comm bS, ← Nat.add_one_mul,
    Nat.mul_comm bS mG]
  exact Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.pos_of_mul_pos_left (hmG ▸ hG_pos)))

private theorem cubbyFindCoDepth_subArr_eq {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    (henv : IntraCubbyEnv w icx) {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hco_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
      (arr (gIdx / icx.coDepthG)).read
        ⟨gIdx % icx.coDepthG, Nat.mod_lt _ henv.coDepthG_pos⟩ = coDepthOf st r)
    {binStart bS : ℕ} (hbs_add : binStart + bS ≤ 2 ^ (6 * icx.ell))
    (hsub_end : (fc * 2 ^ (6 * icx.ell) + binStart) % icx.coDepthG + bS ≤ icx.coDepthG)
    (j : Fin bS) :
    (subMiniArray (arr ((fc * 2 ^ (6 * icx.ell) + binStart) / icx.coDepthG))
      ((fc * 2 ^ (6 * icx.ell) + binStart) % icx.coDepthG) bS hsub_end).read j =
      coDepthOf st ⟨binStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le hbs_add⟩ := by
  have hj := (Nat.add_lt_add_left j.isLt _).trans_le hsub_end
  have hge := (Nat.add_assoc (fc * 2 ^ (6 * icx.ell)) binStart j.val).symm.trans
    ((congrArg (· + j.val) (Nat.div_add_mod _ icx.coDepthG).symm).trans (Nat.add_assoc _ _ _))
  rw [← hco_entries ⟨binStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le hbs_add⟩,
    read_subMiniArray]
  simp only [MiniArray.read, hge, Nat.mul_add_div henv.coDepthG_pos, Nat.mul_add_mod,
    Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]

private structure CubbyTreeRel {α : Type*} (w : ℕ) (icx : IntraCubbyCtx) (k : ℕ)
    (s : Memory.State) (arr : ℕ → MiniArray ℕ icx.coDepthG) (fc : ℕ)
    (st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α) : Prop where
  pre : IntraCubbyPre w icx s
  frp_rep : FRTablesRep icx.frp s.mem
  co_vba : VarBitArrayRep icx.coVBA arr s.mem
  lvl_rep : LevelTabsRep icx.ltp k s.mem
  fc_lt : fc < icx.numCubbies
  tree_valid : (extractFreeTree icx.ftp s.mem fc).Valid
  tree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).slotCount,
    (extractFreeTree icx.ftp s.mem fc).isFree r.val = (st.assignment.occupant r).isNone
  co_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).slotCount,
    let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
    (arr (gIdx / icx.coDepthG)).read
      ⟨gIdx % icx.coDepthG, Nat.mod_lt _ pre.env.coDepthG_pos⟩ = coDepthOf st r

private theorem framedTriple_cubbyFindCoDepthGen {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) (hd0 : d_lvl.val ≠ 0) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let coProg := cubbyFindCoDepthGenProg
      ((⟨icx, fc, (P.preferredSlot hx).val⟩, P.binSize d_lvl), P.depth + 1 - d_lvl.val)
    Memory.FramedTriple w s coProg 12 ∅ fun res t =>
      t = s ∧ res = (Fin.find? fun r : Fin P.slotCount =>
        decide (P.InBin hx d_lvl r) && decide (P.depth + 1 - d_lvl.val ≤ coDepthOf st r)).map
          Fin.val := by
  intro P coProg
  obtain ⟨rfl, _, hell, h8e, _⟩ := intraCubbyPre_arith_bounds hrel.pre
  have hbS_dvd : P.binSize d_lvl ∣ icx.coDepthG :=
    hrel.pre.env.coDepthG_eq ▸ cubbyBinSize_dvd_coDepthG d_lvl hd0
  obtain ⟨hbin, hsc0, hsub_e⟩ := cubbyCoDepth_slice_geom (fc := fc) hell hrel.pre.env.coDepthG_eq
    hbS_dvd (P.preferredSlot hx).isLt
  have hsc := hsc0.trans_le (Nat.mul_le_mul_right _ hrel.fc_lt)
  have hsub := cubbyFindCoDepth_subArr_eq hrel.pre.env hrel.co_entries hbin hsub_e
  have hD_lt : P.depth < icx.ell := cubbyDepth_lt_ell (by omega : 0 < icx.ell) k
  have hfit_sub := nibblePref_five_le_half hell hrel.pre.env.pow7_le_b ((Nat.le_of_dvd
    hrel.pre.env.coDepthG_pos hbS_dvd).trans (hrel.pre.env.coDepthG_eq ▸ cubbyCoDepthG_le
      (by omega))) _ fun j => (hsub j).trans_lt ((coDepthOf_le_depth st _).trans_lt hD_lt)
  have hpk := hrel.pre.frpValid.powBHalf_eq ▸ (packCombined4_lt _).trans_le
    (Nat.pow_le_pow_right two_pos hfit_sub)
  have hbS_lt : P.binSize d_lvl < icx.frp.b := cubbyBinSize_lt_b hrel.pre.env d_lvl hd0
  simp only [coProg, cubbyFindCoDepthGenProg, Nat.one_shiftLeft, Nat.two_pow_pos _, hbS_lt,
    (by omega : P.depth + 1 - d_lvl.val < icx.frp.b), hrel.fc_lt,
    (show (P.preferredSlot hx).val < 2 ^ (6 * icx.ell) from (P.preferredSlot hx).isLt),
    hrel.pre.env.coDepthG_pos, ↓reduceIte, pure_bind]
  refine ft_readOnly_call (c₂ := 6) le_rfl
    (framedTriple_vbaReadSubChunkWordsGen hrel.pre.coVBA_pre hrel.co_vba hsc) ?_
  refine ft_readOnly_call (c₂ := 2) le_rfl (extractSubArrayPackedGenProg_framedTriple
    hrel.pre.frpValid hrel.frp_rep _ ((hrel.co_vba.choose_spec.choose_spec.1 _ hsc).trans
      (Nat.div_le_self _ _)) hsub_e (hfit_sub.trans (Nat.div_le_self _ _))) ?_
  simp only [hpk, ↓reduceIte]
  refine ft_readOnly_call (c₂ := 0) le_rfl (framedTriple_lookupFindKick hrel.pre.frpValid
    hrel.frp_rep hpk hbS_lt (by omega)) ?_
  rw [fin_find?_interval_eq (N := P.slotCount) hbin (fun r => decide (P.InBin hx d_lvl r))
    (fun r => by
      have hpos : 0 < P.binSize d_lvl := Nat.two_pow_pos _
      simp only [decide_eq_true_eq, BallsToSlots.KickTree.Params.InBin, Nat.div_eq_iff hpos]
      omega) _ _
    fun j => congrArg (fun x => decide (P.depth + 1 - d_lvl.val ≤ x)) (hsub j),
    findKickPure_packCombined4_eq _ (hfit_sub.trans (Nat.div_le_self _ _)) _]
  cases Fin.find? (fun j : Fin (P.binSize d_lvl) => decide (P.depth + 1 - d_lvl.val ≤
    (subMiniArray (arr _) _ _ hsub_e).read j)) with
  | none =>
    simp only [Nat.not_lt.mpr hbS_lt.le, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | some j₀ =>
    simp only [j₀.isLt, Nat.lt_sub_of_add_lt ((Nat.add_comm j₀.val _).trans_lt
      ((Nat.add_lt_add_left j₀.isLt _).trans_le hbin)), ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private def minOptionNatGenProg (p : Option ℕ × Option ℕ) : Memory.Prog (Option ℕ) := do
  let o1 ← pure p.1
  let o2 ← pure p.2
  match o1 with
  | some rf =>
    match o2 with
    | some rc =>
      let best ← pure (if rf ≤ rc then rf else rc)
      pure (some best)
    | none => pure (some rf)
  | none =>
    match o2 with
    | some rc => pure (some rc)
    | none => pure none

private theorem realizesBounded_minOptionNatGen :
    RealizesBounded .exact minOptionNatGenProg
      (WordEncoding.encode (α := Option ℕ × Option ℕ))
      (WordEncoding.encode (α := Option ℕ))
      (fun w _ _ => 0 < w)
      (fun _ _ => 0) := by
  unfold minOptionNatGenProg
  realize []
  all_goals
    have hw_pow := @Nat.lt_two_pow_self w
    unfold Fits at *
    omega

private def icxReadDepthGenProg (icx : IntraCubbyCtx) : Memory.Prog ℕ := do
  let offL ← pure (icx.frp.offPop + icx.regWords)
  let ltp : LevelTabsParams := ⟨icx.frp, offL, icx.ell⟩
  readCubbyDepthGenProg ltp

private theorem realizesBounded_icxReadDepthGen :
    RealizesBounded .exact icxReadDepthGenProg intraCubbyCtxWords (WordEncoding.encode (α := ℕ))
      (fun w icx _ => LevelTabsEnv w icx.ltp) (fun _ _ => 0) := by
  unfold icxReadDepthGenProg
  realize [realizesBounded_readCubbyDepthGen]
  all_goals
    have hEq : d.frp.w = w := h.w_eq
    subst hEq
    have hw : 0 < d.frp.w := h.w_pos
    have h8e : 8 * d.ell < d.frp.b := h.eight_ell_lt_b
    have h4b : 4 * d.frp.b < d.frp.w := h.four_b_lt_w
    have hfitL : Fits d.frp.w (d.frp.base + (d.frp.offPop + d.regWords) +
      packedWords (d.ell + 2) d.ell d.frp.w) := h.fits_lvl
    have hw_pow := @Nat.lt_two_pow_self d.frp.w
  all_goals unfold Fits at *
  all_goals first | exact h | omega

private def icxReadOptBinSizeGenProg (d : IntraCubbyCtx × ℕ) : Memory.Prog ℕ := do
  let offL ← pure (d.1.frp.offPop + d.1.regWords)
  let ltp : LevelTabsParams := ⟨d.1.frp, offL, d.1.ell⟩
  readCubbyOptBinSizeGenProg (ltp, d.2)

private theorem realizesBounded_icxReadOptBinSizeGen :
    RealizesBounded .exact icxReadOptBinSizeGenProg
      (appendWords intraCubbyCtxWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w d _ => LevelTabsEnv w d.1.ltp) (fun _ _ => 0) := by
  unfold icxReadOptBinSizeGenProg
  realize [realizesBounded_readCubbyOptBinSizeGen]
  all_goals
    have hEq : d.1.frp.w = w := h.w_eq
    subst hEq
    have hw : 0 < d.1.frp.w := h.w_pos
    have h8e : 8 * d.1.ell < d.1.frp.b := h.eight_ell_lt_b
    have h4b : 4 * d.1.frp.b < d.1.frp.w := h.four_b_lt_w
    have hfitL : Fits d.1.frp.w (d.1.frp.base + (d.1.frp.offPop + d.1.regWords) +
      packedWords (d.1.ell + 2) d.1.ell d.1.frp.w) := h.fits_lvl
    have hw_pow := @Nat.lt_two_pow_self d.1.frp.w
  all_goals unfold Fits at *
  all_goals first | exact h | omega

private def cubbyFindKickFreeSubProg (d : CubbyQueryInput × ℕ) :
    Memory.Prog (Option ℕ) := do
  let icx := d.1.icx
  if d.1.fc < icx.numCubbies then
    let bTree ← pure (1 <<< icx.ell)
    let offT ← pure (icx.frp.offPop + 8 * icx.regWords)
    let ftp : FreeTreeParams :=
      ⟨icx.frp, bTree, icx.nodeChunks, offT, icx.regWords, icx.maxNodeIdx⟩
    let res ← freeTreeFindInRangeGenProg (ftp, (d.1.fc, (d.1.sPref, d.2)))
    let sh6 ← pure (6 * icx.ell)
    let pow6 ← pure (1 <<< sh6)
    if res < pow6 then pure (some res) else pure none
  else
    pure none

private theorem realizesBounded_cubbyFindKickFreeSub :
    RealizesBounded .exact cubbyFindKickFreeSubProg
      (appendWords cubbyQueryInputWords wordWords) (WordEncoding.encode (α := Option ℕ))
      (fun w d s => IntraCubbyPre w d.1.icx s) (fun _ _ => 0) := by
  unfold cubbyFindKickFreeSubProg
  realize [realizesBounded_freeTreeFindInRangeGen]
  all_goals
    rcases d with ⟨q, bS⟩
    dsimp only [IntraCubbyCtx.ftp, IntraCubbyCtx.coVBA] at *
    have henv := h.env
    obtain ⟨hEq, hw, hell, h8e, h4b⟩ := intraCubbyPre_arith_bounds h
    subst hEq
    have hw_pow := @Nat.lt_two_pow_self q.icx.frp.w
    have h6e_lt_w : 6 * q.icx.ell < q.icx.frp.w := by omega
    have hca := henv.coEnv.fits_aux
    dsimp only [IntraCubbyCtx.coVBA] at hca
    unfold Fits at *
  all_goals first
    | exact rfl
    | exact h.ftp_valid
    | exact (Nat.mul_le_mul_right ((1 <<< q.icx.ell) ^ 6)
        (by omega : q.fc + 1 ≤ q.icx.numCubbies)).trans henv.cubbies_le_tree
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | omega

private theorem fin_find?_map_val_cast {N₁ N₂ : ℕ} (h : N₁ = N₂) (Q : ℕ → Bool) :
    (Fin.find? fun r : Fin N₁ => Q r.val).map Fin.val =
      (Fin.find? fun r : Fin N₂ => Q r.val).map Fin.val := by
  subst h
  rfl

private theorem findFree_extractFreeTree_eq {α : Type*} {icx : IntraCubbyCtx} {k : ℕ}
    {mem : ℕ → ℕ} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (htree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      (extractFreeTree icx.ftp mem fc).isFree r.val = (st.assignment.occupant r).isNone)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let bS := if d_lvl.val = 0 then 0 else P.binSize d_lvl
    ((Fin.find? fun r : Fin (icx.ftp.B ^ 6) =>
      (extractFreeTree icx.ftp mem fc).isFree r.val &&
        decide (bS = 0 ∨ ((P.preferredSlot hx).val / bS * bS ≤ r.val ∧
          r.val < (P.preferredSlot hx).val / bS * bS + bS))).map Fin.val) =
      (P.findFree st hx d_lvl).map Fin.val := by
  intro P bS
  have hslot_eq : icx.ftp.B ^ 6 = P.slotCount := ftp_B_pow6_eq
  rw [fin_find?_map_val_cast hslot_eq (fun r => (extractFreeTree icx.ftp mem fc).isFree r &&
    decide (bS = 0 ∨ ((P.preferredSlot hx).val / bS * bS ≤ r ∧
      r < (P.preferredSlot hx).val / bS * bS + bS)))]
  refine congrArg (Option.map Fin.val) (congrArg Fin.find? (funext fun r => ?_))
  rw [htree_occ r, Bool.and_comm]
  refine congrArg (· && (st.assignment.occupant r).isNone) ?_
  by_cases hd0 : d_lvl.val = 0
  · have hd_z : d_lvl = ⟨0, Nat.zero_lt_succ P.depth⟩ := Fin.ext hd0
    simp only [bS, ↓reduceIte, true_or, decide_true, hd_z, P.inBin_zero]
  · have hbS_pos : 0 < P.binSize d_lvl := Nat.two_pow_pos _
    simp only [bS, hd0, ↓reduceIte, decide_eq_decide, or_iff_right (Nat.ne_of_gt hbS_pos),
      BallsToSlots.KickTree.Params.InBin, Nat.div_eq_iff hbS_pos]
    omega

private theorem framedTriple_clamp_opt {w N M : ℕ} {s : Memory.State} (hNM : N = M)
    (opt : Option (Fin N)) :
    Memory.FramedTriple w s
      (let r := (opt.map Fin.val).getD M
       if r < M then pure (some r) else pure none) 0 ∅ fun res t =>
      t = s ∧ res = opt.map Fin.val := by
  cases opt with
  | none =>
    simp only [Option.map_none, Option.getD_none, Nat.lt_irrefl, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | some r₀ =>
    have hr₀ : r₀.val < M := hNM ▸ r₀.isLt
    simp only [Option.map_some, Option.getD_some, hr₀, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem framedTriple_cubbyFindKickFreeSub {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let bS := if d_lvl.val = 0 then 0 else P.binSize d_lvl
    Memory.FramedTriple w s
      (cubbyFindKickFreeSubProg (⟨icx, fc, (P.preferredSlot hx).val⟩, bS))
      (42 * icx.nodeChunks) ∅ fun res t =>
        t = s ∧ res = (P.findFree st hx d_lvl).map Fin.val := by
  have hwEq := hrel.pre.env.ltpEnv.w_eq
  subst hwEq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  let bS := if d_lvl.val = 0 then 0 else P.binSize d_lvl
  have hB6_eq : icx.ftp.B ^ 6 = 2 ^ (6 * icx.ell) := ftp_B_pow6_eq
  have hbin : bS = 0 ∨ (bS ≤ icx.ftp.frp.b ∧ (P.preferredSlot hx).val < icx.ftp.B ^ 6) := by
    by_cases hd0 : d_lvl.val = 0
    · exact Or.inl (by simp only [bS, hd0, ↓reduceIte])
    · refine Or.inr ⟨?_, hB6_eq.symm ▸ (P.preferredSlot hx).isLt⟩
      simp only [bS, hd0, ↓reduceIte]
      exact (cubbyBinSize_lt_b hrel.pre.env d_lvl hd0).le
  unfold cubbyFindKickFreeSubProg
  dsimp only [IntraCubbyCtx.ftp]
  simp only [hrel.fc_lt, ↓reduceIte, pure_bind]
  refine ft_readOnly_call (c₂ := 0) le_rfl (framedTriple_freeTreeFindInRangeGen hrel.pre.ftp_valid
    hrel.frp_rep ((Nat.mul_le_mul_right _ hrel.fc_lt).trans hrel.pre.env.cubbies_le_tree)
    hrel.tree_valid hbin) ?_
  rw [findFree_extractFreeTree_eq hrel.tree_occ hx d_lvl, Nat.one_shiftLeft (6 * icx.ell), hB6_eq]
  exact framedTriple_clamp_opt (show P.slotCount = 2 ^ (6 * icx.ell) from rfl)
    (P.findFree st hx d_lvl)

private theorem findKick_zero_eq_none {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) (hx : Fin (2 ^ P.hashBits))
    {d : Fin (P.depth + 1)} (hd0 : d.val = 0) :
    P.findKick st hx d = none :=
  Fin.find?_eq_none_iff.mpr fun _ => Bool.and_eq_false_iff.mpr <| Or.inr <|
    decide_eq_false_iff_not.mpr <| not_lt.mpr <| Fin.le_def.mpr (hd0 ▸ Nat.zero_le _)

private theorem cubbyFindKick_nz_ft {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st) (hfree0 : FreeDepthZero st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) (hd0 : d_lvl.val ≠ 0) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let q : CubbyQueryInput := ⟨icx, fc, (P.preferredSlot hx).val⟩
    Memory.FramedTriple w s
      (do
        let D ← icxReadDepthGenProg icx
        if d_lvl.val ≤ D ∧ D < icx.ell then
          let bS ← icxReadOptBinSizeGenProg (icx, d_lvl.val)
          let optFree ← cubbyFindKickFreeSubProg (q, bS)
          let thr ← pure (D + 1 - d_lvl.val)
          let optCo ← cubbyFindCoDepthGenProg ((q, bS), thr)
          minOptionNatGenProg (optFree, optCo)
        else pure none)
      (42 * icx.nodeChunks + 16) ∅ fun res t =>
        t = s ∧ res = (P.findKick st hx d_lvl).map Fin.val := by
  obtain rfl : icx.frp.w = w := hrel.pre.env.ltpEnv.w_eq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  have hD_lt_e := cubbyDepth_lt_ell (Nat.lt_of_lt_of_le (by decide) hrel.pre.env.ltpEnv.ell_ge) k
  dsimp only [icxReadDepthGenProg, icxReadOptBinSizeGenProg, IntraCubbyCtx.ltp] at hD_lt_e ⊢
  refine ft_readOnly_call (c₂ := 42 * icx.nodeChunks + 14) (by omega)
    (framedTriple_readCubbyDepthGen hrel.pre.env.ltpEnv hrel.lvl_rep hrel.pre.haL) ?_
  simp only [Nat.lt_succ_iff.mp d_lvl.isLt, hD_lt_e, and_self, ↓reduceIte, pure_bind]
  refine ft_readOnly_call (c₂ := 42 * icx.nodeChunks + 12) (by omega)
    (framedTriple_readCubbyOptBinSizeGen hrel.pre.env.ltpEnv hrel.lvl_rep hrel.pre.haL d_lvl) ?_
  have hff := framedTriple_cubbyFindKickFreeSub hrel hx d_lvl
  simp only [hd0, ↓reduceIte] at hff ⊢
  refine ft_readOnly_call (c₂ := 12) le_rfl hff (ft_readOnly_call (c₂ := 0) le_rfl
    (framedTriple_cubbyFindCoDepthGen hrel hx d_lvl hd0) ?_)
  unfold minOptionNatGenProg
  simp only [pure_bind, ← merge_min_findFree_coDepth_eq_findKick hfree0 hx hd0]
  cases (P.findFree st hx d_lvl).map Fin.val <;> cases ((Fin.find? fun r : Fin P.slotCount =>
      decide (P.InBin hx d_lvl r) && decide (P.depth + 1 - d_lvl.val ≤ coDepthOf st r)).map
        Fin.val)
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · exact Memory.FramedTriple.pure ⟨rfl, by simp only [Option.merge, Nat.min_def]⟩

/-- Width-free `O(nodeChunks)` deterministic Word-RAM subroutine computing
`(P.findKick st hx d_lvl).map Fin.val` inside cubby `d.q.fc`. -/
def cubbyFindKickGenProg (d : CubbyLevelInput) : Memory.Prog (Option ℕ) := do
  if d.dVal = 0 then
    pure none
  else
    let D ← icxReadDepthGenProg d.q.icx
    if d.dVal ≤ D ∧ D < d.q.icx.ell then
      let bS ← icxReadOptBinSizeGenProg (d.q.icx, d.dVal)
      let optFree ← cubbyFindKickFreeSubProg (d.q, bS)
      let thr ← pure (D + 1 - d.dVal)
      let optCo ← cubbyFindCoDepthGenProg ((d.q, bS), thr)
      minOptionNatGenProg (optFree, optCo)
    else
      pure none

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`cubbyFindKickGenProg`. -/
theorem realizesBounded_cubbyFindKickGen :
    RealizesBounded .exact cubbyFindKickGenProg cubbyLevelInputWords
      (WordEncoding.encode (α := Option ℕ))
      (fun w d s => IntraCubbyPre w d.q.icx s) (fun _ _ => 0) := by
  unfold cubbyFindKickGenProg
  realize [realizesBounded_icxReadDepthGen, realizesBounded_icxReadOptBinSizeGen,
    realizesBounded_cubbyFindKickFreeSub, realizesBounded_cubbyFindCoDepthGen,
    realizesBounded_minOptionNatGen]
  all_goals
    obtain ⟨hEq, hw, _, h8e, h4b⟩ := intraCubbyPre_arith_bounds h
    subst hEq
    have hell_lt : d.q.icx.ell < 2 ^ d.q.icx.frp.w :=
      (by omega : d.q.icx.ell < d.q.icx.frp.w).trans Nat.lt_two_pow_self
    unfold Fits at *
  all_goals first
    | exact h.env.ltpEnv
    | exact (h.of_frontier_le (Memory.frontier_le_clientState _ _)).of_frontier_le
        (Memory.frontier_le_clientState _ _)
    | exact ((h.of_frontier_le (Memory.frontier_le_clientState _ _)).of_frontier_le
        (Memory.frontier_le_clientState _ _)).of_frontier_le (Memory.frontier_le_clientState _ _)
    | exact hw
    | omega

/-- Read-only (`∅`-frame, `cost ≤ 42 * icx.nodeChunks + 16`) `Memory.FramedTriple` specification of
`cubbyFindKickGenProg` refining `BallsToSlots.KickTree.Params.findKick`. -/
theorem framedTriple_cubbyFindKickGen {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} (hpre : IntraCubbyPre w icx s) (hfr_rep : FRTablesRep icx.frp s.mem)
    {arr : ℕ → MiniArray ℕ icx.coDepthG} (hco_vba : VarBitArrayRep icx.coVBA arr s.mem)
    (hlvl_rep : LevelTabsRep icx.ltp k s.mem) {fc : ℕ} (hfc : fc < icx.numCubbies)
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hfree0 : FreeDepthZero st) (htree_valid : (extractFreeTree icx.ftp s.mem fc).Valid)
    (htree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      (extractFreeTree icx.ftp s.mem fc).isFree r.val = (st.assignment.occupant r).isNone)
    (hco_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
      (arr (gIdx / icx.coDepthG)).read
        ⟨gIdx % icx.coDepthG, Nat.mod_lt _ hpre.env.coDepthG_pos⟩ = coDepthOf st r)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    Memory.FramedTriple w s
      (cubbyFindKickGenProg ⟨⟨icx, fc, (P.preferredSlot hx).val⟩, d_lvl.val⟩)
      (42 * icx.nodeChunks + 16) ∅ fun res t =>
        t = s ∧ res = (P.findKick st hx d_lvl).map Fin.val := by
  unfold cubbyFindKickGenProg
  by_cases hd0 : d_lvl.val = 0
  · simp only [hd0, ↓reduceIte]
    exact (Memory.FramedTriple.pure (c := 0)
      ⟨rfl, by rw [findKick_zero_eq_none st hx hd0, Option.map_none]⟩).mono (Nat.zero_le _)
        fun _ _ h => h
  · simp only [hd0, ↓reduceIte]
    exact cubbyFindKick_nz_ft ⟨hpre, hfr_rep, hco_vba, hlvl_rep, hfc, htree_valid, htree_occ,
      hco_entries⟩ hfree0 hx d_lvl hd0

/-! ### 4. Bin saturation and greedy unsat depth (`cubbyBinSatGenProg`,
`cubbyGreedyDepthGenProg`) -/

/-- Width-free `O(nodeChunks)` deterministic Word-RAM subroutine computing
`if P.binSaturated st hx d_lvl then 1 else 0`. -/
def cubbyBinSatGenProg (d : CubbyLevelInput) : Memory.Prog ℕ := do
  let optBinSz ← icxReadOptBinSizeGenProg (d.q.icx, d.dVal)
  let optFree ← cubbyFindKickFreeSubProg (d.q, optBinSz)
  match optFree with
  | some _ => pure 0
  | none =>
    if d.dVal = 0 then
      pure 1
    else
      let D ← icxReadDepthGenProg d.q.icx
      if d.dVal ≤ D ∧ D < d.q.icx.ell then
        let thr ← pure (D + 1 - d.dVal)
        let optCo ← cubbyFindCoDepthGenProg ((d.q, optBinSz), thr)
        match optCo with
        | some _ => pure 0
        | none => pure 1
      else
        pure 1

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`cubbyBinSatGenProg`. -/
theorem realizesBounded_cubbyBinSatGen :
    RealizesBounded .exact cubbyBinSatGenProg cubbyLevelInputWords (WordEncoding.encode (α := ℕ))
      (fun w d s => IntraCubbyPre w d.q.icx s) (fun _ _ => 0) := by
  unfold cubbyBinSatGenProg
  realize [realizesBounded_icxReadOptBinSizeGen, realizesBounded_cubbyFindKickFreeSub,
    realizesBounded_icxReadDepthGen, realizesBounded_cubbyFindCoDepthGen]
  all_goals
    obtain ⟨hEq, hw, _, h8e, h4b⟩ := intraCubbyPre_arith_bounds h
    subst hEq
    have h1_lt : 1 < 2 ^ d.q.icx.frp.w := Nat.pow_lt_pow_right Nat.one_lt_two hw
    have hell_lt : d.q.icx.ell < 2 ^ d.q.icx.frp.w :=
      (by omega : d.q.icx.ell < d.q.icx.frp.w).trans Nat.lt_two_pow_self
    unfold Fits at *
  all_goals first
    | exact h.env.ltpEnv
    | exact h.of_frontier_le (Memory.frontier_le_clientState _ _)
    | exact ((h.of_frontier_le (Memory.frontier_le_clientState _ _)).of_frontier_le
        (Memory.frontier_le_clientState _ _)).of_frontier_le (Memory.frontier_le_clientState _ _)
    | omega

/-- Read-only (`∅`-frame, `cost ≤ 42 * icx.nodeChunks + 16`) `Memory.FramedTriple` specification of
`cubbyBinSatGenProg` refining `BallsToSlots.KickTree.Params.binSaturated`. -/
theorem framedTriple_cubbyBinSatGen {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} (hpre : IntraCubbyPre w icx s) (hfr_rep : FRTablesRep icx.frp s.mem)
    {arr : ℕ → MiniArray ℕ icx.coDepthG} (hco_vba : VarBitArrayRep icx.coVBA arr s.mem)
    (hlvl_rep : LevelTabsRep icx.ltp k s.mem) {fc : ℕ} (hfc : fc < icx.numCubbies)
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (htree_valid : (extractFreeTree icx.ftp s.mem fc).Valid)
    (htree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      (extractFreeTree icx.ftp s.mem fc).isFree r.val = (st.assignment.occupant r).isNone)
    (hco_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
      (arr (gIdx / icx.coDepthG)).read
        ⟨gIdx % icx.coDepthG, Nat.mod_lt _ hpre.env.coDepthG_pos⟩ = coDepthOf st r)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    (d_lvl : Fin ((BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth + 1)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    Memory.FramedTriple w s
      (cubbyBinSatGenProg ⟨⟨icx, fc, (P.preferredSlot hx).val⟩, d_lvl.val⟩)
      (42 * icx.nodeChunks + 16) ∅ fun res t =>
        t = s ∧ res = if P.binSaturated st hx d_lvl then 1 else 0 := by
  obtain ⟨hEq, _, hell, _, _⟩ := intraCubbyPre_arith_bounds hpre
  subst hEq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  let hrel : CubbyTreeRel icx.frp.w icx k s arr fc st :=
    ⟨hpre, hfr_rep, hco_vba, hlvl_rep, hfc, htree_valid, htree_occ, hco_entries⟩
  unfold cubbyBinSatGenProg icxReadOptBinSizeGenProg icxReadDepthGenProg
  dsimp only [IntraCubbyCtx.ltp]
  refine ft_readOnly_call (c₂ := 42 * icx.nodeChunks + 14) (by omega)
    (framedTriple_readCubbyOptBinSizeGen hpre.env.ltpEnv hlvl_rep hpre.haL d_lvl)
    (ft_readOnly_call (c₂ := 14) (by omega) (framedTriple_cubbyFindKickFreeSub hrel hx d_lvl) ?_)
  unfold BallsToSlots.KickTree.Params.binSaturated
  cases hff_eq : P.findFree st hx d_lvl with
  | some _ =>
    exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
  | none =>
    by_cases hd0 : d_lvl.val = 0
    · simp only [Option.map_none, hd0, ↓reduceIte, findKick_zero_eq_none st hx hd0,
        Option.isNone_none, Bool.and_self]
      exact (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
    · have hD_lt_e := cubbyDepth_lt_ell (by omega : 0 < icx.ell) k
      simp only [Option.map_none, hd0, ↓reduceIte, pure_bind]
      refine ft_readOnly_call (c₂ := 12) (by omega)
        (framedTriple_readCubbyDepthGen hpre.env.ltpEnv hlvl_rep hpre.haL) ?_
      simp only [Nat.lt_succ_iff.mp d_lvl.isLt, hD_lt_e, and_self, ↓reduceIte]
      refine ft_readOnly_call (c₂ := 0) le_rfl (framedTriple_cubbyFindCoDepthGen hrel hx d_lvl hd0)
        ?_
      have hfk : (Fin.find? fun r : Fin P.slotCount =>
          decide (P.InBin hx d_lvl r) && decide (P.depth + 1 - d_lvl.val ≤ coDepthOf st r)) =
          P.findKick st hx d_lvl := by
        unfold BallsToSlots.KickTree.Params.findKick
        refine congrArg Fin.find? (funext fun r => ?_)
        by_cases hin : P.InBin hx d_lvl r
        · cases h : st.assignment.occupant r with
          | none =>
            have hnone := Fin.find?_eq_none_iff.mp hff_eq r
            simp only [hin, decide_true, Bool.true_and, h, Option.isNone_none] at hnone
            cases hnone
          | some _ =>
            have hd_le := Nat.le_of_lt_succ d_lvl.isLt
            have hr_le := Nat.le_of_lt_succ (st.slotDepth r).isLt
            simp only [hin, decide_true, Bool.true_and, coDepthOf, h, Option.isSome_some,
              ↓reduceIte, decide_eq_decide, Fin.lt_def]
            dsimp only [P] at *
            omega
        · simp only [hin, decide_false, Bool.false_and]
      rw [hfk]
      cases P.findKick st hx d_lvl <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem greedyUnsatDepth_lt_succ_iff {P : BallsToSlots.KickTree.Params} {α : Type*}
    (st : BallsToSlots.KickTree.State P α) (hx : Fin (2 ^ P.hashBits))
    {i : ℕ} (hi : i < P.depth) :
    (P.greedyUnsatDepth st hx).val < i + 1 ↔
      (P.greedyUnsatDepth st hx).val < i ∨
        P.binSaturated st hx (⟨i, hi⟩ : Fin P.depth).succ = true := by
  unfold BallsToSlots.KickTree.Params.greedyUnsatDepth
  cases hf : Fin.find? (n := P.depth) fun d => P.binSaturated st hx d.succ with
  | none =>
    simp only [Fin.val_last, Fin.find?_eq_none_iff.mp hf ⟨i, hi⟩, Bool.false_eq_true, or_false,
      show ¬(P.depth < i + 1) by omega, show ¬(P.depth < i) by omega]
  | some d₀ =>
    have hm := Fin.mem_find?_iff.mp (Option.mem_def.mpr hf)
    simp only [Fin.val_castSucc]
    refine ⟨fun hlt => (lt_or_ge d₀.val i).elim Or.inl fun hge =>
        Or.inr ((Fin.ext (by omega : d₀.val = i) : d₀ = ⟨i, hi⟩) ▸ hm.1),
      fun h => h.elim (fun hlt => by omega) fun hsat =>
        Nat.lt_succ_of_le (Fin.le_def.mp (not_lt.mp fun hgt => hm.2 ⟨i, hi⟩ hgt hsat))⟩

private def greedyDepthStepGenProg (d : (CubbyQueryInput × ℕ) × (ℕ × ℕ)) :
    Memory.Prog (ℕ × ℕ) := do
  let ((q, D), (i, best)) := d
  let _ ← Memory.read q.icx.frp.base
  if i < D then
    let i1 ← pure (i + 1)
    let sat ← cubbyBinSatGenProg ⟨q, i1⟩
    let nextBest ← pure (if best = D then if sat = 1 then i else D else best)
    pure (i + 1, nextBest)
  else
    pure (i, best)

private theorem one_le_memoryCost_greedyDepthStep (d : (CubbyQueryInput × ℕ) × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (greedyDepthStepGenProg d) s :=
  one_le_memoryCost_liftBind _ _ s

private theorem intraCubbyPre_base_lt_and_fits {w : ℕ} {icx : IntraCubbyCtx} {s : Memory.State}
    (hpre : IntraCubbyPre w icx s) :
    icx.frp.base < s.frontier ∧ icx.frp.base < 2 ^ w := by
  have hEq : icx.frp.w = w := hpre.env.ltpEnv.w_eq
  have hfl : Fits w (icx.frp.base + (icx.frp.offPop + icx.regWords) +
    packedWords (icx.ell + 2) icx.ell w) := hpre.env.ltpEnv.fits_lvl
  subst hEq
  have hpop := hpre.frpValid.pop_in_bounds
  have hpw : 2 ≤ packedWords icx.frp.powB icx.frp.b icx.frp.w := by
    unfold packedWords
    exact Nat.le_add_left 2 _
  unfold Fits at hfl
  exact ⟨by omega, by omega⟩

private theorem realizesBounded_greedyDepthStepGen :
    RealizesBounded .exact greedyDepthStepGenProg
      (appendWords (appendWords cubbyQueryInputWords wordWords) (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((q, D), _) s => IntraCubbyPre w q.icx s ∧ D < q.icx.ell) (fun _ _ => 0) := by
  unfold greedyDepthStepGenProg
  realize [realizesBounded_cubbyBinSatGen]
  all_goals
    rcases d with ⟨⟨q, D⟩, ⟨i, best⟩⟩
    dsimp only at *
    obtain ⟨hpre, hD⟩ := h
    obtain ⟨hEq, hw, hell, h8e, h4b⟩ := intraCubbyPre_arith_bounds hpre
    subst hEq
    have ⟨hbase_lt, hbase_w⟩ := intraCubbyPre_base_lt_and_fits hpre
    have hi_fit : Fits q.icx.frp.w i := hwords 19
    have hbest_fit : Fits q.icx.frp.w best := hwords 20
    have hw_pow := @Nat.lt_two_pow_self q.icx.frp.w
    unfold Fits at *
  all_goals first
    | omega

private def greedyDepthIterGenProg :
    ((CubbyQueryInput × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((env, st), fuel) => iterate greedyDepthStepGenProg env fuel st

private theorem realizesBounded_greedyDepthIterGen :
    RealizesBounded .exact greedyDepthIterGenProg
      ((((appendWords cubbyQueryInputWords wordWords).prodMap
        (WordEncoding.encode (α := ℕ × ℕ))).trans
          (Fin.appendEquiv 19 2).toEmbedding).prodMap
        (Equiv.funUnique (Fin 1) ℕ).symm.toEmbedding |>.trans
          (Fin.appendEquiv (19 + 2) 1).toEmbedding)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((env, st), fuel) s =>
        iterationSafe greedyDepthStepGenProg
          (fun w' ((q, D), _) s' => IntraCubbyPre w' q.icx s' ∧ D < q.icx.ell) w env fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ (appendWords cubbyQueryInputWords wordWords)
    (WordEncoding.encode (α := ℕ × ℕ)) realizesBounded_greedyDepthStepGen
    one_le_memoryCost_greedyDepthStep

private theorem greedyDepthStep_framedTriple {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits))
    {i : ℕ} (hi : i < (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).depth)
    {best : ℕ} :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let pred : Fin P.depth → Bool := fun d_fin => P.binSaturated st hx d_fin.succ
    let q : CubbyQueryInput := ⟨icx, fc, (P.preferredSlot hx).val⟩
    Memory.FramedTriple w s (greedyDepthStepGenProg ((q, P.depth), (i, best)))
      (42 * icx.nodeChunks + 17) ∅ fun st' t => t = s ∧ st'.1 = i + 1 ∧
        st'.2 = if best = P.depth then (if pred ⟨i, hi⟩ then i else P.depth) else best := by
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  simp only [greedyDepthStepGenProg, pure_bind, hi, ↓reduceIte]
  refine (Memory.FramedTriple.read_bind (intraCubbyPre_base_lt_and_fits hrel.pre).1
    (c := 42 * icx.nodeChunks + 16) ?_).mono (by omega) fun _ _ h => h
  refine ft_readOnly_call (c₂ := 0) le_rfl (framedTriple_cubbyBinSatGen hrel.pre hrel.frp_rep
    hrel.co_vba hrel.lvl_rep hrel.fc_lt hrel.tree_valid hrel.tree_occ hrel.co_entries
    hx (⟨i, hi⟩ : Fin P.depth).succ) ?_
  by_cases hsat : (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).binSaturated st hx (⟨i, hi⟩ : Fin P.depth).succ = true <;>
    simp only [hsat, ↓reduceIte] <;> exact Memory.FramedTriple.pure ⟨rfl, rfl, rfl⟩

private theorem greedyDepthIter_framedTriple {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} {arr : ℕ → MiniArray ℕ icx.coDepthG} {fc : ℕ}
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (hrel : CubbyTreeRel w icx k s arr fc st)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    let env : CubbyQueryInput × ℕ := (⟨icx, fc, (P.preferredSlot hx).val⟩, P.depth)
    iterationSafe greedyDepthStepGenProg
        (fun w' ((q, D), _) s' => IntraCubbyPre w' q.icx s' ∧ D < q.icx.ell)
        w env P.depth (0, P.depth) s ∧
      Memory.FramedTriple w s (greedyDepthIterGenProg ((env, (0, P.depth)), P.depth))
        ((42 * icx.nodeChunks + 17) * P.depth) ∅ fun out t =>
          t = s ∧ out.2 = (P.greedyUnsatDepth st hx).val := by
  intro P env
  have hell : 65 ≤ icx.ell := hrel.pre.env.ltpEnv.ell_ge
  let ans := (P.greedyUnsatDepth st hx).val
  refine Memory.FramedTriple.iterate
    (fun i st_it t => t = s ∧ st_it.1 = i ∧ st_it.2 = if ans < i then ans else P.depth)
    ⟨rfl, rfl, rfl⟩ (fun i hi ⟨iSt, best⟩ t ⟨ht_s, hst1, hst2⟩ _ => ?_)
    (fun _ t ⟨ht_s, _, hst2⟩ _ => ⟨ht_s, hst2.trans (by
      have hle := Nat.lt_succ_iff.mp (P.greedyUnsatDepth st hx).isLt
      split_ifs <;> first | rfl | exact (le_antisymm hle (Nat.not_lt.mp (by assumption))).symm)⟩)
  dsimp only at hst1 hst2
  subst t
  subst iSt
  refine ⟨⟨hrel.pre, cubbyDepth_lt_ell (by omega) k⟩,
    (greedyDepthStep_framedTriple hrel hx hi).mono le_rfl fun _ _ ⟨ht', h1, h2⟩ => ⟨ht', h1, ?_⟩⟩
  rw [h2, hst2]
  have hiff := greedyUnsatDepth_lt_succ_iff st hx hi
  change (if (if ans < i then ans else P.depth) = P.depth then
      if P.binSaturated st hx (⟨i, hi⟩ : Fin P.depth).succ = true then i else P.depth
    else if ans < i then ans else P.depth) = if ans < i + 1 then ans else P.depth
  by_cases hlt : ans < i
  · simp only [hlt, (by omega : ans < i + 1), ↓reduceIte]
    split_ifs <;> first | rfl | omega
  · by_cases hsat : P.binSaturated st hx (⟨i, hi⟩ : Fin P.depth).succ = true
    · have hlt1 : ans < i + 1 := hiff.mpr (Or.inr hsat)
      simp only [hlt, hsat, hlt1, ↓reduceIte]
      omega
    · have hnlt1 : ¬(ans < i + 1) := mt hiff.mp fun h => h.elim hlt hsat
      simp only [hlt, hsat, hnlt1, Bool.false_eq_true, ↓reduceIte]

/-- Width-free `O(1 + nodeChunks * P.depth)` deterministic Word-RAM subroutine computing
`(P.greedyUnsatDepth st hx).val` inside cubby `q.fc` (`k = 1` admits `P.depth = 0`, where
`readCubbyDepthGenProg` still incurs `2` memory charges). -/
def cubbyGreedyDepthGenProg (q : CubbyQueryInput) : Memory.Prog ℕ := do
  let offL ← pure (q.icx.frp.offPop + q.icx.regWords)
  let ltp : LevelTabsParams := ⟨q.icx.frp, offL, q.icx.ell⟩
  let D ← readCubbyDepthGenProg ltp
  if D < q.icx.ell then
    let c0 ← pure 0
    let out ← greedyDepthIterGenProg (((q, D), (c0, D)), D)
    pure out.2
  else
    pure 0

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`cubbyGreedyDepthGenProg`. -/
theorem realizesBounded_cubbyGreedyDepthGen :
    RealizesBounded .exact cubbyGreedyDepthGenProg cubbyQueryInputWords
      (WordEncoding.encode (α := ℕ))
      (fun w q s => IntraCubbyPre w q.icx s) (fun _ _ => 0) := by
  unfold cubbyGreedyDepthGenProg
  realize [realizesBounded_readCubbyDepthGen, realizesBounded_greedyDepthIterGen]
  all_goals
    obtain ⟨hEq, hw, _, h8e, h4b⟩ := intraCubbyPre_arith_bounds h
    subst hEq
    have hfitL := h.env.ltpEnv.fits_lvl
    have hw_pow := @Nat.lt_two_pow_self d.icx.frp.w
    dsimp only [IntraCubbyCtx.ltp] at hfitL
    unfold Fits at *
  all_goals first
    | exact h.env.ltpEnv
    | (have hD : (Memory.spec 0).clientResult s
          (readCubbyDepthGenProg ⟨d.icx.frp, d.icx.frp.offPop + d.icx.regWords, d.icx.ell⟩) <
          d.icx.ell := by assumption
       exact iterationSafe_of_invariant (fun _ _ t => s.frontier ≤ t.frontier)
         (Memory.frontier_le_clientState _ _)
         fun _ _ _ _ hle => ⟨⟨h.of_frontier_le hle, hD⟩,
           hle.trans (Memory.frontier_le_clientState _ _)⟩)
    | omega

/-- Read-only (`∅`-frame, `cost ≤ (42 * icx.nodeChunks + 17) * P.depth + 2`) `Memory.FramedTriple`
spec of `cubbyGreedyDepthGenProg` refining `BallsToSlots.KickTree.Params.greedyUnsatDepth`. -/
theorem framedTriple_cubbyGreedyDepthGen {α : Type*} {w : ℕ} {icx : IntraCubbyCtx} {k : ℕ}
    {s : Memory.State} (hpre : IntraCubbyPre w icx s) (hfr_rep : FRTablesRep icx.frp s.mem)
    {arr : ℕ → MiniArray ℕ icx.coDepthG} (hco_vba : VarBitArrayRep icx.coVBA arr s.mem)
    (hlvl_rep : LevelTabsRep icx.ltp k s.mem) {fc : ℕ} (hfc : fc < icx.numCubbies)
    {st : BallsToSlots.KickTree.State
      (BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)) α}
    (htree_valid : (extractFreeTree icx.ftp s.mem fc).Valid)
    (htree_occ : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      (extractFreeTree icx.ftp s.mem fc).isFree r.val = (st.assignment.occupant r).isNone)
    (hco_entries : ∀ r : Fin (BallsToSlots.KickTree.standardParams (6 * icx.ell)
        (cubbyKickDepth k)).slotCount,
      let gIdx := fc * 2 ^ (6 * icx.ell) + r.val
      (arr (gIdx / icx.coDepthG)).read
        ⟨gIdx % icx.coDepthG, Nat.mod_lt _ hpre.env.coDepthG_pos⟩ = coDepthOf st r)
    (hx : Fin (2 ^ (BallsToSlots.KickTree.standardParams (6 * icx.ell)
      (cubbyKickDepth k)).hashBits)) :
    let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
    Memory.FramedTriple w s (cubbyGreedyDepthGenProg ⟨icx, fc, (P.preferredSlot hx).val⟩)
      ((42 * icx.nodeChunks + 17) * P.depth + 2) ∅ fun res t =>
        t = s ∧ res = (P.greedyUnsatDepth st hx).val := by
  obtain ⟨hEq, _, hell, _, _⟩ := intraCubbyPre_arith_bounds hpre
  subst hEq
  let P := BallsToSlots.KickTree.standardParams (6 * icx.ell) (cubbyKickDepth k)
  simp only [cubbyGreedyDepthGenProg, pure_bind]
  refine ft_readOnly_call (c₂ := (42 * icx.nodeChunks + 17) * P.depth) (Nat.add_comm 2 _).le
    (framedTriple_readCubbyDepthGen hpre.env.ltpEnv hlvl_rep hpre.haL) ?_
  simp only [P, cubbyDepth_lt_ell (by omega : 0 < icx.ell) k, ↓reduceIte]
  exact Memory.FramedTriple.bind_same (c₂ := 0) ((greedyDepthIter_framedTriple ⟨hpre, hfr_rep,
    hco_vba, hlvl_rep, hfc, htree_valid, htree_occ, hco_entries⟩ hx).2.mono le_rfl
    fun _ _ ⟨ht, hout⟩ => ht ▸ Memory.FramedTriple.pure ⟨rfl, hout⟩)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
