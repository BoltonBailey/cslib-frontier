/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Schedule
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intermediate Word-RAM Bitstream and Word-Footprint Bounds (`infoBits + O(R)`)

Intermediate arithmetic layout-accounting step toward `#5349`
([LiLiangYuZhou2024], `arXiv:2310.20536v1`, Section 5), combining the pre-forest bitstream
prefix (`Layout.Bounds`) and level-1 root storage forest (`RootStorage.Base`) with inner-node
payload arrays and leaf spillover slot arrays across `ValidRegime`. Note that `layoutTotalBits`
and `totalSpaceWords` bound the arithmetic bit and word totals of the offset schedule and are not
yet connected to an operational Word-RAM dictionary state or program, nor to `ScratchSafeAt`,
`RootForestEnvValid`, or inner-payload / leaf-slot containment:

1. **Full-bitstream layout offsets**: defines `scratchWords`, `clmulWords`,
   `cumPayloadQuotBitsOf`, `cumPayloadSlotsOf`, `payloadBaseOffOf`, `leafSlotsBaseOffOf`,
   `layoutTotalBits`, `totalSpaceWords`, and `layoutSpaceConst`.
2. **Bit and word-footprint conservation (`infoBits U V n + O(R)`)**: proves
   `layoutTotalBits_le_infoBits_add` (`layoutTotalBits h ≤ infoBits U V n + layoutSpaceConst * R`)
   and `totalSpaceWords_le`
   (`totalSpaceWords h w ≤ (infoBits U V n + (layoutSpaceConst + 8) * R + w - 1) / w + 8`,
   interpretable as `log₂ C(U, n) + n log₂ V + O(R)` bits plus `O(1)` words for `0 < w`).
3. **Word-fit bounds (for `U ≤ 2 ^ w`, `V ≤ 2 ^ w`, no extra lower bound on `w`)**: proves
   `validRegime_eight_mul_n_mul_w_lt_two_pow` (from `U ≤ 2 ^ w`) and
   `fits_layoutTotalBits_and_space` (`layoutTotalBits h < 4 * n * w`, `Fits w (layoutTotalBits h)`,
   and `totalSpaceWords h w < 8 * n * w` whenever `U ≤ 2 ^ w` and `V ≤ 2 ^ w`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.scratchWords`,
  `clmulWords`, `cumPayloadQuotBitsOf`, `cumPayloadSlotsOf`, `payloadBaseOffOf`,
  `leafSlotsBaseOffOf`, `layoutTotalBits`, `totalSpaceWords`, `layoutSpaceConst`: word-footprint
  and full-bitstream offset schedule.

## Main results

* `layoutTotalBits_le_infoBits_add`, `totalSpaceWords_le`: intermediate bit- and word-footprint
  bounds of `infoBits U V n + O(R)` bits plus `O(1)` words across `ValidRegime` (`0 < w` for word
  counts).
* `validRegime_eight_mul_n_mul_w_lt_two_pow`, `fits_layoutTotalBits_and_space`: arithmetic
  Word-RAM `w`-fit and `< 8 * n * w` word-count bounds for `layoutTotalBits` and
  `totalSpaceWords` whenever `U ≤ 2 ^ w` (and `V ≤ 2 ^ w` for `fits_layoutTotalBits_and_space`),
  with no extra lower bound on `w`.
* `forestBitOff_lt_layoutTotalBits`: strict containment `forestBitOffOf (canonicalSchedule h) <
  layoutTotalBits h`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

/-! ## Section 1: Scratch, `clmul`, and Full-Bitstream Offsets -/

/-- Scratch word count at `base` reserved for all trinomial polynomial-evaluation limb buffers. -/
@[expose] def scratchWords (P : TreeSchedule) (w : ℕ) : ℕ :=
  packedWords (18 * Nat.clog 2 (max P.paddedUniv 2) + 18) 1 w

/-- Word count of the Four-Russians carryless-multiplication table at `base + scratchWords P w`. -/
@[expose] def clmulWords (P : TreeSchedule) (w : ℕ) : ℕ :=
  packedWords (2 ^ (2 * clmulChunkBits P.cap)) (2 * clmulChunkBits P.cap) w

/-- Cumulative inner-table quotient bits across levels `2 ≤ j < min ℓ P.depth`. -/
@[expose] def cumPayloadQuotBitsOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ,
    if 2 ≤ j ∧ j < P.depth then P.numNodes j * P.tableCap j * Nat.clog 2 (P.quotUniv j) else 0

/-- Cumulative inner-table payload slot count across levels `2 ≤ j < min ℓ P.depth`. -/
@[expose] def cumPayloadSlotsOf (P : TreeSchedule) (ℓ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ,
    if 2 ≤ j ∧ j < P.depth then P.numNodes j * P.tableCap j else 0

/-- Starting bit offset of the inner-node `(quot, val)` payload region (`2 ≤ ℓ < depth`). -/
@[expose] def payloadBaseOffOf {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : ℕ :=
  let P := canonicalSchedule h
  let fbo := forestBitOffOf P
  fbo + rootForestBits (canonicalRootForestEnv h 0 0 fbo)

/-- Starting bit offset of the `N_depth` leaf spillover slot arrays (`n_leaf * mSp` bits per leaf).
-/
@[expose] def leafSlotsBaseOffOf {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : ℕ :=
  let P := canonicalSchedule h
  payloadBaseOffOf h +
    cumPayloadQuotBitsOf P P.depth +
    cumPayloadSlotsOf P P.depth * Nat.clog 2 P.valBound

/-- Total bit length of the unified bitstream (including a `+ 1` trailing guard bit). -/
@[expose] def layoutTotalBits {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : ℕ :=
  let P := canonicalSchedule h
  let mSp := Spillover.memBits (leafX P) (leafN P)
  leafSlotsBaseOffOf h + P.numNodes P.depth * (leafN P * mSp) + 1

/-- `forestBitOffOf` sits strictly below `layoutTotalBits h`. -/
theorem forestBitOff_lt_layoutTotalBits {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    forestBitOffOf (canonicalSchedule h) < layoutTotalBits h := by
  dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf]
  omega

/-- Total Word-RAM word footprint
`scratchWords P w + clmulWords P w + packedWords (layoutTotalBits h) 1 w`. -/
@[expose] def totalSpaceWords {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ) : ℕ :=
  let P := canonicalSchedule h
  scratchWords P w + clmulWords P w + packedWords (layoutTotalBits h) 1 w

/-- Explicit universal constant `O(1)` in
`layoutTotalBits h ≤ infoBits U V n + layoutSpaceConst * R`. -/
@[expose] def layoutSpaceConst : ℕ := 1800000

/-! ## Section 2: Bitstream and Word-Footprint Bounds (`infoBits + O(R)`) -/

private theorem inner_payload_le_allInnerTablesBits (P : TreeSchedule) :
    cumPayloadQuotBitsOf P P.depth + cumPayloadSlotsOf P P.depth * Nat.clog 2 P.valBound ≤
      P.allInnerTablesBits := by
  dsimp only [cumPayloadQuotBitsOf, cumPayloadSlotsOf, TreeSchedule.allInnerTablesBits]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_subset
    (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
    (fun x _ hx => by
      have hc : ¬(2 ≤ x ∧ x < P.depth) := fun h => hx (Finset.mem_Ico.mpr h)
      rw [ite_eq_right hc, ite_eq_right hc, Nat.zero_mul, Nat.add_zero])]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  obtain ⟨h2, hlt⟩ := Finset.mem_Ico.mp hℓ
  rw [ite_eq_left ⟨h2, hlt⟩, ite_eq_left ⟨h2, hlt⟩]
  have hmul : P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound =
      P.numNodes ℓ * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) := by
    ring
  rw [hmul]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

private theorem split_leaves_bits_le (P : TreeSchedule) :
    let mSp := Spillover.memBits (leafX P) (leafN P)
    P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P + leafN P * mSp) ≤
      P.allLeavesBits + 3 * P.numNodes P.depth := by
  intro mSp
  have hcu_pos : 1 ≤ leafChooseUn P :=
    Nat.choose_pos (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).2
  have h1 : leafSubBitsOf P ≤ Nat.clog 2 (leafChooseUn P) + 1 := Nat.clog_succ_le 2 _
  have hsp : leafSpillHdrBitsOf P ≤ Nat.clog 2 ((leafSpillRadix P) ^ (leafN P)) + 1 := by
    dsimp only [leafSpillHdrBitsOf]
    omega
  have hK_pos : 1 ≤ leafSpillRadix P :=
    Spillover.spillUniv_pos (Nat.mul_pos (P.quotUniv_pos P.depth) P.val_pos) _
  have h2 : Nat.clog 2 (leafChooseUn P) + Nat.clog 2 ((leafSpillRadix P) ^ (leafN P)) ≤
      Minimap.headerBits (leafU P) (leafN P) (leafX P) (leafN P) + 1 := by
    dsimp only [Minimap.headerBits, Minimap.headerUniv, leafChooseUn, leafSpillRadix]
    exact Nat.add_clog_le_clog_mul_add_one 2 _ _ hcu_pos (Nat.one_le_pow _ _ hK_pos)
  have hper : leafSubBitsOf P + leafSpillHdrBitsOf P + leafN P * mSp ≤
      Minimap.bitWidth (leafU P) (leafN P) (leafX P) + 3 := by
    dsimp only [Minimap.bitWidth, leafU, leafN, leafX, mSp] at h1 hsp h2 ⊢
    omega
  calc P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P + leafN P * mSp)
      ≤ P.numNodes P.depth * (Minimap.bitWidth (leafU P) (leafN P) (leafX P) + 3) :=
        Nat.mul_le_mul_left _ hper
    _ = P.allLeavesBits + 3 * P.numNodes P.depth := by
        dsimp only [TreeSchedule.allLeavesBits, leafU, leafN, leafX]
        ring

/-- **Unified Bitstream Space Bound**: `layoutTotalBits h ≤ infoBits U V n + layoutSpaceConst * R`
uniformly across all `ValidRegime` and all `1 ≤ V`. -/
theorem layoutTotalBits_le_infoBits_add {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    layoutTotalBits h ≤ infoBits U V n + layoutSpaceConst * R := by
  obtain ⟨hleaf_le, hfbo_slack, _⟩ := forestBitOff_slack_and_lt h
  have hroot_le : rootForestBits (canonicalRootForestEnv h 0 0
      (forestBitOffOf (canonicalSchedule h))) ≤
      (canonicalSchedule h).allRootTablesBits + 52000 * R :=
    rootForestBits_le_allRootTablesBits_add (w := 0) (streamBase := 0)
      (forestBitOff := forestBitOffOf (canonicalSchedule h)) h
  have hinner_le := inner_payload_le_allInnerTablesBits (canonicalSchedule h)
  have hleaves_le := split_leaves_bits_le (canonicalSchedule h)
  have h3Nk_R : 3 * (canonicalSchedule h).numNodes (canonicalSchedule h).depth ≤ 18 * R := by
    have hld := leaf_and_deficit_slack_le h
    have h3r : (3 * (canonicalSchedule h).numNodes (canonicalSchedule h).depth) *
        redundancyRatio n R ≤ 9 * n := by
      rw [Nat.add_mul] at hld
      omega
    have hRe := le_two_mul_effRedundancy_of_mul_ratio_le h.redundancy_pos
      h.one_le_redundancyRatio h3r
    have hRe_R := effRedundancy_le n R
    omega
  have htot_tree := totalTreeBits_le_infoBits_add h
  dsimp only [spaceConst] at htot_tree
  have hR1 : 1 ≤ R := h.redundancy_pos
  dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf, layoutSpaceConst]
  dsimp only [TreeSchedule.totalTreeBits] at htot_tree
  generalize rootForestBits (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h))) =
    rfBits at hroot_le ⊢
  generalize canonicalSchedule h = P at *
  set mSp := Spillover.memBits (leafX P) (leafN P)
  have hrecomb :
      forestBitOffOf P + P.numNodes P.depth * (leafN P * mSp) =
        (forestBitOffOf P - P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P)) +
          P.numNodes P.depth * (leafSubBitsOf P + leafSpillHdrBitsOf P + leafN P * mSp) := by
    have hmul := Nat.mul_add (P.numNodes P.depth) (leafSubBitsOf P + leafSpillHdrBitsOf P)
      (leafN P * mSp)
    rw [hmul, ← Nat.add_assoc, Nat.sub_add_cancel hleaf_le]
  omega

/-- **Word-RAM Word-Footprint Accounting Bound**: `totalSpaceWords h w` is at most
`(infoBits U V n + (layoutSpaceConst + 8) * R + w - 1) / w + 8` words (interpretable as
`log₂ C(U, n) + n log₂ V + O(R)` bits plus `O(1)` words for `0 < w`; at `w = 0`, Lean's
`x / 0 = 0` convention reduces the inequality to `6 ≤ 8`). This is an intermediate arithmetic
accounting bound toward `#5349` and is not yet tied to an operational Word-RAM dictionary state or
program. -/
theorem totalSpaceWords_le {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    totalSpaceWords h w ≤
      (infoBits U V n + (layoutSpaceConst + 8) * R + w - 1) / w + 8 := by
  set P := canonicalSchedule h
  set L := Nat.log 2 n
  set q := Nat.log 2 (max P.cap 2) / 3
  set b := clmulChunkBits P.cap
  set C := Nat.clog 2 (max P.paddedUniv 2)
  have hn2 := h.two_le_n
  have hp := h.mul_param_le_log le_rfl
  have hq_eq : q = L / 3 := by
    dsimp only [q]
    rw [canonicalSchedule_cap, max_eq_left hn2]
  have hq2 : 2 ≤ q := by omega
  have hb_le_q : b ≤ q := by
    have hle := clmulChunkBits_le P.cap
    change b ≤ max 1 q at hle
    rwa [max_eq_right (by omega : 1 ≤ q)] at hle
  have hL_le_C : L ≤ C := by
    have h2n := h.two_mul_n_le_univ
    have hpad := P.univ_le_padded
    rw [canonicalSchedule_univ h, canonicalSchedule_cap h] at hpad
    have hn_pad : n ≤ max P.paddedUniv 2 := by
      dsimp only [TreeSchedule.paddedUniv, TreeSchedule.branchFactor]
      omega
    exact (Nat.log_mono_right hn_pad).trans (Nat.log_le_clog 2 _)
  have hbits_le_shared : (18 * C + 18) + 2 ^ (2 * b) * (2 * b) ≤ P.sharedTablesBits := by
    have hpow6 : 6 ≤ 2 ^ (2 * q) :=
      (by decide : 6 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hscr_le : 18 * C + 18 ≤ 2 ^ (2 * q) * (3 * C + 3) := by
      calc 18 * C + 18 = 6 * (3 * C + 3) := by ring
        _ ≤ 2 ^ (2 * q) * (3 * C + 3) := Nat.mul_le_mul_right _ hpow6
    have hclm_le : 2 ^ (2 * b) * (2 * b) ≤ 2 ^ (2 * q) * (3 * C + 3) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (by omega)) (by omega)
    have hsum : (18 * C + 18) + 2 ^ (2 * b) * (2 * b) ≤ 2 ^ (2 * q) * (6 * C + 6) := by
      calc (18 * C + 18) + 2 ^ (2 * b) * (2 * b)
          ≤ 2 ^ (2 * q) * (3 * C + 3) + 2 ^ (2 * q) * (3 * C + 3) := Nat.add_le_add hscr_le hclm_le
        _ = 2 ^ (2 * q) * (6 * C + 6) := by ring
    dsimp only [TreeSchedule.sharedTablesBits]
    dsimp only [q, C] at hsum
    omega
  have hsh_R : P.sharedTablesBits ≤ 8 * R := by
    have hsh_Re := le_two_mul_effRedundancy_of_mul_ratio_le h.redundancy_pos
      h.one_le_redundancyRatio (sharedTables_slack_le h)
    have hRe := effRedundancy_le n R
    dsimp only [P]
    omega
  have hlay := layoutTotalBits_le_infoBits_add h
  dsimp only [totalSpaceWords, scratchWords, clmulWords]
  have h12 := packedWords_add_le (18 * C + 18) 1 (2 ^ (2 * b)) (2 * b) w
  have h123 := (Nat.add_le_add_right h12 _).trans
    (div_add_packedWords_le _ 5 (layoutTotalBits h) 1 w)
  have hnum_le :
      (18 * C + 18) * 1 + 2 ^ (2 * b) * (2 * b) + layoutTotalBits h * 1 + w - 1 ≤
        infoBits U V n + (layoutSpaceConst + 8) * R + w - 1 := by
    have hexp : (layoutSpaceConst + 8) * R = layoutSpaceConst * R + 8 * R := by ring
    rw [hexp]
    omega
  exact h123.trans (Nat.add_le_add_right (Nat.div_le_div_right hnum_le) 8)

/-! ## Section 3: Word-Fit Endpoint -/

/-- Across `ValidRegime`, `U ≤ 2 ^ w` implies `8 * n * w < 2 ^ w` with no extra lower bound on
`w`. -/
theorem validRegime_eight_mul_n_mul_w_lt_two_pow {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : U ≤ 2 ^ w) :
    8 * n * w < 2 ^ w := by
  set L := Nat.log 2 n
  have hL4 : 4 ≤ L := h.four_le_log
  have hn2 := h.two_le_n
  by_cases hw : w ≤ 2 * L ^ 10
  · have hpoly := validRegime_poly_mul_n_le_univ h
    have hpos : 0 < n * L ^ 10 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have h1 : 8 * n * w ≤ 16 * (n * L ^ 10) := by
      calc 8 * n * w ≤ 8 * n * (2 * L ^ 10) := Nat.mul_le_mul_left _ hw
        _ = 16 * (n * L ^ 10) := by ring
    have hle : 8 * n * w < 16 * (p_max + 2) * n * L ^ 10 :=
      (h1.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : 16 < 16 * (p_max + 2)) hpos)).trans_eq
        (by ring)
    exact (hle.trans_le hpoly).trans_le hfitU
  · push Not at hw
    set k := w / 2
    have hL10_ge : 4 ^ 10 ≤ L ^ 10 := Nat.pow_le_pow_left hL4 10
    have hwk_ge : L + 4 ≤ w - k := by
      have h9 : 4 ^ 9 ≤ L ^ 9 := Nat.pow_le_pow_left hL4 9
      have hL_lt : L + 4 ≤ L ^ 10 := by
        have : 4 ^ 9 * L ≤ L ^ 10 := (Nat.mul_le_mul_right L h9).trans_eq (pow_succ L 9).symm
        omega
      omega
    have hn_lt : 8 * n < 2 ^ (w - k) := by
      have hn_pow : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
      calc 8 * n < 2 ^ 3 * 2 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hn_pow (by decide)
        _ = 2 ^ (L + 4) := (Nat.pow_add 2 3 (L + 1)).symm.trans (congrArg (2 ^ ·) (by omega))
        _ ≤ 2 ^ (w - k) := Nat.pow_le_pow_right Nat.two_pos hwk_ge
    have hw_lt : w < 2 ^ k := by
      have hsq : k ^ 2 ≤ 2 ^ k := Nat.sq_le_two_pow (by omega)
      have hw_k2 : w < k ^ 2 := by
        have hk4 : 4 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        rw [← sq] at hk4
        omega
      exact hw_k2.trans_le hsq
    calc 8 * n * w < 2 ^ (w - k) * 2 ^ k := Nat.mul_lt_mul'' hn_lt hw_lt
      _ = 2 ^ w := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.div_le_self w 2)]

/-- Arithmetic word-fit of `layoutTotalBits h` (`< 4 * n * w < 2 ^ w`, hence
`Fits w (layoutTotalBits h)`) and word-count bound `totalSpaceWords h w < 8 * n * w` (which
together with `validRegime_eight_mul_n_mul_w_lt_two_pow` yields `Fits w (totalSpaceWords h w)`)
across `ValidRegime` whenever `U ≤ 2 ^ w` and `V ≤ 2 ^ w`, with no extra lower bound on `w`. -/
theorem fits_layoutTotalBits_and_space {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) :
    layoutTotalBits h < 4 * n * w ∧
    Fits w (layoutTotalBits h) ∧
    totalSpaceWords h w < 8 * n * w := by
  have h8nw := validRegime_eight_mul_n_mul_w_lt_two_pow h hU
  have hn2 := h.two_le_n
  have hinfo_V : infoBits U V n ≤ 2 * n * w := by
    dsimp only [infoBits, Minimap.infoBits]
    have hU_pow : U.choose n ≤ 2 ^ (n * w) :=
      (U.choose_le_pow n).trans ((Nat.pow_le_pow_left hU n).trans_eq
        (by rw [← Nat.pow_mul, Nat.mul_comm]))
    have hV_pow : V ^ n ≤ 2 ^ (n * w) :=
      (Nat.pow_le_pow_left hV n).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm])
    refine Nat.clog_le_of_le_pow ?_
    calc U.choose n * V ^ n ≤ 2 ^ (n * w) * 2 ^ (n * w) := Nat.mul_le_mul hU_pow hV_pow
      _ = 2 ^ (2 * n * w) := (Nat.pow_add 2 (n * w) (n * w)).symm.trans (congrArg (2 ^ ·) (by ring))
  have hw_big : 2560000 * 4 < w := by
    have hp := h.mul_param_le_log le_rfl
    have hn_lt_2w : n < 2 ^ w := by
      have := h.two_mul_n_le_univ
      omega
    have hL_lt_w : Nat.log 2 n < w :=
      (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hn_lt_2w
    omega
  have hlay_le := layoutTotalBits_le_infoBits_add h
  have hsp_le := totalSpaceWords_le (w := w) h
  generalize layoutTotalBits h = ltb at hlay_le ⊢
  generalize totalSpaceWords h w = tsw at hsp_le ⊢
  generalize infoBits U V n = ib at hinfo_V hlay_le hsp_le
  have hconst_w : (layoutSpaceConst + 8) * R + 20 < n * w := by
    have h1 : layoutSpaceConst + 28 < 2560000 * 4 := by
      dsimp only [layoutSpaceConst]
      omega
    have hR_n : R ≤ n := h.redundancy_le
    nlinarith
  have hlt_4nw : ltb < 4 * n * w := by
    have hexp : (layoutSpaceConst + 8) * R = layoutSpaceConst * R + 8 * R := by ring
    rw [hexp] at hconst_w
    have : 1 ≤ n * w := Nat.mul_pos (by omega) (by omega)
    linarith
  have hfit_tb : Fits w ltb := lt_trans hlt_4nw (lt_of_le_of_lt (by linarith) h8nw)
  have hsp_lt : tsw < 8 * n * w := by
    have hnw1 : 20 ≤ n * w := by nlinarith
    have hnum_le : ib + (layoutSpaceConst + 8) * R + w - 1 ≤ 4 * n * w := by
      have hw_le : w ≤ n * w := Nat.le_mul_of_pos_left w (by omega)
      rw [Nat.mul_assoc 2 n w] at hinfo_V
      rw [Nat.mul_assoc 4 n w]
      generalize n * w = nw at *
      omega
    have hdiv_le : (ib + (layoutSpaceConst + 8) * R + w - 1) / w ≤ 4 * n * w :=
      (Nat.div_le_self _ _).trans hnum_le
    linarith
  exact ⟨hlt_4nw, hfit_tb, hsp_lt⟩

/-! ## Section 4: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧ V ≤ 2 ^ w ∧
      layoutTotalBits h ≤ infoBits U V n + layoutSpaceConst * R ∧
      totalSpaceWords h w ≤ (infoBits U V n + (layoutSpaceConst + 8) * R + w - 1) / w + 8 ∧
      layoutTotalBits h < 4 * n * w ∧
      Fits w (layoutTotalBits h) ∧
      totalSpaceWords h w < 8 * n * w := by
  let L := thresholdLogN 1 1
  let n := 2 ^ L
  let U := 2 ^ (2 * L)
  let w := 2 * L
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hn_pos : 0 < n := Nat.two_pow_pos L
  have hlog : Nat.log 2 n = L := Nat.log_pow Nat.one_lt_two L
  have hU_eq : n ^ (1 + 1) = U ^ 1 := by
    dsimp only [n, U]
    rw [pow_one, ← Nat.pow_mul, Nat.mul_comm L 2]
  have hR_low : n ^ 10 ≤ n ^ 10 * Nat.log 2 n := by
    rw [hlog]
    exact Nat.le_mul_of_pos_right _ (by omega)
  let h : ValidRegime U 2 n n 1 1 1 1 :=
    { p_min_pos := le_rfl
      q_min_pos := le_rfl
      q_max_pos := le_rfl
      val_pos := by decide
      n_ge_threshold := le_rfl
      univ_lower := hU_eq.le
      univ_upper := hU_eq.symm.le
      redundancy_pos := hn_pos
      redundancy_le := le_rfl
      redundancy_lower := hR_low }
  have hV_le : 2 ≤ 2 ^ w :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  obtain ⟨hlt1, hfit, hlt2⟩ := fits_layoutTotalBits_and_space h le_rfl hV_le
  exact ⟨U, 2, n, n, w, h, le_rfl, hV_le,
    layoutTotalBits_le_infoBits_add h, totalSpaceWords_le h, hlt1, hfit, hlt2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
end
