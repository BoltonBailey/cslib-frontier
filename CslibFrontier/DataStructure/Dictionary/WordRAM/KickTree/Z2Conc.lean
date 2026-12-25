/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Zone-2 Directory Concentration and Seed-Coordinate Isolation for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (pure mathematics only, without `Memory.Prog` compilation). Building atop
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers` on
`KickSeedPrefix c U n_max 32`, this module establishes:

1. **Zone-2 geometry & seed-coordinate isolation**: `z2CapKick`, `z2BucketBits`, `numZ2Buckets`,
   `z2SubBits`, `z2TableCells`, `z2HashOf`, `numZ2Buckets_mul_slabScale_sq_le`,
   `Function.update` invariance (`encodeKey_update_eq`, `z2BucketOf_update_eq`), and `GoodSeedAt`
   (`Seed` `GoodTop` tail bound `toOuterMeasure_not_goodSeedAt_le`).
2. **Zone-2 bucket load, cell-sum, and Zone-1 `z2CapKick` bounds**:
   `toOuterMeasure_z2BucketOverflow_le`, `toOuterMeasure_z2BucketOverflow_seed24_le`,
   `toOuterMeasure_z2BucketOverflow_of_inv24_le`, `toOuterMeasure_z2CubeSum_gt_le`,
   and `toOuterMeasure_sPrefMaxLoad_gt_le` (reusing `SeedConc`'s
   `cubbyLoad_le_three_of_conc` and `toOuterMeasure_cubbyLoad_gt_six_le`).

All theorems run natively on `KickSeedPrefix c U n_max 32` and hold for all key universes `U`
without any `n_max ≤ U` assumption.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.1).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelPerm
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset Fintype
open scoped BigOperators ENNReal

/-! ## Section 1: Zone-2 parameters and arithmetic bounds -/

/-- Per-bucket capacity in Zone 2. -/
@[expose] def z2CapKick (c n_max : ℕ) : ℕ :=
  4 * (SuccinctWhp.cEff c + 7) * (Nat.log 2 n_max / Dynamic.logLogFactor n_max + 4)

/-- Bit-width `Nat.log 2 n_max - 2 * Dynamic.logLogFactor n_max + 2` of a static Zone-2 bucket
index. -/
@[expose] def z2BucketBits (n_max : ℕ) : ℕ :=
  Nat.log 2 n_max - 2 * Dynamic.logLogFactor n_max + 2

/-- Number `2 ^ z2BucketBits n_max` of static Zone-2 directory buckets. -/
@[expose] def numZ2Buckets (n_max : ℕ) : ℕ :=
  2 ^ z2BucketBits n_max

/-- Intra-facility Zone-2 sub-bucket bit-width `10 * Dynamic.logLogFactor n_max + 2`. -/
@[expose] def z2SubBits (n_max : ℕ) : ℕ :=
  10 * Dynamic.logLogFactor n_max + 2

attribute [local wram_arith] z2BucketBits z2SubBits bktCapKick

/-- Static cell count `bktTableCells (bktCapKick n_max + 1)` per Zone-2 bucket table. -/
@[expose] def z2TableCells (n_max : ℕ) : ℕ :=
  bktTableCells (bktCapKick n_max + 1)

/-- Pure `Seed 24` salt `3` Zone-2 hash evaluation at `u : Fin U`. -/
@[expose] def z2HashOf (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) : ℕ :=
  evalSingleSeed c U n_max 24 θ 3 u.val (SuccinctWhp.bCharWhp n_max)

private theorem sq_le_two_pow_pred {n : ℕ} (hn : 7 ≤ n) : n ^ 2 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [Nat.add_sub_cancel, hpow]
    nlinarith

/-- Above `kickThreshold c`, `bktCapKick n_max ≤ z2CapKick c n_max`. -/
theorem bktCapKick_le_z2CapKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    bktCapKick n_max ≤ z2CapKick c n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have hsq := sq_le_two_pow_pred (n := Dynamic.logLogFactor n_max) (by omega)
  have hpow_lt : 2 ^ (Dynamic.logLogFactor n_max - 1) < Nat.clog 2 (max n_max 4) := by
    have : 65 ≤ Nat.clog 2 (Nat.clog 2 (max n_max 4)) := hell
    unfold Dynamic.logLogFactor
    nat_log
  have hcl_le : Nat.clog 2 (max n_max 4) ≤ Nat.log 2 n_max + 1 := by
    have := log_ge_of_kickThreshold hth
    have hn4 : 4 ≤ n_max := by nat_log
    rw [max_eq_left hn4]
    nat_log
  have hdiv : Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max / Dynamic.logLogFactor n_max :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  unfold bktCapKick z2CapKick
  nlinarith

/-- Above `kickThreshold c`, `z2CapKick c n_max ≤ (slabScale n_max) ^ 2`. -/
theorem z2CapKick_le_slabScale_sq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    z2CapKick c n_max ≤ (slabScale n_max) ^ 2 := by
  have hcEff := cEff_add_le_slabScale hth
  have hm_le := SuccinctWhp.log_le_scaleWhp n_max
  have hell := sixtyFive_le_logLogFactor hth
  have h1 : 4 * (SuccinctWhp.cEff c + 7) ≤ slabScale n_max := by omega
  have h2 : Nat.log 2 n_max / Dynamic.logLogFactor n_max + 4 ≤ slabScale n_max := by
    have hdiv : Nat.log 2 n_max / Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max / 65 :=
      Nat.div_le_div_left hell (by decide)
    omega
  exact (Nat.mul_le_mul h1 h2).trans_eq (sq _).symm

/-- Above `kickThreshold c`, `numZ2Buckets n_max ≤ 2 * n_max`. -/
theorem numZ2Buckets_le_two_mul {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    numZ2Buckets n_max ≤ 2 * n_max := by
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have h640 := bCharWhp_ge_mul_ell hth
  have hell := sixtyFive_le_logLogFactor hth
  have hbits : z2BucketBits n_max ≤ Nat.log 2 n_max := by wram_omega
  calc numZ2Buckets n_max ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos hbits
    _ ≤ n_max := Nat.pow_log_le_self 2 hn0
    _ ≤ 2 * n_max := by omega

/-- Above `kickThreshold c`, `SuccinctWhp.bWhp n_max + z2SubBits n_max = z2BucketBits n_max`. -/
theorem facBits_add_z2SubBits_eq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.bWhp n_max + z2SubBits n_max = z2BucketBits n_max := by
  wram_omega [bCharWhp_ge_mul_ell hth]

private theorem pow_six_le_two_pow {n : ℕ} (hn : 30 ≤ n) : n ^ 6 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : 6 * m + 1 ≤ m ^ 2 := by nlinarith
    have h2 : 16 * m ^ 2 ≤ m ^ 3 := by nlinarith
    have h3 : 21 * m ^ 3 ≤ m ^ 4 := by nlinarith
    have h4 : 16 * m ^ 4 ≤ m ^ 5 := by nlinarith
    have h5 : 7 * m ^ 5 ≤ m ^ 6 := by nlinarith
    calc (m + 1) ^ 6 =
          m ^ 6 + 6 * m ^ 5 + 15 * m ^ 4 + 20 * m ^ 3 + 15 * m ^ 2 + 6 * m + 1 := by ring
      _ ≤ 2 * m ^ 6 := by linarith
      _ ≤ 2 * 2 ^ m := by gcongr
      _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Whenever `2 * Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max`,
`numZ2Buckets n_max * (slabScale n_max) ^ 2 ≤ 4 * n_max`. -/
theorem numZ2Buckets_mul_slabScale_sq_le {n_max : ℕ}
    (h2ell : 2 * Dynamic.logLogFactor n_max ≤ Nat.log 2 n_max) :
    numZ2Buckets n_max * (slabScale n_max) ^ 2 ≤ 4 * n_max := by
  have hn0 : n_max ≠ 0 := by
    rintro rfl
    have := Dynamic.one_le_logLogFactor 0
    rw [Nat.log_zero_right] at h2ell
    omega
  have hpow : numZ2Buckets n_max * (slabScale n_max) ^ 2 = 4 * 2 ^ Nat.log 2 n_max := by
    unfold numZ2Buckets z2BucketBits slabScale
    rw [← Nat.pow_mul, Nat.mul_comm (Dynamic.logLogFactor n_max) 2, ← Nat.pow_add,
      show Nat.log 2 n_max - 2 * Dynamic.logLogFactor n_max + 2 +
        2 * Dynamic.logLogFactor n_max = 2 + Nat.log 2 n_max by omega,
      Nat.pow_add]
  rw [hpow]
  exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hn0)

/-- Above `kickThreshold c`, the static Zone-2 table cell and bit footprints fit inside `n_max`. -/
theorem z2StaticBits_le_nMax {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    numZ2Buckets n_max * z2TableCells n_max ≤ n_max ∧
      numZ2Buckets n_max * z2TableCells n_max * (Nat.log 2 n_max + 2) ≤ n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have h640 := bCharWhp_ge_mul_ell hth
  have hm_le_L := SuccinctWhp.log_le_scaleWhp n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  let ell := Dynamic.logLogFactor n_max
  let L := slabScale n_max
  have hz2_L2 : numZ2Buckets n_max * L ^ 2 ≤ 4 * n_max := by
    unfold SuccinctWhp.bCharWhp at h640
    exact numZ2Buckets_mul_slabScale_sq_le (by omega)
  have hcells_le : z2TableCells n_max ≤ 4000 * ell ^ 3 :=
    ((bktTableCells_bounds (by wram_omega)).2.trans
      (Nat.mul_le_mul_left 32
        (Nat.pow_le_pow_left (by wram_omega : bktCapKick n_max + 1 ≤ 5 * ell) 3))).trans_eq
      (by ring)
  have htail : 4 * (z2TableCells n_max * (Nat.log 2 n_max + 2)) ≤ L ^ 2 := by
    have h32k : 32000 * ell ^ 3 ≤ L :=
      ((Nat.mul_le_mul_right (ell ^ 3)
          ((by norm_num : 32000 ≤ 65 ^ 3).trans (Nat.pow_le_pow_left hell 3))).trans_eq
        (by ring)).trans (pow_six_le_two_pow (by omega))
    calc 4 * (z2TableCells n_max * (Nat.log 2 n_max + 2))
        ≤ 4 * ((4000 * ell ^ 3) * (2 * L)) := by
          gcongr
          omega
      _ = (32000 * ell ^ 3) * L := by ring
      _ ≤ L * L := by gcongr
      _ = L ^ 2 := by ring
  have h2 : numZ2Buckets n_max * z2TableCells n_max * (Nat.log 2 n_max + 2) ≤ n_max := by
    have hmul : 4 * (numZ2Buckets n_max * z2TableCells n_max * (Nat.log 2 n_max + 2)) ≤ 4 * n_max :=
      ((by ring : _ = numZ2Buckets n_max *
          (4 * (z2TableCells n_max * (Nat.log 2 n_max + 2)))).le.trans
        (Nat.mul_le_mul_left _ htail)).trans hz2_L2
    omega
  exact ⟨(Nat.le_mul_of_pos_right _ (by omega : 1 ≤ Nat.log 2 n_max + 2)).trans h2, h2⟩

/-! ## Section 2: Coordinate invariance under `Function.update` and `GoodSeedAt` -/

/-- `encodeKey` is independent of any seed coordinate `24 ≤ j.val`. -/
theorem encodeKey_update_eq {c U n_max : ℕ} {j : Fin 32} (h24 : 24 ≤ j.val)
    (θ : KickSeedPrefix c U n_max 32) (s : SingleKickSeed c U n_max) (u : Fin U) :
    encodeKey c U n_max (Function.update θ j s) u = encodeKey c U n_max θ u :=
  encodeKey_congr_seeds24 (Function.update θ j s) θ
    (fun idx hi => Function.update_of_ne (Fin.ne_of_val_ne (by omega)) s θ) u

/-- `GoodTop` predicate at seed coordinate `idx : Fin 32` for `KickSeedPrefix c U n_max 32`. -/
@[expose] def GoodSeedAt {c U n_max : ℕ} (idx : Fin 32)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (θ : KickSeedPrefix c U n_max 32) : Prop :=
  BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
    (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
    (kIndepKick n_max) W (θ idx).alpha (θ idx).top

/-- Single-seed `GoodTop` failure bound on any `W` with `#W ≤ 8 * n_max`. -/
theorem toOuterMeasure_not_goodSeedAt_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (idx : Fin 32) (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ GoodSeedAt idx W θ} ≤ 1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  have hmap := Cslib.Probability.PMF.uniformOfFintype_pi_map_eval
    (π := fun _ : Fin 32 => SingleKickSeed c U n_max) idx
  have hset : {θ : KickSeedPrefix c U n_max 32 | ¬ GoodSeedAt idx W θ} =
      (fun θ : KickSeedPrefix c U n_max 32 => θ idx) ⁻¹'
        {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (kIndepKick n_max) W s.alpha s.top} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, hmap]
  refine (toOuterMeasure_not_goodTop_single_le hth W hW).trans_eq ?_
  push_cast
  rfl

/-! ## Section 3: Zone-2 hashing, bucket overflow, `z2CubeSum`, and Zone-1 `z2CapKick` bounds -/

/-- Zone-2 directory bucket `(fac ||| (z2Sub <<< bWhp n_max)) % numZ2Buckets n_max` for `u`. -/
@[expose] def z2BucketOf (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    Fin (numZ2Buckets n_max) :=
  let sub := z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)
  ⟨((encodeKey c U n_max θ u).fac ||| (sub <<< SuccinctWhp.bWhp n_max)) % numZ2Buckets n_max,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- `z2BucketOf` is independent of any seed coordinate `j ∉ {0, 24}`. -/
theorem z2BucketOf_update_eq {c U n_max : ℕ} {j : Fin 32} (hj0 : j ≠ 0) (hj24 : j ≠ 24)
    (θ : KickSeedPrefix c U n_max 32) (s : SingleKickSeed c U n_max) (u : Fin U) :
    z2BucketOf c U n_max (Function.update θ j s) u = z2BucketOf c U n_max θ u := by
  apply Fin.ext
  unfold z2BucketOf z2HashOf evalSingleSeed encodeKey evalFacSeed
  dsimp only
  rw [Function.update_of_ne hj24.symm, Function.update_of_ne hj0.symm]

/-- Load of static Zone-2 directory bucket `b` in `Z2_set`. -/
@[expose] def z2Load (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (Z2_set : Finset (Fin U)) (b : Fin (numZ2Buckets n_max)) : ℕ :=
  #{u ∈ Z2_set | z2BucketOf c U n_max θ u = b}

/-- Total `bktTableCells` allocated across all multi-item Zone-2 buckets (`2 ≤ z2Load`). -/
@[expose] def z2CubeSum (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (Z2_set : Finset (Fin U)) : ℕ :=
  ∑ b : Fin (numZ2Buckets n_max),
    if 2 ≤ z2Load c U n_max θ Z2_set b then bktTableCells (z2Load c U n_max θ Z2_set b) else 0

private theorem numFac_mul_z2Sub_eq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.numBucketsWhp n_max * 2 ^ z2SubBits n_max = numZ2Buckets n_max := by
  unfold SuccinctWhp.numBucketsWhp numZ2Buckets
  rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]

private theorem z2Pair_pack_lt {c n_max f sb : ℕ} (hth : kickThreshold c ≤ n_max)
    (hf : f < SuccinctWhp.numBucketsWhp n_max) (hsb : sb < 2 ^ z2SubBits n_max) :
    f ||| (sb <<< SuccinctWhp.bWhp n_max) < numZ2Buckets n_max := by
  have hf' : f < 2 ^ SuccinctWhp.bWhp n_max := hf
  rw [Nat.or_shiftLeft_eq_add_mul hf', ← numFac_mul_z2Sub_eq hth]
  change f + 2 ^ SuccinctWhp.bWhp n_max * sb < 2 ^ SuccinctWhp.bWhp n_max * 2 ^ z2SubBits n_max
  nlinarith

private def z2Pair_equiv_bucket {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (2 ^ z2SubBits n_max) ≃
      Fin (numZ2Buckets n_max) :=
  { toFun := fun ⟨f, sb⟩ =>
      ⟨f.val ||| (sb.val <<< SuccinctWhp.bWhp n_max), z2Pair_pack_lt hth f.isLt sb.isLt⟩
    invFun := fun b =>
      ⟨⟨b.val % 2 ^ SuccinctWhp.bWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
       ⟨b.val / 2 ^ SuccinctWhp.bWhp n_max,
        Nat.div_lt_of_lt_mul (b.isLt.trans_eq (numFac_mul_z2Sub_eq hth).symm)⟩⟩
    left_inv := fun ⟨f, sb⟩ => Prod.ext
      (Fin.ext (by
        have hf : f.val < 2 ^ SuccinctWhp.bWhp n_max := f.isLt
        dsimp only
        rw [Nat.or_shiftLeft_eq_add_mul hf, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]))
      (Fin.ext (by
        have hf : f.val < 2 ^ SuccinctWhp.bWhp n_max := f.isLt
        dsimp only
        rw [Nat.or_shiftLeft_eq_add_mul hf, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hf, Nat.zero_add]))
    right_inv := fun b => Fin.ext (by
      dsimp only
      rw [Nat.or_shiftLeft_eq_add_mul (Nat.mod_lt b.val (Nat.two_pow_pos _)),
        Nat.add_comm, Nat.div_add_mod]) }

private theorem z2BucketOf_eq_pair_iff {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (sb : Fin (2 ^ z2SubBits n_max)) :
    z2BucketOf c U n_max θ u = z2Pair_equiv_bucket hth (f, sb) ↔
      (encodeKey c U n_max θ u).fac = f.val ∧
      (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) = sb.val := by
  have hfac_u := (valid_encodeKey hth θ u).1
  have hsub_u := Nat.and_two_pow_sub_one_lt (z2HashOf c U n_max θ u) (z2SubBits n_max)
  have hpack_u := z2Pair_pack_lt hth hfac_u hsub_u
  simp only [Fin.ext_iff, z2BucketOf, z2Pair_equiv_bucket, Equiv.coe_fn_mk,
    Nat.mod_eq_of_lt hpack_u]
  exact ⟨fun h => or_shift_inj hfac_u f.isLt h, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

private theorem logLogFactor_le_log_log_add_two {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    Dynamic.logLogFactor n_max ≤ Nat.log 2 (Nat.log 2 n_max) + 2 := by
  have hm := log_ge_big_of_kickThreshold hth
  have hn4 : 4 ≤ n_max := by nat_log
  unfold Dynamic.logLogFactor
  rw [max_eq_left hn4]
  nat_log

private theorem factorial_z2CapKick_three_ell {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let lg := Nat.log 2 n_max
    let ell := Dynamic.logLogFactor n_max
    let h := Nat.log 2 lg / 2
    let q := h - 4
    ell ≤ Nat.log 2 lg + 2 ∧ 32 ≤ h ∧ 3 * ell ≤ 2 ^ h ∧ 2 ^ h ≤ lg / ell ∧
      18 * 2 ^ q ≤ z2CapKick c n_max := by
  have hm := log_ge_big_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  let lg := Nat.log 2 n_max
  let ell := Dynamic.logLogFactor n_max
  let k_lg := Nat.log 2 lg
  have hk65 : 65 ≤ k_lg :=
    Nat.le_log_of_pow_le Nat.one_lt_two ((by norm_num : 2 ^ 65 ≤ 64000000000000000000).trans hm)
  have hell_le : ell ≤ k_lg + 2 := logLogFactor_le_log_log_add_two hth
  let h := k_lg / 2
  let q := h - 4
  have hh32 : 32 ≤ h := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
  have h3e_le : 3 * ell ≤ 2 ^ h := by
    have : 16 * q ≤ 2 ^ h := by nat_log
    omega
  have hdiv_ge : 2 ^ h ≤ lg / ell := by
    have : h + h ≤ k_lg := by dsimp only [h]; omega
    have hmul : ell * 2 ^ h ≤ lg :=
      (Nat.mul_le_mul_right _ (by omega : ell ≤ 2 ^ h)).trans (by nat_log)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
  have h18_le : 18 * 2 ^ q ≤ z2CapKick c n_max := by
    have h2q : 16 * 2 ^ q = 2 ^ h := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add]
      congr 1
      dsimp only [q]
      omega
    have h2h : 2 * 2 ^ h ≤ z2CapKick c n_max := by
      have : 1 ≤ SuccinctWhp.cEff c + 7 := by omega
      unfold z2CapKick
      nlinarith
    nlinarith
  exact ⟨hell_le, hh32, h3e_le, hdiv_ge, h18_le⟩

private theorem factorial_z2CapKick_exp_ge {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let lg := Nat.log 2 n_max
    let q := Nat.log 2 lg / 2 - 4
    18 * 2 ^ q ≤ z2CapKick c n_max ∧
      9 + (SuccinctWhp.cEff c + 5) * (lg + 1) ≤ q * z2CapKick c n_max := by
  have hm := log_ge_big_of_kickThreshold hth
  have hell := sixtyFive_le_logLogFactor hth
  let lg := Nat.log 2 n_max
  let ell := Dynamic.logLogFactor n_max
  let k_lg := Nat.log 2 lg
  let h := k_lg / 2
  let q := h - 4
  obtain ⟨hell_le, hh32, _, _, h18_le⟩ := factorial_z2CapKick_three_ell hth
  have hlg_pow : 2 ^ 65 ≤ lg := (by norm_num : 2 ^ 65 ≤ 64000000000000000000).trans hm
  have hk65 : 65 ≤ k_lg := Nat.le_log_of_pow_le Nat.one_lt_two hlg_pow
  have hlg_div : lg + 1 ≤ ell * (lg / ell + 4) := by
    have hrem := Nat.div_add_mod lg ell
    have hmod := Nat.mod_lt lg (by omega : 0 < ell)
    nlinarith
  have hq4 : 45 + (k_lg + 2) ≤ 4 * q := by
    have h2h : k_lg ≤ 2 * h + 1 := by
      dsimp only [h]
      omega
    have hh32' : 32 ≤ h := hh32
    dsimp only [q]
    omega
  have hlg_el : lg + 1 ≤ (k_lg + 2) * (lg / ell + 4) :=
    hlg_div.trans (Nat.mul_le_mul_right _ hell_le)
  have hr_eq : q * z2CapKick c n_max = (4 * q) * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) := by
    unfold z2CapKick
    ring
  refine ⟨h18_le, ?_⟩
  rw [hr_eq]
  have hc7 : 1 ≤ SuccinctWhp.cEff c + 7 := by omega
  have hpos : 1 ≤ lg / ell + 4 := (by omega : 1 ≤ 4).trans (Nat.le_add_left 4 _)
  have hc5 : 9 + (SuccinctWhp.cEff c + 5) * (lg + 1) ≤
      (45 + (k_lg + 2)) * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) := by
    have h1 : 9 ≤ 45 * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) := by nlinarith
    have h2 : (SuccinctWhp.cEff c + 5) * (lg + 1) ≤
        (k_lg + 2) * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) :=
      calc (SuccinctWhp.cEff c + 5) * (lg + 1)
          ≤ (SuccinctWhp.cEff c + 7) * ((k_lg + 2) * (lg / ell + 4)) :=
            Nat.mul_le_mul (by omega) hlg_el
        _ = (k_lg + 2) * (SuccinctWhp.cEff c + 7) * (lg / ell + 4) := by ring
    linarith
  exact hc5.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq4))

private theorem factorial_z2CapKick_ge {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    512 * 6 ^ z2CapKick c n_max * n_max ^ (SuccinctWhp.cEff c + 5) ≤
      (z2CapKick c n_max).factorial := by
  obtain ⟨h18_le, hexp_ge⟩ := factorial_z2CapKick_exp_ge hth
  let lg := Nat.log 2 n_max
  let q := Nat.log 2 lg / 2 - 4
  let r := z2CapKick c n_max
  have hr_fac : 6 ^ r * 2 ^ (q * r) ≤ r.factorial := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < 3) r)
    rw [Nat.pow_mul 2 q r, ← Nat.mul_pow, ← Nat.mul_pow,
      show 3 * (6 * 2 ^ q) = 18 * 2 ^ q by ring]
    exact (Nat.pow_le_pow_left h18_le r).trans (Nat.pow_self_le_three_pow_mul_factorial r)
  have h512 : 512 * n_max ^ (SuccinctWhp.cEff c + 5) ≤ 2 ^ (q * r) := by
    change 9 + (SuccinctWhp.cEff c + 5) * (lg + 1) ≤ q * r at hexp_ge
    have : n_max ≤ 2 ^ (lg + 1) := by nat_log
    nat_log
  exact ((by ring : 512 * 6 ^ r * n_max ^ (SuccinctWhp.cEff c + 5) =
      6 ^ r * (512 * n_max ^ (SuccinctWhp.cEff c + 5))).le.trans
    (Nat.mul_le_mul_left (6 ^ r) h512)).trans hr_fac

private theorem z2CapKick_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    z2CapKick c n_max ≤ kIndepKick n_max :=
  (z2CapKick_le_slabScale_sq hth).trans (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide))

private theorem sum_expect_eq_fin_le_one {α : Type*} {SB : ℕ} (R : Finset α) (hR : #R ≤ SB)
    (sb : Fin SB) :
    ∑ _u ∈ R, (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) ≤ 1 := by
  have hSB : (0 : ℝ) < SB := Nat.cast_pos.mpr (Nat.zero_lt_of_lt sb.isLt)
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.expect_eq_sum_div_card,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ sb), Fintype.card_fin, mul_one_div,
    div_le_one hSB]
  exact Nat.cast_le.mpr hR

private theorem two_pow_z2SubBits_eq (n_max : ℕ) :
    2 ^ z2SubBits n_max = 4 * (slabScale n_max) ^ 10 := by
  unfold z2SubBits slabScale
  rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
  ring

/-- Above `kickThreshold c`, Zone-2 salt `3 < 2 ^ bCharWhp n_max` and
`z2SubBits n_max ≤ bCharWhp n_max`. -/
theorem z2_seed_bits_cond {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    3 < 2 ^ SuccinctWhp.bCharWhp n_max ∧ z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max :=
  ⟨(by decide : 3 < 5).trans_le (bkt_hs5 hth),
    by wram_omega [sixtyFive_le_logLogFactor hth, bCharWhp_ge_mul_ell hth]⟩

private def maskSaltedSeed24 {c U n_max : ℕ} (s24 : SingleKickSeed c U n_max)
    (hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max) (x : Fin (2 ^ SuccinctWhp.w0Whp U)) :
    Fin (2 ^ z2SubBits n_max) :=
  maskLowBits (z2SubBits n_max)
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s24 (⟨3, hs3⟩, x))

private theorem z2Hash_mask_eq_maskSaltedSeed24 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ₀ : KickSeedPrefix c U n_max 32) (s24 : SingleKickSeed c U n_max) (u : Fin U) :
    (⟨z2HashOf c U n_max (Function.update θ₀ 24 s24) u &&& (2 ^ z2SubBits n_max - 1),
        Nat.and_two_pow_sub_one_lt _ _⟩ : Fin (2 ^ z2SubBits n_max)) =
      maskSaltedSeed24 s24 (z2_seed_bits_cond hth).1 (toW0 u) := by
  have ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  have hu_lt : u.val < 2 ^ SuccinctWhp.w0Whp U := (toW0 u).isLt
  apply Fin.ext
  unfold z2HashOf evalSingleSeed maskSaltedSeed24 maskLowBits
  simp only [Function.update_self, Nat.mod_eq_of_lt hs3, toW0, Nat.mod_eq_of_lt hu_lt,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hsub_le_b)]

private theorem card_z2Pair_update_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ₀ : KickSeedPrefix c U n_max 32) (s24 : SingleKickSeed c U n_max)
    (Z2_set : Finset (Fin U)) (f : Fin (SuccinctWhp.numBucketsWhp n_max))
    (sb : Fin (2 ^ z2SubBits n_max)) :
    #{u ∈ Z2_set | z2BucketOf c U n_max (Function.update θ₀ 24 s24) u =
        z2Pair_equiv_bucket hth (f, sb)} =
      #{u ∈ Z2_set.attach |
        (⟨(encodeKey c U n_max θ₀ u.val).fac, (valid_encodeKey hth θ₀ u.val).1⟩ :
          Fin (SuccinctWhp.numBucketsWhp n_max)) = f ∧
        maskSaltedSeed24 s24 (z2_seed_bits_cond hth).1 (toW0 u.val) = sb} := by
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
    (fun u hu => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) ?_
  · obtain ⟨hf_eq, hsb_eq⟩ :=
      (z2BucketOf_eq_pair_iff hth _ u f sb).mp (Finset.mem_filter.mp hu).2
    have hek := congrArg EncodedKey.fac (encodeKey_update_eq (j := 24) (by decide) θ₀ s24 u)
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, Fin.ext (hek.symm.trans hf_eq),
      (z2Hash_mask_eq_maskSaltedSeed24 hth θ₀ s24 u).symm.trans (Fin.ext hsb_eq)⟩
  · rintro ⟨u, huZ⟩ hu
    obtain ⟨_, hf_eq, hsb_eq⟩ := Finset.mem_filter.mp hu
    have hek := congrArg EncodedKey.fac (encodeKey_update_eq (j := 24) (by decide) θ₀ s24 u)
    have hmask := congrArg Fin.val ((z2Hash_mask_eq_maskSaltedSeed24 hth θ₀ s24 u).trans hsb_eq)
    exact ⟨u, Finset.mem_filter.mpr ⟨huZ, (z2BucketOf_eq_pair_iff hth _ u f sb).mpr
      ⟨hek.trans (congrArg Fin.val hf_eq), hmask⟩⟩, rfl⟩

private theorem toOuterMeasure_seed24_z2Load_le {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (θ₀ : KickSeedPrefix c U n_max 32) (Z2_set : Finset (Fin U)) (hZ2 : #Z2_set ≤ 2 * n_max)
    (hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10)
    (Ev : SingleKickSeed c U n_max → Prop)
    (BadLoad : (Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (2 ^ z2SubBits n_max) → ℕ) → Prop)
    (hEv : ∀ s24, Ev s24 → BadLoad fun f sb =>
      #{u ∈ Z2_set | z2BucketOf c U n_max (Function.update θ₀ 24 s24) u =
        z2Pair_equiv_bucket hth (f, sb)})
    (hbot : ∀ (B_f : Fin (SuccinctWhp.numBucketsWhp n_max) → Finset Z2_set),
      (∀ f, #(B_f f) ≤ 4 * (slabScale n_max) ^ 10) →
      (Pairwise fun f₁ f₂ => Disjoint (B_f f₁) (B_f f₂)) →
      ∀ {Bot : Type} [Fintype Bot] (H : Bot → Z2_set → Fin (2 ^ z2SubBits n_max)),
        IsKWiseIndependentHash kDeg H →
        ∀ (S : Finset Bot), (∀ t ∈ S, BadLoad fun f sb => #{u ∈ B_f f | H t u = sb}) →
          (dens S : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure {s24 | Ev s24} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  let facFn (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ₀ u).fac, (valid_encodeKey hth θ₀ u).1⟩
  let B_f (f : Fin (SuccinctWhp.numBucketsWhp n_max)) : Finset Z2_set :=
    Z2_set.attach.filter fun u => facFn u.val = f
  let W₂₄ := Z2_set.image toW0
  let emb (u : Z2_set) : Unit × W₂₄ := ((), ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩)
  refine le_trans (MeasureTheory.measure_mono fun s24 hs24 => ?_)
    (toOuterMeasure_singleSeed_of_bot_dens_le hth hk hsub_le_b
      (fun (_ : Unit) => ⟨3, hs3⟩) (fun _ _ _ => rfl) W₂₄
      (Finset.card_image_le.trans (by omega))
      (fun h => BadLoad fun f sb => #{u ∈ B_f f | h (emb u) = sb})
      fun {Bot} _ H hh_ind _ => hbot B_f (fun f => ?_) (fun f₁ f₂ hne => ?_)
        (fun t u => H t (emb u))
        (hh_ind.comp (e := emb) fun _ _ h => Subtype.ext (Fin.ext (congrArg (·.2.val.val) h)))
        _ (fun _ ht => (Finset.mem_filter.mp ht).2))
  · refine Eq.mp (congrArg BadLoad (funext fun f => funext fun sb => ?_)) (hEv s24 hs24)
    exact (card_z2Pair_update_eq hth θ₀ s24 Z2_set f sb).trans
      (congrArg Finset.card (Finset.filter_filter _ _ _).symm)
  · dsimp only [B_f]
    rw [Finset.filter_attach (fun u => facFn u = f), Finset.card_map, Finset.card_attach]
    simpa only [facFn, Fin.ext_iff] using hfac f
  · exact Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
      hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)

private theorem toOuterMeasure_seed24_of_inv24_le {c U n_max : ℕ}
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hinv24 : ∀ θ s, Z2Of (Function.update θ 24 s) = Z2Of θ)
    (Q : KickSeedPrefix c U n_max 32 → Finset (Fin U) → Prop)
    (hfib : ∀ θ₀,
      (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
        #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) →
      (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
        {s24 | Q (Function.update θ₀ 24 s24) (Z2Of θ₀)} ≤
        1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3))) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        Q θ (Z2Of θ)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update 24 _ fun θ₀ => ?_
  by_cases hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10
  · exact le_trans (MeasureTheory.measure_mono fun s24 hs24 =>
      hinv24 θ₀ s24 ▸ hs24.2) (hfib θ₀ hfac)
  · refine le_trans (MeasureTheory.measure_mono (t := ∅) fun s24 ⟨hf, _⟩ => hfac fun f => ?_)
      (MeasureTheory.measure_empty.trans_le zero_le)
    rw [hinv24 θ₀ s24] at hf
    refine le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr fun u _ => ?_)) (hf f)
    rw [encodeKey_update_eq (j := 24) (by decide) θ₀ s24 u]

/-- **Single-seed Zone-2 overflow bound (`Seed 24`)**: holding all seeds other than `Seed 24`
fixed at `θ₀`, if every facility has at most `4 * (slabScale n_max) ^ 10` items from `Z2_set`,
every static Zone-2 bucket receives at most `z2CapKick c n_max` items outside
`1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_z2BucketOverflow_seed24_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (θ₀ : KickSeedPrefix c U n_max 32)
    (Z2_set : Finset (Fin U)) (hZ2 : #Z2_set ≤ 2 * n_max)
    (hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s24 : SingleKickSeed c U n_max | ¬ ∀ b : Fin (numZ2Buckets n_max),
        #{u ∈ Z2_set | z2BucketOf c U n_max (Function.update θ₀ 24 s24) u = b} ≤
          z2CapKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  refine toOuterMeasure_seed24_z2Load_le hth (z2CapKick_le_kIndepKick hth) θ₀ Z2_set hZ2 hfac _
    (fun ld => ¬ ∀ f sb, ld f sb ≤ z2CapKick c n_max)
    (fun _ hs24 hall => hs24 fun b => by
      obtain ⟨⟨f, sb⟩, rfl⟩ := (z2Pair_equiv_bucket hth).surjective b
      exact hall f sb)
    fun B_f hB _ {Bot} _ H hh S hS => ?_
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let r := z2CapKick c n_max
  refine dens_union_le_inv_256 (M := 2 * n_max) (by omega)
    (Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (2 ^ z2SubBits n_max)))
    (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        numFac_mul_z2Sub_eq hth]
      exact numZ2Buckets_le_two_mul hth)
    S (fun ⟨f, sb⟩ => {t : Bot | r ≤ #{u ∈ B_f f | H t u = sb}})
    (fun t ht => by
      have h2 := hS t ht
      push Not at h2
      obtain ⟨f, sb, hgt⟩ := h2
      exact ⟨(f, sb), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩⟩)
    fun ⟨f, sb⟩ _ => ?_
  have hhit := dens_card_hit_ge_le hh (B_f f) (fun _ y => y = sb)
    (sum_expect_eq_fin_le_one (B_f f) ((hB f).trans_eq (two_pow_z2SubBits_eq n_max).symm) sb)
  have hnat : 2 * n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤ r.factorial :=
    ((by ring : _ = 512 * 1 * n_max ^ (SuccinctWhp.cEff c + 5)).le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))))).trans
      (factorial_z2CapKick_ge hth)
  exact ((le_div_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr
    (hhit.trans_eq (one_pow r))).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnat))

/-- **Zone-2 overflow bound for any `Seed 24`-invariant `Z2Of θ`**: conditioned on per-facility
load `≤ 4 * (slabScale n_max) ^ 10`, every Zone-2 bucket receives at most `z2CapKick c n_max`
items outside `1 / (64 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_z2BucketOverflow_of_inv24_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hinv24 : ∀ θ s, Z2Of (Function.update θ 24 s) = Z2Of θ) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) :=
  toOuterMeasure_seed24_of_inv24_le Z2Of hinv24
    (fun θ Z => ¬ ∀ b : Fin (numZ2Buckets n_max),
      #{u ∈ Z | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max)
    fun θ₀ hfac => toOuterMeasure_z2BucketOverflow_seed24_le hth θ₀ (Z2Of θ₀) (hZ2 θ₀) hfac

/-- **Zone-2 bucket capacity bound for fixed `Z2_set` (`#Z2_set ≤ 2 * n_max`)**. -/
theorem toOuterMeasure_z2BucketOverflow_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U)) (hZ2 : #Z2_set ≤ 2 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2_set | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2_set | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) :=
  toOuterMeasure_z2BucketOverflow_of_inv24_le hth (fun _ => Z2_set) (fun _ => hZ2) fun _ _ => rfl

private theorem z2CubeSumTrunc_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    6 * mConc c n_max * (160 * numZ2Buckets n_max) *
        (32 * z2CapKick c n_max ^ 2 * 2 ^ z2SubBits n_max) ≤
      (96 * numZ2Buckets n_max) ^ 2 := by
  have hbw : 6 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bWhp n_max := by
    wram_omega [bCharWhp_ge_mul_ell hth]
  have hF_ge : 320 * mConc c n_max * z2CapKick c n_max ^ 2 ≤ SuccinctWhp.numBucketsWhp n_max :=
    calc 320 * mConc c n_max * z2CapKick c n_max ^ 2
        ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 4 :=
          Nat.mul_le_mul (mConc_scaled_le_slabScale_sq hth (k := 320) (by decide))
            ((Nat.pow_le_pow_left (z2CapKick_le_slabScale_sq hth) 2).trans_eq (by ring))
      _ = 2 ^ (6 * Dynamic.logLogFactor n_max) := by
          rw [← Nat.pow_add, slabScale, ← Nat.pow_mul, Nat.mul_comm _ 6]
      _ ≤ SuccinctWhp.numBucketsWhp n_max := Nat.pow_le_pow_right two_pos hbw
  have hN : 320 * mConc c n_max * z2CapKick c n_max ^ 2 * 2 ^ z2SubBits n_max ≤
      96 * numZ2Buckets n_max :=
    ((Nat.mul_le_mul_right _ hF_ge).trans_eq (numFac_mul_z2Sub_eq hth)).trans (by omega)
  calc 6 * mConc c n_max * (160 * numZ2Buckets n_max) *
          (32 * z2CapKick c n_max ^ 2 * 2 ^ z2SubBits n_max)
      = 96 * numZ2Buckets n_max *
          (320 * mConc c n_max * z2CapKick c n_max ^ 2 * 2 ^ z2SubBits n_max) := by ring
    _ ≤ 96 * numZ2Buckets n_max * (96 * numZ2Buckets n_max) := Nat.mul_le_mul_left _ hN
    _ = (96 * numZ2Buckets n_max) ^ 2 := (sq _).symm

private theorem toOuterMeasure_z2CubeSumTrunc_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U)) (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hinv24 : ∀ θ s, Z2Of (Function.update θ 24 s) = Z2Of θ) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        (∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max) ∧
        256 * numZ2Buckets n_max < z2CubeSum c U n_max θ (Z2Of θ)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  let SB := 2 ^ z2SubBits n_max
  let rCap := z2CapKick c n_max
  refine toOuterMeasure_seed24_of_inv24_le Z2Of hinv24
    (fun θ Z => (∀ b, #{u ∈ Z | z2BucketOf c U n_max θ u = b} ≤ rCap) ∧
      256 * numZ2Buckets n_max < z2CubeSum c U n_max θ Z) fun θ₀ hfac => ?_
  refine toOuterMeasure_seed24_z2Load_le hth
    (mConc_mul_scale_pow_le_kIndepKick hth (a := 4) (p := 10) (by decide) (by decide))
    θ₀ (Z2Of θ₀) (hZ2 θ₀) hfac _
    (fun ld => 256 * numZ2Buckets n_max <
      ∑ f, ∑ sb, if 2 ≤ ld f sb ∧ ld f sb ≤ rCap then bktTableCells (ld f sb) else 0)
    (fun s24 ⟨hovf, hgt⟩ => ?_) fun B_f hB hdisj {Bot} _ H hh S hS => ?_
  · unfold z2CubeSum z2Load at hgt
    rw [← Equiv.sum_comp (z2Pair_equiv_bucket hth), Fintype.sum_prod_type] at hgt
    exact hgt.trans_eq (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun sb _ => by
      simp only [hovf (z2Pair_equiv_bucket hth (f, sb)), and_true])
  · have hSB_pos : 0 < SB := Nat.two_pow_pos _
    have : Nonempty (Fin SB) := ⟨⟨0, hSB_pos⟩⟩
    have hr_pos : 0 < rCap := by
      dsimp only [rCap, z2CapKick]
      positivity
    have hnum_pos : 0 < numZ2Buckets n_max := Nat.two_pow_pos _
    have hB_SB f : #(B_f f) ≤ SB := (hB f).trans_eq (two_pow_z2SubBits_eq n_max).symm
    have hk3 : 3 ≤ 2 * mConc c n_max * (4 * (slabScale n_max) ^ 10) := by
      have hpow : 1 ≤ (slabScale n_max) ^ 10 := one_le_pow₀ (slabScale_pos n_max)
      nlinarith [one_le_mConc c n_max]
    have hcard_eq (t : Bot) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (sb : Fin SB) :
        #{u ∈ (B_f f).attach | (B_f f).restrict (H t) u = sb} = #{u ∈ B_f f | H t u = sb} := by
      change #{u ∈ (B_f f).attach | H t u.val = sb} = _
      rw [Finset.filter_attach (fun u => H t u = sb), Finset.card_map, Finset.card_attach]
    refine le_trans (dens_sum_nat_restrict_gt_le (blkCap := 4 * (slabScale n_max) ^ 10)
      (D := 32 * rCap ^ 2 * SB) (p := 160 * SB) (μ := 160 * numZ2Buckets n_max)
      (a := 96 * numZ2Buckets n_max) hth hh le_rfl B_f hB hdisj
      (fun f ρ => ∑ sb : Fin SB, let m := #{u ∈ (B_f f).attach | ρ u = sb}
        if 2 ≤ m ∧ m ≤ rCap then bktTableCells m else 0)
      (fun f ρ => ?_) (fun f => ?_) ?_ (by positivity) (by omega) (by omega)
      (z2CubeSumTrunc_budget hth) S (fun t ht => ?_)) (inv_256_pow_five_le_four hth)
    · refine sum_bktTableCells_trunc_le (fun sb => #{u ∈ (B_f f).attach | ρ u = sb}) ?_
      have hfib := (Finset.card_eq_sum_card_fiberwise (f := ρ) (s := (B_f f).attach)
        (t := Finset.univ) fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm
      exact (hfib.trans Finset.card_attach).le.trans (hB_SB f)
    · rw [Nat.cast_mul, Nat.cast_ofNat]
      refine le_trans (Finset.expect_le_expect fun t _ => Nat.cast_le.mpr
        (Finset.sum_le_sum fun sb _ => ?_))
        (expect_sum_bktTableCells_le (hh.mono hk3) (B_f f) (fun sb _ y => y = sb)
          (sum_expect_eq_fin_le_one (B_f f) (hB_SB f)))
      simp only [hcard_eq t f sb]
      split_ifs <;> omega
    · rw [Fintype.card_fin, ← numFac_mul_z2Sub_eq hth]
      exact le_of_eq (by ring)
    · rw [show 160 * numZ2Buckets n_max + 96 * numZ2Buckets n_max =
        256 * numZ2Buckets n_max by omega]
      simpa only [hcard_eq] using hS t ht

/-- **High-probability Zone-2 mini-table cell-sum concentration (`Seed 24`)**: for any
`Seed 24`-invariant `Z2Of θ` (`#(Z2Of θ) ≤ 2 * n_max`), conditioned on per-facility load
`≤ 4 * (slabScale n_max) ^ 10`, `z2CubeSum ≤ 256 * numZ2Buckets n_max` holds outside
`1 / (32 * n_max ^ (cEff c + 3))`. -/
theorem toOuterMeasure_z2CubeSum_gt_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (Z2Of : KickSeedPrefix c U n_max 32 → Finset (Fin U))
    (hZ2 : ∀ θ, #(Z2Of θ) ≤ 2 * n_max)
    (hinv24 : ∀ θ s, Z2Of (Function.update θ 24 s) = Z2Of θ) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        256 * numZ2Buckets n_max < z2CubeSum c U n_max θ (Z2Of θ)} ≤
      1 / (32 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine (MeasureTheory.measure_mono (t :=
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        ¬ ∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max} ∪
      {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
        (∀ b : Fin (numZ2Buckets n_max),
          #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max) ∧
        256 * numZ2Buckets n_max < z2CubeSum c U n_max θ (Z2Of θ)}) ?_).trans
    ((MeasureTheory.measure_union_le _ _).trans ?_)
  · rintro θ ⟨hf, hgt⟩
    by_cases hovf : ∀ b, #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max
    · exact Or.inr ⟨hf, hovf, hgt⟩
    · exact Or.inl ⟨hf, hovf⟩
  refine (add_le_add (toOuterMeasure_z2BucketOverflow_of_inv24_le hth Z2Of hZ2 hinv24)
    (toOuterMeasure_z2CubeSumTrunc_le hth Z2Of hZ2 hinv24)).trans_eq ?_
  rw [show (64 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3) =
      2 * (32 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) by ring,
    one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]

/-- **High-probability `sPref` max-load bound (`≤ z2CapKick c n_max`)**: conditioned on
`cubbyLoad ≤ 6 * cubbySize n_max`, every `(f, cl, r)` slot receives at most `z2CapKick c n_max`
items outside `1 / (64 * n_max ^ (cEff c + 3))` (holds for all `U`, deriving `#Z_pot ≤ 6 * n_max`
from the cubby load bound). -/
theorem toOuterMeasure_sPrefMaxLoad_gt_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z_pot : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max) ∧
        ∃ f cl r, z2CapKick c n_max < sPrefLoad c U n_max θ Z_pot f cl r} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  refine toOuterMeasure_seed2_sPrefLoad_le (M := 6) hth (by decide) (z2CapKick_le_kIndepKick hth)
    (fun _ _ => Z_pot) (fun ld => ∃ f cl r, z2CapKick c n_max < ld f cl r)
    (fun ld hld ⟨f, cl, r, hgt⟩ => by
      have h2 := hld f cl r
      have hz2 : 2 ≤ z2CapKick c n_max :=
        (by wram_omega : 2 ≤ bktCapKick n_max).trans (bktCapKick_le_z2CapKick hth)
      omega)
    (fun _ e ⟨f, cl, r, hgt⟩ =>
      ⟨f, cl, (e f cl).symm r, by simpa only [Equiv.apply_symm_apply] using hgt⟩)
    fun {α W} _ Zfc uSlot huSlot inPre hcard _ hinj {Bot} _ H hh S hS => ?_
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let r := z2CapKick c n_max
  let D := n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4))
  have hfac : 6 ^ r * D ≤ r.factorial :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      ((by ring : 2 * (6 ^ r * D) = 512 * 6 ^ r * n_max ^ (SuccinctWhp.cEff c + 5)).le.trans
        (factorial_z2CapKick_ge hth))
  refine dens_union_le_inv_256 (M := n_max) hn_pos
    (Finset.univ : Finset ((Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) ×
      Fin (cubbySize n_max)))
    (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      exact numFac_mul_cubbies_mul_cubbySize_le n_max)
    S (fun ⟨⟨f, cl⟩, s⟩ => {t : Bot | r ≤ #{z ∈ (Zfc f cl).image inPre |
      hashHitIndicator uSlot (Zfc f cl) inPre s z (H t z)}})
    (fun t ht => by
      obtain ⟨f, cl, s, hgt⟩ := hS t ht
      dsimp only at hgt
      rw [hashLoad_restrict_eq_card_hit uSlot (Zfc f cl) inPre
        (fun u₁ _ u₂ _ => hinj u₁ u₂)] at hgt
      exact ⟨((f, cl), s), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩⟩)
    fun ⟨⟨f, cl⟩, s⟩ _ => ?_
  simpa only [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    dens_cubby_hashHit_ge_le (D := D) (by positivity) hfac uSlot huSlot (Zfc f cl) (hcard f cl)
      inPre (fun u₁ _ u₂ _ => hinj u₁ u₂) hh s

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
