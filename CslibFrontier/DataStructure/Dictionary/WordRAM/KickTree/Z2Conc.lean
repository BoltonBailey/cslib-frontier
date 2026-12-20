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
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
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

private theorem z2Pair_pack_lt {c n_max f sb : ℕ} (hth : kickThreshold c ≤ n_max)
    (hf : f < SuccinctWhp.numBucketsWhp n_max) (hsb : sb < 2 ^ z2SubBits n_max) :
    f ||| (sb <<< SuccinctWhp.bWhp n_max) < numZ2Buckets n_max := by
  have hf' : f < 2 ^ SuccinctWhp.bWhp n_max := hf
  rw [Nat.or_shiftLeft_eq_add_mul hf']
  have heq : numZ2Buckets n_max = 2 ^ SuccinctWhp.bWhp n_max * 2 ^ z2SubBits n_max := by
    unfold numZ2Buckets
    rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]
  rw [heq]
  nlinarith

private def z2Pair_equiv_bucket {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (2 ^ z2SubBits n_max) ≃
      Fin (numZ2Buckets n_max) :=
  { toFun := fun ⟨f, sb⟩ =>
      ⟨f.val ||| (sb.val <<< SuccinctWhp.bWhp n_max), z2Pair_pack_lt hth f.isLt sb.isLt⟩
    invFun := fun b =>
      ⟨⟨b.val % 2 ^ SuccinctWhp.bWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
       ⟨b.val / 2 ^ SuccinctWhp.bWhp n_max, by
        have hmul : numZ2Buckets n_max = 2 ^ SuccinctWhp.bWhp n_max * 2 ^ z2SubBits n_max := by
          unfold numZ2Buckets
          rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]
        exact Nat.div_lt_of_lt_mul (hmul ▸ b.isLt)⟩⟩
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

private theorem z2CubeSum_eq_sum_pairs {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (Z2_set : Finset (Fin U)) :
    z2CubeSum c U n_max θ Z2_set =
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
        let m := #{u ∈ Z2_set | (encodeKey c U n_max θ u).fac = f.val ∧
          (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) = sb.val}
        if 2 ≤ m then bktTableCells m else 0 := by
  unfold z2CubeSum
  rw [Fintype.sum_equiv (z2Pair_equiv_bucket hth).symm _
      (fun p =>
        if 2 ≤ #{u ∈ Z2_set | z2BucketOf c U n_max θ u = z2Pair_equiv_bucket hth p}
        then bktTableCells #{u ∈ Z2_set | z2BucketOf c U n_max θ u = z2Pair_equiv_bucket hth p}
        else 0)
      (fun b => by
        simp only [z2Load, Equiv.apply_symm_apply]
        congr 1),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun sb _ => ?_
  have hload :
      #{u ∈ Z2_set | z2BucketOf c U n_max θ u = z2Pair_equiv_bucket hth (f, sb)} =
      #{u ∈ Z2_set | (encodeKey c U n_max θ u).fac = f.val ∧
        (z2HashOf c U n_max θ u &&& (2 ^ z2SubBits n_max - 1)) = sb.val} :=
    congrArg Finset.card (Finset.filter_congr fun u _ => z2BucketOf_eq_pair_iff hth θ u f sb)
  rw [hload]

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

private theorem pow_mul_le_factorial {q r : ℕ} (h18 : 18 * 2 ^ q ≤ r) :
    6 ^ r * 2 ^ (q * r) ≤ r.factorial := by
  have h1 : (6 * 2 ^ q) ^ r * 3 ^ r ≤ 3 ^ r * r.factorial :=
    calc (6 * 2 ^ q) ^ r * 3 ^ r = ((6 * 2 ^ q) * 3) ^ r := (Nat.mul_pow _ 3 r).symm
      _ = (18 * 2 ^ q) ^ r := by ring_nf
      _ ≤ r ^ r := Nat.pow_le_pow_left h18 r
      _ ≤ 3 ^ r * r.factorial := Nat.pow_self_le_three_pow_mul_factorial r
  have h2 : (6 * 2 ^ q) ^ r ≤ r.factorial :=
    Nat.le_of_mul_le_mul_right (h1.trans_eq (Nat.mul_comm _ _)) (pow_pos (by decide) r)
  rwa [Nat.mul_pow, ← Nat.pow_mul] at h2

private theorem factorial_z2CapKick_ge {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    512 * 6 ^ z2CapKick c n_max * n_max ^ (SuccinctWhp.cEff c + 5) ≤
      (z2CapKick c n_max).factorial := by
  obtain ⟨h18_le, hexp_ge⟩ := factorial_z2CapKick_exp_ge hth
  let lg := Nat.log 2 n_max
  let q := Nat.log 2 lg / 2 - 4
  let r := z2CapKick c n_max
  have hr_fac : 6 ^ r * 2 ^ (q * r) ≤ r.factorial := pow_mul_le_factorial h18_le
  have h512 : 512 * n_max ^ (SuccinctWhp.cEff c + 5) ≤ 2 ^ (q * r) := by
    change 9 + (SuccinctWhp.cEff c + 5) * (lg + 1) ≤ q * r at hexp_ge
    have : n_max ≤ 2 ^ (lg + 1) := by nat_log
    nat_log
  exact ((by ring : 512 * 6 ^ r * n_max ^ (SuccinctWhp.cEff c + 5) =
      6 ^ r * (512 * n_max ^ (SuccinctWhp.cEff c + 5))).le.trans
    (Nat.mul_le_mul_left (6 ^ r) h512)).trans hr_fac

private theorem expect_boole_eq_fin {SB : ℕ} (hSB : 0 < SB) (sb : Fin SB) :
    (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) = (1 : ℝ) / SB := by
  have : Nonempty (Fin SB) := ⟨⟨0, hSB⟩⟩
  simp

private theorem two_pow_z2SubBits_eq (n_max : ℕ) :
    2 ^ z2SubBits n_max = 4 * (slabScale n_max) ^ 10 := by
  unfold z2SubBits slabScale
  rw [Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm 10]
  ring

private theorem numFac_mul_z2Sub_eq {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    SuccinctWhp.numBucketsWhp n_max * 2 ^ z2SubBits n_max = numZ2Buckets n_max := by
  unfold SuccinctWhp.numBucketsWhp numZ2Buckets
  rw [← Nat.pow_add, facBits_add_z2SubBits_eq hth]

private theorem z2Overflow_per_dens_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U))
    (facFn : Fin U → Fin (SuccinctWhp.numBucketsWhp n_max))
    (hfac_le : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10)
    (H : Bot₂₄ → Z2_set → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (sb : Fin (2 ^ z2SubBits n_max)) :
    (dens ({t : Bot₂₄ | z2CapKick c n_max <
        #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}} : Finset Bot₂₄) : ℝ) ≤
      1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  classical
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let SB := 2 ^ z2SubBits n_max
  let r := z2CapKick c n_max
  have hSB_pos : 0 < SB := Nat.two_pow_pos _
  let R := Z2_set.attach.filter fun u => facFn u.val = f
  have hmean : ∑ _u ∈ R, (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) ≤ 1 := by
    have hcardR : #R ≤ 4 * (slabScale n_max) ^ 10 := by
      have h := hfac_le f
      rwa [← Finset.attach_map_val (s := Z2_set), Finset.filter_map, Finset.card_map] at h
    rw [Finset.sum_congr rfl fun _ _ => expect_boole_eq_fin hSB_pos sb, Finset.sum_const,
      nsmul_eq_mul, mul_one_div, div_le_one (Nat.cast_pos.mpr hSB_pos)]
    dsimp only [SB]
    rw [two_pow_z2SubBits_eq n_max]
    exact_mod_cast hcardR
  have hhit := dens_card_hit_ge_le hh_ind R (fun _ y => y = sb) hmean
  have hsub : ({t : Bot₂₄ | r < #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}} :
      Finset Bot₂₄) ⊆ ({t : Bot₂₄ | r ≤ #{u ∈ R | H t u = sb}} : Finset Bot₂₄) := fun t ht => by
    rw [Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [show {u ∈ R | H t u = sb} = {u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb} by
      ext u
      simp [R, Finset.mem_filter]]
    omega
  have hnat : 2 * n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤ r.factorial :=
    ((by ring : _ = 512 * 1 * n_max ^ (SuccinctWhp.cEff c + 5)).le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))))).trans
      (factorial_z2CapKick_ge hth)
  exact (((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans
    ((le_div_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr
      (hhit.trans (by rw [one_pow])))).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnat))

private theorem z2Overflow_bot_dens_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U))
    (facFn : Fin U → Fin (SuccinctWhp.numBucketsWhp n_max))
    (hfac_le : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10)
    (H : Bot₂₄ → Z2_set → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H) :
    (dens ({t : Bot₂₄ | ¬ ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max))
      (sb : Fin (2 ^ z2SubBits n_max)),
      #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb} ≤ z2CapKick c n_max} :
      Finset Bot₂₄) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let F := SuccinctWhp.numBucketsWhp n_max
  let SB := 2 ^ z2SubBits n_max
  have hFSB_le : F * SB ≤ 2 * n_max :=
    (numFac_mul_z2Sub_eq hth).symm ▸ numZ2Buckets_le_two_mul hth
  refine ((NNRat.cast_le (K := ℝ)).mpr ((Finset.dens_le_dens (t :=
      (Finset.univ : Finset (Fin F × Fin SB)).biUnion fun ⟨f, sb⟩ =>
        {t : Bot₂₄ | z2CapKick c n_max <
          #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}}) fun t ht => by
      have h2 := (Finset.mem_filter.mp ht).2
      push Not at h2
      obtain ⟨f, sb, hgt⟩ := h2
      exact Finset.mem_biUnion.mpr ⟨(f, sb), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩).trans
      Finset.dens_biUnion_le)).trans ?_
  rw [NNRat.cast_sum]
  calc _ ≤ ((F * SB : ℕ) : ℝ) *
          (1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        (Finset.sum_le_sum fun ⟨f, sb⟩ _ =>
          z2Overflow_per_dens_le hth Z2_set facFn hfac_le H hh_ind f sb).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul])
    _ ≤ (2 * (n_max : ℝ)) *
          (1 / (2 * (n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) := by
        gcongr
        exact_mod_cast hFSB_le
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by field_simp

/-- Above `kickThreshold c`, Zone-2 salt `3 < 2 ^ bCharWhp n_max` and
`z2SubBits n_max ≤ bCharWhp n_max`. -/
theorem z2_seed_bits_cond {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    3 < 2 ^ SuccinctWhp.bCharWhp n_max ∧ z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max := by
  have hell := sixtyFive_le_logLogFactor hth
  have h640 := bCharWhp_ge_mul_ell hth
  have hs3 : 3 < 2 ^ SuccinctWhp.bCharWhp n_max :=
    lt_of_lt_of_le (by decide : 3 < 2 ^ 4) (Nat.pow_le_pow_right two_pos (by omega))
  have hsub_le_b : z2SubBits n_max ≤ SuccinctWhp.bCharWhp n_max := by wram_omega
  exact ⟨hs3, hsub_le_b⟩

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
  classical
  let facFn (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ₀ u).fac, (valid_encodeKey hth θ₀ u).1⟩
  have hfac' : ∀ f, #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10 := fun f =>
    (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => by
      simp [facFn, Fin.ext_iff]))).trans (hfac f)
  have hk_le : z2CapKick c n_max ≤ kIndepKick n_max :=
    (z2CapKick_le_slabScale_sq hth).trans
      (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide))
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  let W₂₄ := Z2_set.image toW0
  let Bad24 (h : Unit × W₂₄ → Fin (2 ^ z2SubBits n_max)) : Prop :=
    ¬ ∀ f sb, #{u ∈ Z2_set.attach | facFn u.val = f ∧
      h ((), ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩) = sb} ≤ z2CapKick c n_max
  refine (MeasureTheory.measure_mono fun s24 hs24 => ?_).trans
    (toOuterMeasure_singleSeed_of_bot_dens_le hth hk_le hsub_le_b
      (fun (_ : Unit) => ⟨3, hs3⟩) (fun _ _ _ => rfl) W₂₄
      (Finset.card_image_le.trans (hZ2.trans (by omega))) Bad24 fun {Bot} _ H hh_ind _ => by
        convert z2Overflow_bot_dens_le hth Z2_set facFn hfac'
          (fun t u => H t ((), ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩))
          (hh_ind.comp (e := fun u : Z2_set =>
            ((), ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩))
            (fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun x => x.2.val.val) h)))) using 3
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad24])
  intro hall
  refine hs24 fun b => ?_
  obtain ⟨⟨f, sb⟩, rfl⟩ := (z2Pair_equiv_bucket hth).surjective b
  exact (card_z2Pair_update_eq hth θ₀ s24 Z2_set f sb).le.trans (hall f sb)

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
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update 24 _ fun θ₀ => ?_
  by_cases hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10
  · refine (MeasureTheory.measure_mono fun s24 hs24 => ?_).trans
      (toOuterMeasure_z2BucketOverflow_seed24_le hth θ₀ (Z2Of θ₀) (hZ2 θ₀) hfac)
    simp only [Set.mem_ofPred] at hs24 ⊢
    rw [← hinv24 θ₀ s24]
    exact hs24.2
  · have hemp : {s24 : SingleKickSeed c U n_max | Function.update θ₀ 24 s24 ∈
        {θ | (∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
            #{u ∈ Z2Of θ | (encodeKey c U n_max θ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10) ∧
          ¬ ∀ b : Fin (numZ2Buckets n_max),
            #{u ∈ Z2Of θ | z2BucketOf c U n_max θ u = b} ≤ z2CapKick c n_max}} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun s24 ⟨hf, _⟩ => hfac fun f => ?_
      rw [hinv24 θ₀ s24] at hf
      refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans (hf f)
      rw [encodeKey_update_eq (j := 24) (by decide) θ₀ s24 u]
    rw [hemp, MeasureTheory.measure_empty]
    exact zero_le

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

private theorem expect_z2Cube_fac_le {Bot₂₄ α : Type*} [Fintype Bot₂₄] {SB kIndep : ℕ}
    (hSB_pos : 0 < SB) (hk3 : 3 ≤ kIndep) (B : Finset α) (hB : #B ≤ SB)
    (H : Bot₂₄ → B → Fin SB) (hh : IsKWiseIndependentHash kIndep H) :
    𝔼 t : Bot₂₄, ((∑ sb : Fin SB,
      let m := #{u ∈ B.attach | H t u = sb}
      if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤ 160 * (SB : ℝ) := by
  classical
  have : Nonempty Bot₂₄ := hh.nonempty
  have hmean (sb : Fin SB) :
      ∑ _u ∈ B.attach, (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) ≤ 1 := by
    have hp : ∀ _u ∈ B.attach, (𝔼 y : Fin SB, if y = sb then (1 : ℝ) else 0) = (1 : ℝ) / SB :=
      fun _ _ => expect_boole_eq_fin hSB_pos sb
    rw [Finset.sum_congr rfl hp, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one_div,
      div_le_one (Nat.cast_pos.mpr hSB_pos)]
    exact_mod_cast hB
  have hper (sb : Fin SB) : 𝔼 t : Bot₂₄, ((let m := #{u ∈ B.attach | H t u = sb}
      if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤ 160 := by
    have hpt (t : Bot₂₄) : ((let m := #{u ∈ B.attach | H t u = sb}
        if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤
        192 * (((#{u ∈ B.attach | H t u = sb}).choose 3 : ℕ) : ℝ) +
          256 * (((#{u ∈ B.attach | H t u = sb}).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast bktTableCells_le_choose (#{u ∈ B.attach | H t u = sb})
    refine (Finset.expect_le_expect fun t _ => hpt t).trans ?_
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
    have hc3 := expect_choose_hit_le (hh.mono hk3) B.attach (fun _ y => y = sb) (hmean sb)
    have hc2 := expect_choose_hit_le (hh.mono (by omega : 2 ≤ kIndep)) B.attach
      (fun _ y => y = sb) (hmean sb)
    norm_num [Nat.factorial] at hc3 hc2
    linarith
  simp_rw [Nat.cast_sum]
  rw [Finset.expect_sum_comm]
  calc ∑ sb : Fin SB, 𝔼 t : Bot₂₄, _ ≤ ∑ _sb : Fin SB, (160 : ℝ) :=
        Finset.sum_le_sum fun sb _ => hper sb
    _ = 160 * (SB : ℝ) := by simp [Finset.sum_const, mul_comm]

private theorem z2CubeSumTrunc_budget_nat {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let SB : ℕ := 2 ^ z2SubBits n_max
    let rCap : ℕ := z2CapKick c n_max
    let D : ℕ := 32 * rCap ^ 2 * SB
    960 * (mConc c n_max : ℝ) * (D : ℝ) ≤ 9216 * (numZ2Buckets n_max : ℝ) := by
  intro SB rCap D
  let F : ℕ := SuccinctWhp.numBucketsWhp n_max
  have hF_ge : 320 * mConc c n_max * rCap ^ 2 ≤ F := by
    have hm_sq := mConc_scaled_le_slabScale_sq hth (k := 256000000) (by decide)
    have hr_sq := z2CapKick_le_slabScale_sq hth
    have h640 := bCharWhp_ge_mul_ell hth
    have hL6_F : (slabScale n_max) ^ 6 ≤ F := by
      have hbw : 6 * Dynamic.logLogFactor n_max ≤ SuccinctWhp.bWhp n_max := by wram_omega
      exact (Nat.pow_le_pow_right two_pos hbw).trans_eq' (by
        simp [slabScale, ← Nat.pow_mul, Nat.mul_comm _ 6])
    calc 320 * mConc c n_max * rCap ^ 2
        ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 4 :=
          Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left hr_sq 2).trans_eq (by ring))
      _ = (slabScale n_max) ^ 6 := by ring
      _ ≤ F := hL6_F
  have h1 : 960 * mConc c n_max * (32 * rCap ^ 2) ≤ 9216 * F :=
    (le_of_eq (by ring)).trans
      ((Nat.mul_le_mul_left 96 hF_ge).trans (Nat.mul_le_mul_right F (by decide)))
  calc 960 * (mConc c n_max : ℝ) * (D : ℝ)
      = (960 * (mConc c n_max : ℝ) * (32 * (rCap : ℝ) ^ 2)) * (SB : ℝ) := by
        dsimp only [D]
        push_cast
        ring
    _ ≤ (9216 * (F : ℝ)) * (SB : ℝ) :=
        mul_le_mul_of_nonneg_right
          (by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
            (Nat.cast_le (α := ℝ).mpr h1))
          (Nat.cast_nonneg _)
    _ = 9216 * (numZ2Buckets n_max : ℝ) := by
        rw [mul_assoc, ← Nat.cast_mul,
          show F * SB = numZ2Buckets n_max from numFac_mul_z2Sub_eq hth]

private theorem z2CubeSumTrunc_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let SB : ℕ := 2 ^ z2SubBits n_max
    let rCap : ℕ := z2CapKick c n_max
    let D : ℕ := 32 * rCap ^ 2 * SB
    let μ : ℝ := ((160 : ℝ) * (numZ2Buckets n_max : ℝ)) / (D : ℝ)
    let a : ℝ := ((96 : ℝ) * (numZ2Buckets n_max : ℝ)) / (D : ℝ)
    0 < D ∧ 0 < a ∧ a ≤ μ ∧ 6 * (mConc c n_max : ℝ) * μ ≤ a ^ 2 := by
  intro SB rCap D μ a
  have hr_pos : 0 < rCap := by
    dsimp only [rCap]
    unfold z2CapKick
    positivity
  have hD_pos : 0 < D := by
    dsimp only [D, SB]
    positivity
  have hnum_pos : 0 < numZ2Buckets n_max := Nat.two_pow_pos _
  refine ⟨hD_pos, by positivity, by
    dsimp only [a, μ]
    gcongr
    norm_num, ?_⟩
  dsimp only [μ, a]
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc 6 * (mConc c n_max : ℝ) * ((160 : ℝ) * (numZ2Buckets n_max : ℝ) / D) * D ^ 2
      = 960 * (mConc c n_max : ℝ) * (D : ℝ) * (numZ2Buckets n_max : ℝ) := by
        field_simp
        ring
    _ ≤ 9216 * (numZ2Buckets n_max : ℝ) * (numZ2Buckets n_max : ℝ) :=
        mul_le_mul_of_nonneg_right (z2CubeSumTrunc_budget_nat hth) (by positivity)
    _ = ((96 : ℝ) * (numZ2Buckets n_max : ℝ)) ^ 2 := by ring

private theorem z2CubeRaw_le_cap {α : Type*} {SB rCap : ℕ} (B : Finset α)
    (hB : #B ≤ SB) (ρ : B → Fin SB) :
    (∑ sb : Fin SB, let m_b := #{u ∈ B.attach | ρ u = sb}
      if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0) ≤ 32 * rCap ^ 2 * SB := by
  have hsum : ∑ sb : Fin SB, #{u ∈ B.attach | ρ u = sb} = #B := by
    have heq := Finset.card_eq_sum_card_fiberwise (f := fun u : B => ρ u)
      (s := B.attach) (t := (Finset.univ : Finset (Fin SB)))
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    rw [Finset.card_attach] at heq
    exact heq.symm
  calc (∑ sb : Fin SB, let m_b := #{u ∈ B.attach | ρ u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0)
      ≤ ∑ sb : Fin SB, 32 * rCap ^ 2 * #{u ∈ B.attach | ρ u = sb} :=
        Finset.sum_le_sum fun sb _ => by
          dsimp only
          split_ifs with hcond
          · refine (bktTableCells_bounds (by omega)).2.trans ?_
            rw [show 32 * (#{u ∈ B.attach | ρ u = sb}) ^ 3 =
              32 * (#{u ∈ B.attach | ρ u = sb}) ^ 2 * #{u ∈ B.attach | ρ u = sb} by ring]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hcond.2 2))
          · exact Nat.zero_le _
    _ = 32 * rCap ^ 2 * #B := by rw [← Finset.mul_sum, hsum]
    _ ≤ 32 * rCap ^ 2 * SB := Nat.mul_le_mul_left _ hB

private theorem z2CubeScore_sum_expect_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    {Z2_set : Finset (Fin U)} {F SB rCap D : ℕ} (hSB_pos : 0 < SB)
    (hFSB_eq : F * SB = numZ2Buckets n_max)
    (B_f : Fin F → Finset Z2_set) (hB_card : ∀ f, #(B_f f) ≤ SB)
    (H : Bot₂₄ → Z2_set → Fin SB)
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max * (4 * (slabScale n_max) ^ 10)) H) :
    ∑ f : Fin F, 𝔼 t : Bot₂₄,
      ((∑ sb : Fin SB, let m_b := #{u ∈ (B_f f).attach | (B_f f).restrict (H t) u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0 : ℕ) : ℝ) / (D : ℝ) ≤
      (160 * numZ2Buckets n_max : ℝ) / (D : ℝ) := by
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have hk3 : 3 ≤ 2 * mConc c n_max * (4 * (slabScale n_max) ^ 10) := by
    have hmc := one_le_mConc c n_max
    have hsl := slabScale_pos n_max
    have hpow : 1 ≤ (slabScale n_max) ^ 10 := one_le_pow₀ (by omega)
    nlinarith
  have hper (f : Fin F) : 𝔼 t : Bot₂₄,
      ((∑ sb : Fin SB, let m_b := #{u ∈ (B_f f).attach | (B_f f).restrict (H t) u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0 : ℕ) : ℝ) ≤ 160 * (SB : ℝ) :=
    (Finset.expect_le_expect fun t _ => Nat.cast_le.mpr (Finset.sum_le_sum fun sb _ => by
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact Nat.zero_le _
      · exact le_rfl)).trans
      (expect_z2Cube_fac_le hSB_pos hk3 (B_f f) (hB_card f)
        (fun t u => H t u.val) (hh_ind.comp (fun _ _ h => Subtype.ext h)))
  simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← Finset.sum_mul, ← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun f _ => hper f)
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hFSB_eq]
  push_cast
  ring_nf

private theorem z2CubeRaw_sum_restrict_eq {α : Type*} {F SB rCap : ℕ}
    (Z : Finset α) (facFn : α → Fin F) (H : Z → Fin SB)
    (B_f : Fin F → Finset Z) (hB : ∀ f z, z ∈ B_f f ↔ facFn z.val = f) :
    ∑ f : Fin F, (∑ sb : Fin SB,
        let m_b := #{u ∈ (B_f f).attach | (B_f f).restrict H u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0) =
      ∑ f : Fin F, ∑ sb : Fin SB, let m_b := #{u ∈ Z.attach | facFn u.val = f ∧ H u = sb}
        if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0 := by
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun sb _ => ?_
  have hcard : #{u ∈ (B_f f).attach | (B_f f).restrict H u = sb} =
      #{u ∈ Z.attach | facFn u.val = f ∧ H u = sb} :=
    Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        (hB f u.val).mp u.property, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      fun u hu =>
        ⟨⟨u, (hB f u).mpr (Finset.mem_filter.mp hu).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hu).2.2⟩, rfl⟩
  simp only [hcard]

private theorem z2CubeSumTrunc_bot_dens_le {Bot₂₄ : Type*} [Fintype Bot₂₄] {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z2_set : Finset (Fin U))
    (facFn : Fin U → Fin (SuccinctWhp.numBucketsWhp n_max))
    (hfac_le : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2_set | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10)
    (H : Bot₂₄ → Z2_set → Fin (2 ^ z2SubBits n_max))
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max * (4 * (slabScale n_max) ^ 10)) H) :
    (dens ({t : Bot₂₄ | 256 * numZ2Buckets n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
        let m_b := #{u ∈ Z2_set.attach | facFn u.val = f ∧ H t u = sb}
        if 2 ≤ m_b ∧ m_b ≤ z2CapKick c n_max then bktTableCells m_b else 0} :
      Finset Bot₂₄) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty Bot₂₄ := hh_ind.nonempty
  have : Nonempty (Fin (2 ^ z2SubBits n_max)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let F := SuccinctWhp.numBucketsWhp n_max
  let SB := 2 ^ z2SubBits n_max
  let rCap := z2CapKick c n_max
  let D := 32 * rCap ^ 2 * SB
  let B_f (f : Fin F) : Finset Z2_set := Z2_set.attach.filter fun u => facFn u.val = f
  have hB_card : ∀ f ∈ (Finset.univ : Finset (Fin F)), #(B_f f) ≤ 4 * (slabScale n_max) ^ 10 :=
    fun f _ => by
      have h := hfac_le f
      rwa [← Finset.attach_map_val (s := Z2_set), Finset.filter_map, Finset.card_map] at h
  have hB_disj : ((Finset.univ : Finset (Fin F)) : Set (Fin F)).Pairwise
      fun f₁ f₂ => Disjoint (B_f f₁) (B_f f₂) := fun f₁ _ f₂ _ hne =>
    Finset.disjoint_left.mpr fun u hu₁ hu₂ =>
      hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  let raw (f : Fin F) (ρ : B_f f → Fin SB) : ℕ :=
    ∑ sb : Fin SB, let m_b := #{u ∈ (B_f f).attach | ρ u = sb}
      if 2 ≤ m_b ∧ m_b ≤ rCap then bktTableCells m_b else 0
  obtain ⟨hD_pos, ha_pos, haμ, h6⟩ := z2CubeSumTrunc_moment_budget hth
  let score (f : Fin F) (ρ : B_f f → Fin SB) : ℝ := (raw f ρ : ℝ) / (D : ℝ)
  have hmean := z2CubeScore_sum_expect_le (Nat.two_pow_pos _) (numFac_mul_z2Sub_eq hth)
    (rCap := rCap) (D := D) B_f
    (fun f => (hB_card f (Finset.mem_univ _)).trans_eq (two_pow_z2SubBits_eq n_max).symm) H hh_ind
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh_ind le_rfl
    Finset.univ B_f hB_card hB_disj score
    (fun f _ ρ => ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hD_pos)).mpr (by
      exact_mod_cast z2CubeRaw_le_cap (B_f f)
        ((hB_card f (Finset.mem_univ _)).trans_eq (two_pow_z2SubBits_eq n_max).symm) ρ)⟩)
    hmean ha_pos haμ h6
  refine ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun t ht => ?_)).trans
    (hconc.trans ((two_mul_half_pow_mConc_le hth).trans (inv_256_pow_five_le_four hth)))
  rw [Finset.mem_filter] at ht ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hsum_eq := z2CubeRaw_sum_restrict_eq (rCap := rCap) Z2_set facFn (H t) B_f (fun f z => by
    simp only [B_f, Finset.mem_filter, Finset.mem_attach, true_and])
  dsimp only [score, raw]
  change (160 * numZ2Buckets n_max : ℝ) / (D : ℝ) + (96 * numZ2Buckets n_max : ℝ) / (D : ℝ) < _
  rw [← add_div, ← Finset.sum_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hD_pos),
    show (160 * numZ2Buckets n_max : ℝ) + 96 * numZ2Buckets n_max =
      ((256 * numZ2Buckets n_max : ℕ) : ℝ) by
        push_cast
        ring, ← Nat.cast_sum, hsum_eq]
  exact_mod_cast ht.2

private theorem z2CubeSumTrunc_mem_bad24 {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ₀ : KickSeedPrefix c U n_max 32) (s24 : SingleKickSeed c U n_max)
    (Z2_set : Finset (Fin U))
    (hovf : ∀ b : Fin (numZ2Buckets n_max),
      #{u ∈ Z2_set | z2BucketOf c U n_max (Function.update θ₀ 24 s24) u = b} ≤ z2CapKick c n_max)
    (hgt : 256 * numZ2Buckets n_max < z2CubeSum c U n_max (Function.update θ₀ 24 s24) Z2_set) :
    256 * numZ2Buckets n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
        let m_b := #{u ∈ Z2_set.attach |
          (⟨(encodeKey c U n_max θ₀ u.val).fac, (valid_encodeKey hth θ₀ u.val).1⟩ :
            Fin (SuccinctWhp.numBucketsWhp n_max)) = f ∧
          maskSaltedSeed24 s24 (z2_seed_bits_cond hth).1 (toW0 u.val) = sb}
        if 2 ≤ m_b ∧ m_b ≤ z2CapKick c n_max then bktTableCells m_b else 0 := by
  rw [z2CubeSum_eq_sum_pairs hth] at hgt
  refine hgt.trans_le (Nat.le_of_eq (Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun sb _ => ?_))
  have hfilt : #{u ∈ Z2_set | (encodeKey c U n_max (Function.update θ₀ 24 s24) u).fac = f.val ∧
        (z2HashOf c U n_max (Function.update θ₀ 24 s24) u &&& (2 ^ z2SubBits n_max - 1)) =
          sb.val} =
      #{u ∈ Z2_set | z2BucketOf c U n_max (Function.update θ₀ 24 s24) u =
        z2Pair_equiv_bucket hth (f, sb)} :=
    congrArg Finset.card (Finset.filter_congr fun u _ =>
      (z2BucketOf_eq_pair_iff hth _ u f sb).symm)
  have hcard := hfilt.trans (card_z2Pair_update_eq hth θ₀ s24 Z2_set f sb)
  have hcap := hfilt.le.trans (hovf (z2Pair_equiv_bucket hth (f, sb)))
  rw [← hcard]
  simp only [hcap, and_true]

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
  classical
  obtain ⟨hs3, hsub_le_b⟩ := z2_seed_bits_cond hth
  refine toOuterMeasure_kickSeed_of_bot_dens_le hth
    (mConc_mul_scale_pow_le_kIndepKick hth (a := 4) (p := 10) (by decide) (by decide))
    hsub_le_b 24
    (fun (_ : Unit) => ⟨3, hs3⟩) (fun _ _ _ => rfl) _ fun θ₀ => ?_
  by_cases hfac : ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      #{u ∈ Z2Of θ₀ | (encodeKey c U n_max θ₀ u).fac = f.val} ≤ 4 * (slabScale n_max) ^ 10
  · let facFn (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
      ⟨(encodeKey c U n_max θ₀ u).fac, (valid_encodeKey hth θ₀ u).1⟩
    have hfac' : ∀ f, #{u ∈ Z2Of θ₀ | facFn u = f} ≤ 4 * (slabScale n_max) ^ 10 := fun f =>
      (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => by
        simp [facFn, Fin.ext_iff]))).trans (hfac f)
    let W₂₄ := (Z2Of θ₀).image toW0
    let Bad24 (h : Unit × W₂₄ → Fin (2 ^ z2SubBits n_max)) : Prop :=
      256 * numZ2Buckets n_max <
        ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ sb : Fin (2 ^ z2SubBits n_max),
          let m_b := #{u ∈ (Z2Of θ₀).attach | facFn u.val = f ∧
            h ((), ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩) = sb}
          if 2 ≤ m_b ∧ m_b ≤ z2CapKick c n_max then bktTableCells m_b else 0
    refine ⟨W₂₄, Bad24, Finset.card_image_le.trans ((hZ2 θ₀).trans (by omega)),
      fun s24 ⟨_, hovf, hgt⟩ => ?_, fun {Bot} _ H hh_ind _ => ?_⟩
    · rw [hinv24 θ₀ s24] at hovf hgt
      exact z2CubeSumTrunc_mem_bad24 hth θ₀ s24 (Z2Of θ₀) hovf hgt
    · convert z2CubeSumTrunc_bot_dens_le hth (Z2Of θ₀) facFn hfac'
        (fun t u => H t ((), ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩))
        (hh_ind.comp (e := fun u : Z2Of θ₀ =>
          ((), ⟨toW0 u.val, Finset.mem_image_of_mem _ u.property⟩))
          (fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun x => x.2.val.val) h)))) using 3
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad24]
  · refine ⟨∅, fun _ => False, by simp, fun s24 ⟨hf, _, _⟩ => hfac fun f => ?_,
      fun {Bot} _ _ _ _ => by
        simp only [Finset.filter_false, Finset.dens_empty, NNRat.cast_zero]
        positivity⟩
    rw [hinv24 θ₀ s24] at hf
    refine (le_of_eq (congrArg Finset.card (Finset.filter_congr fun u _ => ?_))).trans (hf f)
    rw [encodeKey_update_eq (j := 24) (by decide) θ₀ s24 u]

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

private theorem z2CapKick_pow_div_factorial_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (6 : ℝ) ^ z2CapKick c n_max / ((z2CapKick c n_max).factorial : ℝ) ≤
      1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hfac_pos : (0 : ℝ) < ((z2CapKick c n_max).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ hfac_pos (by positivity), one_mul]
  exact_mod_cast (Nat.le_mul_of_pos_left _ (by decide : 1 ≤ 2)).trans
    ((by ring : 2 * (6 ^ z2CapKick c n_max * (n_max * (256 * n_max ^ (SuccinctWhp.cEff c + 4)))) =
      512 * 6 ^ z2CapKick c n_max * n_max ^ (SuccinctWhp.cEff c + 5)).le.trans
      (factorial_z2CapKick_ge hth))

private theorem sPrefMaxLoad_per_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z : Finset (Fin U)) (facFn cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (s : Fin (cubbySize n_max)) :
    (dens ({t2 : Bot₂ | z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = f.val ∧
      cLocalFn u.val = cl.val ∧
      (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) =
        s.val}} : Finset Bot₂) : ℝ) ≤
      1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) := by
  classical
  have : Nonempty Bot₂ := hh_ind.nonempty
  let K := cubbySize n_max
  let r := z2CapKick c n_max
  let uSlot (u : {v : Fin U // v ∈ Z}) : ℕ := uSlotOf n_max u.val
  let inPre (u : {v : Fin U // v ∈ Z}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
  let Zfc := Z.attach.filter fun u => facFn u.val = f.val ∧ cLocalFn u.val = cl.val
  let R := Zfc.image inPre
  have hinj : ∀ u₁ ∈ Zfc, ∀ u₂ ∈ Zfc, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂ :=
    fun u₁ _ u₂ _ hp hs =>
      Subtype.ext (hinj_uSlot u₁.val u₁.property u₂.val u₂.property (congrArg Subtype.val hp) hs)
  have hmean : ∑ z ∈ R,
      (𝔼 y : Fin K, if hashHitIndicator uSlot Zfc inPre s z y then (1 : ℝ) else 0) ≤ 6 := by
    have hcard_Zfc : #Zfc ≤ 6 * K := by
      have h := hcub_le f cl
      rwa [← Finset.attach_map_val (s := Z), Finset.filter_map, Finset.card_map] at h
    let s₂ : Fin (2 ^ cubbyExp n_max) := s
    change ∑ z ∈ Zfc.image inPre, (𝔼 y : Fin (2 ^ cubbyExp n_max),
      if hashHitIndicator uSlot Zfc inPre s₂ z y then (1 : ℝ) else 0) ≤ 6
    rw [sum_expect_hashHitIndicator_eq (kExp := cubbyExp n_max) uSlot
      (fun u => uSlotOf_lt n_max u.val) Zfc inPre hinj s₂]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))).mpr (by exact_mod_cast hcard_Zfc)
  have hhit := dens_card_hit_ge_le hh_ind R (fun z y => hashHitIndicator uSlot Zfc inPre s z y)
    hmean
  have hsub : ({t2 : Bot₂ | r < #{u ∈ Z.attach | facFn u.val = f.val ∧
      cLocalFn u.val = cl.val ∧ (uSlot u ^^^ (H t2 (inPre u)).val) = s.val}} :
      Finset Bot₂) ⊆ ({t2 : Bot₂ | r ≤ #{z ∈ R | hashHitIndicator uSlot Zfc inPre s z (H t2 z)}} :
      Finset Bot₂) := fun t2 ht2 => by
    rw [Finset.mem_filter] at ht2 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hashLoad_restrict_eq_card_hit uSlot Zfc inPre hinj (H t2) s,
      hashLoad_filter_and_eq uSlot Z.attach (fun u => facFn u.val = f.val)
        (fun u => cLocalFn u.val = cl.val) inPre (H t2) s]
    omega
  exact (((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens hsub)).trans
    ((le_div_iff₀' (Nat.cast_pos.mpr (Nat.factorial_pos r))).mpr hhit)).trans
    (z2CapKick_pow_div_factorial_le hth)

open Classical in
private theorem dens_filter_exists_three_le {Bot F Cf K : Type*}
    [Fintype Bot] [Fintype F] [Fintype Cf] [Fintype K]
    (P : Bot → F → Cf → K → Prop) :
    (dens ({t : Bot | ∃ f cl s, P t f cl s} : Finset Bot) : ℝ) ≤
      ∑ f : F, ∑ cl : Cf, ∑ s : K, (dens ({t : Bot | P t f cl s} : Finset Bot) : ℝ) := by
  have hsub : ({t : Bot | ∃ f cl s, P t f cl s} : Finset Bot) ⊆
      (Finset.univ : Finset (F × Cf × K)).biUnion fun p => {t : Bot | P t p.1 p.2.1 p.2.2} := by
    intro t ht
    obtain ⟨_, f, cl, s, hp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr
      ⟨(f, cl, s), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  calc (dens ({t : Bot | ∃ f cl s, P t f cl s} : Finset Bot) : ℝ)
      ≤ ∑ p : F × Cf × K, (dens ({t : Bot | P t p.1 p.2.1 p.2.2} : Finset Bot) : ℝ) :=
        ((NNRat.cast_le (K := ℝ)).mpr ((Finset.dens_le_dens hsub).trans
          Finset.dens_biUnion_le)).trans_eq (NNRat.cast_sum _ _)
    _ = ∑ f : F, ∑ cl : Cf, ∑ s : K, (dens ({t : Bot | P t f cl s} : Finset Bot) : ℝ) := by
        simp_rw [Fintype.sum_prod_type]

private theorem sPrefMaxLoad_bot_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z : Finset (Fin U)) (facFn cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (z2CapKick c n_max) H) :
    (dens ({t2 : Bot₂ | ∃ (f : Fin (SuccinctWhp.numBucketsWhp n_max))
        (cl : Fin (cubbiesPerFac n_max)) (s : Fin (cubbySize n_max)),
        z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^
            (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}} : Finset Bot₂) :
      ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  let F := SuccinctWhp.numBucketsWhp n_max
  let Cf := cubbiesPerFac n_max
  let K := cubbySize n_max
  let P (t2 : Bot₂) (f : Fin F) (cl : Fin Cf) (s : Fin K) : Prop :=
    z2CapKick c n_max < #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
      (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
  calc (dens _ : ℝ)
      ≤ ∑ f : Fin F, ∑ cl : Fin Cf, ∑ s : Fin K, (dens ({t2 : Bot₂ | P t2 f cl s} :
          Finset Bot₂) : ℝ) := by
        convert dens_filter_exists_three_le P
    _ ≤ ∑ _f : Fin F, ∑ _cl : Fin Cf, ∑ _s : Fin K,
          (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun cl _ => Finset.sum_le_sum fun s _ => by
          convert sPrefMaxLoad_per_dens_le hth Z facFn cLocalFn hcub_le inPreFn hinj_uSlot W₂
            hmem_W₂ H hh_ind f cl s
    _ = ((F * Cf * K : ℕ) : ℝ) *
          (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (n_max : ℝ) * (1 / ((n_max : ℝ) * (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)))) := by
        gcongr
        exact_mod_cast numFac_mul_cubbies_mul_cubbySize_le n_max
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
        field_simp

private theorem toOuterMeasure_sPrefMaxLoad_gt_le_of_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (Z_pot : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max) ∧
        ∃ f cl r, z2CapKick c n_max < sPrefLoad c U n_max θ Z_pot f cl r} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hs5 := bkt_hs5 hth
  have hk_le : z2CapKick c n_max ≤ kIndepKick n_max :=
    (z2CapKick_le_slabScale_sq hth).trans
      (Nat.pow_le_pow_right (slabScale_pos n_max) (by decide))
  let P01 (s0 s1 : SingleKickSeed c U n_max) : Prop :=
    ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z_pot | facOfSeed0 hs5 s0 u = f.val ∧ cLoc01Seed hs5 s0 s1 u = cl.val} ≤
        6 * cubbySize n_max
  have hZ_le : ∀ s0 s1, P01 s0 s1 → #Z_pot ≤ 8 * n_max := fun s0 s1 hp =>
    (card_le_mul_nMax_of_cubbyLoad_le hth s0 s1 Z_pot hp).trans (by omega)
  let Bad2 (s0 s1 : SingleKickSeed c U n_max)
      (h : {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ Z_pot.image (fun u =>
        (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)) : Prop :=
    ∃ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
      (s : Fin (cubbySize n_max)),
      z2CapKick c n_max < #{u ∈ Z_pot.attach | facOfSeed0 hs5 s0 u.val = f.val ∧
        cLoc01Seed hs5 s0 s1 u.val = cl.val ∧
        (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
          inPre01Seed_lt hth hkey s0 s1 u.val⟩,
          Finset.mem_image_of_mem _ u.property⟩).val) = s.val}
  refine (MeasureTheory.measure_mono fun θ h => ?_).trans
    (toOuterMeasure_seed2_of_bot_dens_le hth hkey hk_le (fun _ _ => Z_pot) P01 hZ_le Bad2
      (fun s0 s1 hp {Bot₂} _ H hh_ind _ => ?_))
  · obtain ⟨hcub, f, cl, r, hgt⟩ := h
    let s := (intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max))).symm r
    have hr : r = intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)) s :=
      (Equiv.apply_symm_apply _ _).symm
    refine ⟨fun f' cl' => ?_, f, cl, s, ?_⟩
    · rw [← cubbyLoad_eq_fac0_cLoc01 hth θ Z_pot f' cl']
      exact hcub f' cl'
    · rw [hr, sPrefLoad_intraNREquiv_eq hth hkey θ Z_pot f cl s] at hgt
      exact hgt
  · have hinj_pre := (inPre01Seed_disj_and_inj hth hkey s0 s1).2
    have hinj_u : ∀ u₁ ∈ Z_pot, ∀ u₂ ∈ Z_pot,
        (⟨inPre01Seed hs5 s0 s1 u₁, inPre01Seed_lt hth hkey s0 s1 u₁⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)) =
          ⟨inPre01Seed hs5 s0 s1 u₂, inPre01Seed_lt hth hkey s0 s1 u₂⟩ →
        uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂ := fun u₁ _ u₂ _ h1 h2 =>
      hinj_pre u₁ u₂ h1 h2
    convert sPrefMaxLoad_bot_dens_le hth Z_pot (facOfSeed0 hs5 s0) (cLoc01Seed hs5 s0 s1) hp
      (fun u => ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩)
      hinj_u _ (fun u hu => Finset.mem_image_of_mem _ hu) H hh_ind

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
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · exact toOuterMeasure_sPrefMaxLoad_gt_le_of_keyBits hth hkey Z_pot
  · have hemp : {θ : KickSeedPrefix c U n_max 32 |
        (∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max) ∧
        ∃ f cl r, z2CapKick c n_max < sPrefLoad c U n_max θ Z_pot f cl r} = ∅ :=
      Set.eq_empty_of_forall_notMem fun θ ⟨_, f, cl, r, hgt⟩ => by
        have h2 := sPrefLoad_le_two_of_lt_keyBits hth (not_le.mp hkey) θ Z_pot f cl r
        have hz2_ge : 2 ≤ z2CapKick c n_max := by
          unfold z2CapKick
          exact (by decide : 2 ≤ 4 * 7 * 4).trans
            (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (Nat.le_add_left 4 _))
        omega
    rw [hemp, MeasureTheory.measure_empty]
    exact zero_le

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
