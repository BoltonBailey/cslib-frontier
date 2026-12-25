/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SeedConc
public import CslibFrontier.Probability.KWiseIndependent.FallingMoment
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Bucket-Sizing, Two-Seed Conditioning, and `sPref` Helpers for `k`-Kick Trees

Shared internal building block used by
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.BucketConc`,
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.Z2Conc`, and
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.SaltConc`:

* Mini-table sizing and cell-sum bounds (`bktCapKick`, `bktTableExp`, `bktTableCells`,
  `bktTableCells_bounds`, `bktTableCells_le_choose`, `sum_bktTableCells_trunc_le`,
  `expect_sum_bktTableCells_le`) and large-regime scale bounds (`sixtyFive_le_logLogFactor`,
  `cEff_add_le_slabScale`, `inv_256_pow_five_le_four`, `toW0`,
  `numFac_mul_cubbies_mul_cubbySize_le`, `keyBits_lt_log_of_lt`).
* `(Seed 0, Seed 1)` pre-permutation maps and identities (`inPre01Seed`, `inPre01Seed_lt`,
  `inPre01Seed_disj_and_inj`, `evalSingleSeed_eq_evalSalted`, `encodeKey_sPref_eq_prePerm`,
  `sPrefBucket`, `sPrefLoad`, `cubbyLoad_eq_fac0_cLoc01`, `sPrefLoad_intraNREquiv_eq`, `uSlotOf`,
  `uSlotOf_lt`, `card_le_mul_nMax_of_cubbyLoad_le`, `sPrefLoad_le_two_of_lt_keyBits`), building on
  `bkt_hs5`, `cLoc01Seed`, and `encodeKey_cLocal_eq_cLoc01Seed` re-exported from `SeedConc`.
* Unified single-seed, `KickSeedPrefix`, and bottom-table tail reductions (`maskSaltedSeed2`,
  `evalSalted_goodTop_kWise`, `toOuterMeasure_singleSeed_of_bot_dens_le`,
  `toOuterMeasure_kickSeed_of_bot_dens_le`, `toOuterMeasure_seed2_of_bot_dens_le`,
  `dens_cubby_hashHit_ge_le`, `dens_sum_nat_restrict_gt_le`, `toOuterMeasure_seed2_sPrefLoad_le`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

attribute [local wram_arith] qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff cubbyExp

/-- Per-bucket router capacity `4 * Dynamic.logLogFactor n_max + 4`. -/
@[expose] def bktCapKick (n_max : ℕ) : ℕ :=
  4 * Dynamic.logLogFactor n_max + 4

/-- Base-2 logarithm `3 * ⌈log₂ (max m 2)⌉ + 2` of the salted intra-bucket mini-table size for a
bucket of `m` keys (`4 * m ^ 3 ≤ bktTableCells m ≤ 32 * m ^ 3` when `1 ≤ m`). -/
@[expose] def bktTableExp (m : ℕ) : ℕ :=
  3 * Nat.clog 2 (max m 2) + 2

/-- Power-of-two cell count `2 ^ bktTableExp m` of a salted intra-bucket mini-table. -/
@[expose] def bktTableCells (m : ℕ) : ℕ :=
  2 ^ bktTableExp m

/-- Cubic sizing bounds `4 * m ^ 3 ≤ bktTableCells m ≤ 32 * m ^ 3` for every `1 ≤ m`. -/
theorem bktTableCells_bounds {m : ℕ} (hm : 1 ≤ m) :
    4 * m ^ 3 ≤ bktTableCells m ∧ bktTableCells m ≤ 32 * m ^ 3 := by
  rcases hm.eq_or_lt with rfl | hm2
  · decide
  · unfold bktTableCells bktTableExp
    rw [max_eq_left hm2]
    exact ⟨by nat_log, by nat_log⟩

private theorem pow_three_le_choose : ∀ m : ℕ, 2 ≤ m → m ^ 3 ≤ 6 * m.choose 3 + 8 * m.choose 2
  | 0, hm => absurd hm (by decide)
  | 1, hm => absurd hm (by decide)
  | 2, _ => by decide
  | m + 3, _ => by
    have ih := pow_three_le_choose (m + 2) (by omega)
    have hc3 : (m + 3).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 :=
      Nat.choose_succ_succ (m + 2) 2
    have hc2 : (m + 3).choose 2 = (m + 2) + (m + 2).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (m + 2) 1
    have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      rfl
    nlinarith

/-- Cubic-to-falling-binomial cell bound for salted mini-tables. -/
theorem bktTableCells_le_choose (m : ℕ) :
    (if 2 ≤ m then bktTableCells m else 0) ≤ 192 * m.choose 3 + 256 * m.choose 2 := by
  split_ifs with hm
  · calc bktTableCells m ≤ 32 * m ^ 3 := (bktTableCells_bounds (by omega)).2
      _ ≤ 32 * (6 * m.choose 3 + 8 * m.choose 2) :=
          Nat.mul_le_mul_left 32 (pow_three_le_choose m hm)
      _ = 192 * m.choose 3 + 256 * m.choose 2 := by ring
  · exact Nat.zero_le _

/-- Deterministic upper bound on a sum of `bktTableCells` over `K` bins truncated at `rCap` whose
loads sum to at most `S`. -/
theorem sum_bktTableCells_trunc_le {K rCap S : ℕ} (load : Fin K → ℕ)
    (hsum : ∑ s : Fin K, load s ≤ S) :
    (∑ s : Fin K, if 2 ≤ load s ∧ load s ≤ rCap then bktTableCells (load s) else 0) ≤
      32 * rCap ^ 2 * S :=
  calc (∑ s : Fin K, if 2 ≤ load s ∧ load s ≤ rCap then bktTableCells (load s) else 0)
      ≤ ∑ s : Fin K, 32 * rCap ^ 2 * load s := Finset.sum_le_sum fun s _ => by
        split_ifs with hcond
        · refine (bktTableCells_bounds (by omega)).2.trans ?_
          rw [show 32 * load s ^ 3 = 32 * load s ^ 2 * load s by ring]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hcond.2 2))
        · exact Nat.zero_le _
    _ = 32 * rCap ^ 2 * ∑ s : Fin K, load s := (Finset.mul_sum _ _ _).symm
    _ ≤ 32 * rCap ^ 2 * S := Nat.mul_le_mul_left _ hsum

/-- Under `3`-wise independence, the expected total `bktTableCells` across `K` bins is at most
`160 * K` whenever every bin has expected hit count at most `1`. -/
theorem expect_sum_bktTableCells_le {Bot X : Type*} [Fintype Bot] {K : ℕ}
    {H : Bot → X → Fin K} (hh : IsKWiseIndependentHash 3 H)
    (R : Finset X) (P : Fin K → X → Fin K → Prop) [∀ s, DecidableRel (P s)]
    (hmean : ∀ s : Fin K, ∑ z ∈ R, (𝔼 y : Fin K, if P s z y then (1 : ℝ) else 0) ≤ 1) :
    𝔼 t : Bot, ((∑ s : Fin K,
      let m := #{z ∈ R | P s z (H t z)}
      if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤ 160 * (K : ℝ) := by
  simp_rw [Nat.cast_sum]
  rw [Finset.expect_sum_comm]
  refine le_of_le_of_eq (Finset.sum_le_sum (g := fun _ => (160 : ℝ)) fun s _ => ?_) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm])
  have h2 := expect_choose_hit_le (hh.mono (by decide : 2 ≤ 3)) R (P s) (hmean s)
  have h3 := expect_choose_hit_le hh R (P s) (hmean s)
  norm_num [Nat.factorial] at h2 h3
  have hpt (t : Bot) :
      ((let m := #{z ∈ R | P s z (H t z)}
        if 2 ≤ m then bktTableCells m else 0 : ℕ) : ℝ) ≤
      192 * (((#{z ∈ R | P s z (H t z)}).choose 3 : ℕ) : ℝ) +
        256 * (((#{z ∈ R | P s z (H t z)}).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast bktTableCells_le_choose _
  refine (Finset.expect_le_expect fun t _ => hpt t).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
  linarith

/-- Above `kickThreshold c`, `4 * (SuccinctWhp.cEff c + 8) ≤ slabScale n_max`. -/
theorem cEff_add_le_slabScale {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    4 * (SuccinctWhp.cEff c + 8) ≤ slabScale n_max := by
  have hQ : 8 * (SuccinctWhp.cEff c + 8) ≤ qTabKick c := by wram_omega
  have hbm : qTabKick c ≤ bMinKick c := by
    rw [bMinKick_eq]
    have hq1 : 1 ≤ qTabKick c := by omega
    have h4 : 1 ≤ (cTabKick c + 4) ^ 2 := one_le_pow₀ (by omega)
    nlinarith
  exact (by omega : 4 * (SuccinctWhp.cEff c + 8) ≤ qTabKick c).trans
    (hbm.trans ((Nat.le_log_of_pow_le Nat.one_lt_two hth).trans
      (SuccinctWhp.log_le_scaleWhp n_max)))

/-- Monotonicity `1 / (256 * n_max ^ (SuccinctWhp.cEff c + 5)) ≤
1 / (256 * n_max ^ (SuccinctWhp.cEff c + 4))` above `kickThreshold c`. -/
theorem inv_256_pow_five_le_four {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (1 : ℝ) / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  have hn1 : (1 : ℝ) ≤ n_max := by
    exact_mod_cast (Nat.two_pow_pos _ : 0 < 2 ^ bMinKick c).trans_le hth
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by omega)) (by norm_num))

/-- Embed `Fin U` into the `w0Whp U`-bit hash domain `Fin (2 ^ SuccinctWhp.w0Whp U)`. -/
@[expose] def toW0 {U : ℕ} (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
  ⟨u.val, (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans_le
    (Nat.pow_le_pow_right two_pos (le_max_right 1 _))⟩

/-- Above `kickThreshold c`, `Dynamic.logLogFactor n_max` is at least `65`. -/
theorem sixtyFive_le_logLogFactor {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    65 ≤ Dynamic.logLogFactor n_max :=
  (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((by decide : 2 ^ 65 ≤ 64000000000000000000).trans (le_slabScale_of_kickThreshold hth))

private theorem cLoc01Seed_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    cLoc01Seed hs5 s0 s1 u < 2 ^ (cubbyExp n_max + 1) :=
  (Nat.mod_lt _ (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))).trans (cubbiesPerFac_lt n_max)

/-- Pre-permutation input word fed to `Seed 2`, determined purely by `(Seed 0, Seed 1)`. -/
@[expose] def inPre01Seed {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) : ℕ :=
  (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) |||
    ((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max) <<<
      (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) |||
    ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
      (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2))

private theorem bWrap_lt_two {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max) (u : Fin U) :
    ((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max <
      2 ^ 1 := by
  have huCub_lt : (u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1) <
      (slabScale n_max) ^ 6 :=
    cubbySize_eq_slabScale_pow n_max ▸ Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)
  have hcf_lo := cubbiesPerFac_bounds hth
  stride_omega

private theorem pfx01_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) <
      2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) :=
  Nat.or_lt_two_pow
    ((facOfSeed0_lt hs5 s0 u).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
    ((Nat.shiftLeft_lt (cLoc01Seed_lt hth hs5 s0 s1 u)).trans_le
      (Nat.pow_le_pow_right two_pos (by omega)))

/-- Bound `inPre01Seed < 2 ^ SuccinctWhp.w0Whp U` when `keyBits U` fits `bWhp + cubbyExp + 2`. -/
theorem inPre01Seed_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    inPre01Seed (bkt_hs5 hth) s0 s1 u < 2 ^ SuccinctWhp.w0Whp U := by
  have hs5 := bkt_hs5 hth
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hell65 := sixtyFive_le_logLogFactor hth
  have hquot_lt : (((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <
      2 ^ (keyBits U - Nat.log 2 n_max) := by
    have hsh : ((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max =
        u.val >>> Nat.log 2 n_max := by
      rw [← Nat.shiftRight_add, ← Nat.shiftRight_add]
      congr 1
      wram_omega
    rw [hsh, Nat.shiftRight_eq_div_pow]
    by_cases hm : Nat.log 2 n_max ≤ keyBits U
    · refine Nat.div_lt_of_lt_mul ?_
      rw [← Nat.pow_add, Nat.add_sub_of_le hm]
      exact u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
    · have hu_lt : u.val < 2 ^ Nat.log 2 n_max :=
        (u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)).trans
          (Nat.pow_lt_pow_right Nat.one_lt_two (not_le.mp hm))
      rw [Nat.div_eq_of_lt hu_lt]
      exact Nat.two_pow_pos _
  have hbw_lt := (Nat.shiftLeft_lt (bWrap_lt_two hth u)).trans_le
    (Nat.pow_le_pow_right two_pos (by omega :
      1 + (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1) ≤
        SuccinctWhp.bWhp n_max + cubbyExp n_max + 2))
  have hq_exp :
      keyBits U - Nat.log 2 n_max + (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) ≤ keyBits U := by
    wram_omega
  have hq_sh := (Nat.shiftLeft_lt hquot_lt).trans_le (Nat.pow_le_pow_right two_pos hq_exp)
  have hcomb1 :
      ((facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) |||
        ((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max) <<<
          (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1))) < 2 ^ keyBits U :=
    (Nat.or_lt_two_pow
      ((pfx01_lt hth hs5 s0 s1 u).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
      hbw_lt).trans_le
      (Nat.pow_le_pow_right two_pos hkey)
  exact (Nat.or_lt_two_pow hcomb1 hq_sh).trans_le
    (Nat.pow_le_pow_right two_pos (le_max_right 1 _))

/-- Unfolds `evalSingleSeed` into `BitPackedDoubleTabulation.evalSalted` masked to `b` low bits
when `s < 2 ^ bCharWhp n_max` and `w < 2 ^ w0Whp U`. -/
theorem evalSingleSeed_eq_evalSalted {c U n_max : ℕ} (j : Fin 32)
    (θ : KickSeedPrefix c U n_max 32) {s : ℕ} (hs : s < 2 ^ SuccinctWhp.bCharWhp n_max)
    {w : ℕ} (hw : w < 2 ^ SuccinctWhp.w0Whp U) (b : ℕ) :
    evalSingleSeed c U n_max j θ s w b =
      (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ j)
        (⟨s, hs⟩, ⟨w, hw⟩)).val &&& (2 ^ b - 1) := by
  unfold evalSingleSeed
  change (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ j)
      (⟨s % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
       ⟨w % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).val &&&
      (2 ^ b - 1) = _
  have hs_eq : (⟨s % 2 ^ SuccinctWhp.bCharWhp n_max,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.bCharWhp n_max)) = ⟨s, hs⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hs)
  have hw_eq : (⟨w % 2 ^ SuccinctWhp.w0Whp U,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) = ⟨w, hw⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hw)
  rw [hs_eq, hw_eq]

/-- Rewrites `(encodeKey c U n_max θ u).sPref` as `intraNREquiv` applied to the pre-permutation
`inPre01Seed` slot. -/
theorem encodeKey_sPref_eq_prePerm {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).sPref =
      (intraNREquiv c U n_max θ
        (facOfSeed0 (bkt_hs5 hth) (θ 0) u |||
          (cLoc01Seed (bkt_hs5 hth) (θ 0) (θ 1) u <<< SuccinctWhp.bWhp n_max))
        ⟨((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
          evalSingleSeed c U n_max 2 θ 0 (inPre01Seed (bkt_hs5 hth) (θ 0) (θ 1) u)
            (cubbyExp n_max)) % cubbySize n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val := by
  have hs5 := bkt_hs5 hth
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max :=
    max_eq_right (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))
  change (intraNREquiv c U n_max θ
    ((encodeKey c U n_max θ u).fac |||
      ((encodeKey c U n_max θ u).cLocal <<< SuccinctWhp.bWhp n_max))
    ⟨((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
      evalSingleSeed c U n_max 2 θ 0
        (((encodeKey c U n_max θ u).fac |||
          ((encodeKey c U n_max θ u).cLocal <<< SuccinctWhp.bWhp n_max)) |||
          ((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) /
            max 1 (cubbiesPerFac n_max)) <<< (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) |||
          ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
            (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)))
        (cubbyExp n_max)) % cubbySize n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val = _
  simp only [encodeKey_fac_eq_facOfSeed0 hs5 θ u, encodeKey_cLocal_eq_cLoc01Seed hth θ u,
    hmax_cf, inPre01Seed]

/-- Separates a packed low-and-shifted-high pair when the low part is strictly below `2 ^ sh`. -/
theorem or_shift_inj {a₁ b₁ a₂ b₂ sh : ℕ} (ha₁ : a₁ < 2 ^ sh) (ha₂ : a₂ < 2 ^ sh)
    (heq : (a₁ ||| (b₁ <<< sh)) = (a₂ ||| (b₂ <<< sh))) : a₁ = a₂ ∧ b₁ = b₂ := by
  rw [Nat.or_shiftLeft_eq_add_mul ha₁, Nat.or_shiftLeft_eq_add_mul ha₂] at heq
  stride_omega

private theorem inPre01Seed_split {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) :
    inPre01Seed hs5 s0 s1 u =
      (facOfSeed0 hs5 s0 u ||| (cLoc01Seed hs5 s0 s1 u <<< SuccinctWhp.bWhp n_max)) |||
        (((((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max) |||
          ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<< 1)) <<<
          (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)) := by
  unfold inPre01Seed
  rw [Nat.or_assoc (_ ||| _), Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.add_comm 1]

private theorem inPre01Seed_parts_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    {u₁ u₂ : Fin U} (heq : inPre01Seed hs5 s0 s1 u₁ = inPre01Seed hs5 s0 s1 u₂) :
    facOfSeed0 hs5 s0 u₁ = facOfSeed0 hs5 s0 u₂ ∧
    cLoc01Seed hs5 s0 s1 u₁ = cLoc01Seed hs5 s0 s1 u₂ ∧
    ((u₁.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max =
      ((u₂.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) / cubbiesPerFac n_max ∧
    (((u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) =
      (((u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) := by
  rw [inPre01Seed_split hs5 s0 s1 u₁, inPre01Seed_split hs5 s0 s1 u₂] at heq
  obtain ⟨hpfx, htail⟩ := or_shift_inj (pfx01_lt hth hs5 s0 s1 u₁) (pfx01_lt hth hs5 s0 s1 u₂) heq
  obtain ⟨hf, hc⟩ := or_shift_inj (facOfSeed0_lt hs5 s0 u₁) (facOfSeed0_lt hs5 s0 u₂) hpfx
  obtain ⟨hbw, hq⟩ := or_shift_inj (bWrap_lt_two hth u₁) (bWrap_lt_two hth u₂) htail
  exact ⟨hf, hc, hbw, hq⟩

private theorem inPre01Seed_inj {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 s1 : SingleKickSeed c U n_max)
    (u₁ u₂ : Fin U) (hpeq : inPre01Seed hs5 s0 s1 u₁ = inPre01Seed hs5 s0 s1 u₂)
    (hseq : (((u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) =
      (((u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1))) :
    u₁ = u₂ := by
  obtain ⟨hfeq, hceq, hbw_eq, hq_eq⟩ := inPre01Seed_parts_eq hth hs5 s0 s1 hpeq
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max :=
    max_eq_right (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))
  let θ : KickSeedPrefix c U n_max 32 := fun i => if i = 1 then s1 else s0
  have hθ0 : θ 0 = s0 := rfl
  have hθ1 : θ 1 = s1 := rfl
  refine encodeKey_injective c U n_max θ ?_
  have hfac : (encodeKey c U n_max θ u₁).fac = (encodeKey c U n_max θ u₂).fac := by
    rw [encodeKey_fac_eq_facOfSeed0 hs5 θ, encodeKey_fac_eq_facOfSeed0 hs5 θ, hθ0, hfeq]
  have hcl : (encodeKey c U n_max θ u₁).cLocal = (encodeKey c U n_max θ u₂).cLocal := by
    rw [encodeKey_cLocal_eq_cLoc01Seed hth θ, encodeKey_cLocal_eq_cLoc01Seed hth θ,
      hθ0, hθ1, hceq]
  have hbw : (encodeKey c U n_max θ u₁).bWrap = (encodeKey c U n_max θ u₂).bWrap := by
    change ((u₁.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) /
        max 1 (cubbiesPerFac n_max) =
      ((u₂.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) /
        max 1 (cubbiesPerFac n_max)
    rw [hmax_cf, hbw_eq]
  have hsp : (encodeKey c U n_max θ u₁).sPref = (encodeKey c U n_max θ u₂).sPref := by
    rw [encodeKey_sPref_eq_prePerm hth θ u₁, encodeKey_sPref_eq_prePerm hth θ u₂,
      hθ0, hθ1]
    simp only [hfeq, hceq, hpeq, hseq]
  have hq : (encodeKey c U n_max θ u₁).quot = (encodeKey c U n_max θ u₂).quot := hq_eq
  cases h1 : encodeKey c U n_max θ u₁
  cases h2 : encodeKey c U n_max θ u₂
  simp only [h1, h2] at hfac hcl hbw hsp hq
  congr

/-- Cross-cubby separation and intra-cubby `(inPre01Seed, uSlot)` injectivity. -/
theorem inPre01Seed_disj_and_inj {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (s0 s1 : SingleKickSeed c U n_max) :
    (∀ u₁ u₂ : Fin U,
      (facOfSeed0 (bkt_hs5 hth) s0 u₁ ≠ facOfSeed0 (bkt_hs5 hth) s0 u₂ ∨
        cLoc01Seed (bkt_hs5 hth) s0 s1 u₁ ≠ cLoc01Seed (bkt_hs5 hth) s0 s1 u₂) →
      (⟨inPre01Seed (bkt_hs5 hth) s0 s1 u₁, inPre01Seed_lt hth hkey s0 s1 u₁⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) ≠
      ⟨inPre01Seed (bkt_hs5 hth) s0 s1 u₂, inPre01Seed_lt hth hkey s0 s1 u₂⟩) ∧
    (∀ u₁ u₂ : Fin U,
      (⟨inPre01Seed (bkt_hs5 hth) s0 s1 u₁, inPre01Seed_lt hth hkey s0 s1 u₁⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U)) =
      ⟨inPre01Seed (bkt_hs5 hth) s0 s1 u₂, inPre01Seed_lt hth hkey s0 s1 u₂⟩ →
      (((u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) =
        (((u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) →
      u₁ = u₂) :=
  ⟨fun _ _ hdiff heq => by
    obtain ⟨hf, hc, _, _⟩ := inPre01Seed_parts_eq hth (bkt_hs5 hth) s0 s1 (congrArg Fin.val heq)
    exact hdiff.elim (fun h => h hf) (fun h => h hc),
   fun u₁ u₂ hpeq hseq => inPre01Seed_inj hth (bkt_hs5 hth) s0 s1 u₁ u₂ (congrArg Fin.val hpeq)
    hseq⟩

/-- Keys in `Z` mapping to Zone-1 `(f, cl, r)` `sPref`-bucket under seed prefix `θ`. -/
@[expose] def sPrefBucket (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (r : Fin (cubbySize n_max)) : Finset (Fin U) :=
  {u ∈ Z | (encodeKey c U n_max θ u).fac = f.val ∧
    (encodeKey c U n_max θ u).cLocal = cl.val ∧
    (encodeKey c U n_max θ u).sPref = r.val}

/-- Load of `sPref`-bucket `(f, cl, r)` in `Z`. -/
@[expose] def sPrefLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (r : Fin (cubbySize n_max)) : ℕ :=
  #(sPrefBucket c U n_max θ Z f cl r)

/-- Rewrites `cubbyLoad` in terms of `facOfSeed0` and `cLoc01Seed`. -/
theorem cubbyLoad_eq_fac0_cLoc01 {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
    cubbyLoad c U n_max θ S f cl =
      #{u ∈ S | facOfSeed0 (bkt_hs5 hth) (θ 0) u = f.val ∧
        cLoc01Seed (bkt_hs5 hth) (θ 0) (θ 1) u = cl.val} := by
  unfold cubbyLoad
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  rw [encodeKey_fac_eq_facOfSeed0 (bkt_hs5 hth) θ u, encodeKey_cLocal_eq_cLoc01Seed hth θ u]

private theorem encodeKey_sPref_iff {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (θ : KickSeedPrefix c U n_max 32)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (s : Fin (cubbySize n_max)) (u : Fin U)
    (hf : facOfSeed0 hs5 (θ 0) u = f.val) (hc : cLoc01Seed hs5 (θ 0) (θ 1) u = cl.val) :
    let pfx := f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)
    ((encodeKey c U n_max θ u).sPref = (intraNREquiv c U n_max θ pfx s).val) ↔
      (((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
        ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
          (⟨0, Nat.two_pow_pos _⟩,
            ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey (θ 0) (θ 1) u⟩)).val &&&
          (cubbySize n_max - 1))) = s.val) := by
  intro pfx
  have hev_eq : evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) u) (cubbyExp n_max) =
      ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
        (⟨0, Nat.two_pow_pos _⟩,
          ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey (θ 0) (θ 1) u⟩)).val &&&
        (cubbySize n_max - 1)) :=
    evalSingleSeed_eq_evalSalted 2 θ (Nat.two_pow_pos _)
      (inPre01Seed_lt hth hkey (θ 0) (θ 1) u) (cubbyExp n_max)
  have hp : (encodeKey c U n_max θ u).sPref =
      (intraNREquiv c U n_max θ pfx
        ⟨((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
          evalSingleSeed c U n_max 2 θ 0 (inPre01Seed hs5 (θ 0) (θ 1) u) (cubbyExp n_max)) %
            cubbySize n_max,
          Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val := by
    rw [encodeKey_sPref_eq_prePerm hth θ u, hf, hc]
  have hlt :
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
      ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
        (⟨0, Nat.two_pow_pos _⟩,
          ⟨inPre01Seed hs5 (θ 0) (θ 1) u, inPre01Seed_lt hth hkey (θ 0) (θ 1) u⟩)).val &&&
        (cubbySize n_max - 1))) < cubbySize n_max :=
    Nat.xor_lt_two_pow
      (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))
      (Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max))
  simp only [hp, hev_eq, Nat.mod_eq_of_lt hlt]
  exact ⟨fun hsp => congrArg Fin.val ((intraNREquiv c U n_max θ pfx).injective (Fin.ext hsp)),
    fun hxor => congrArg (fun x => (intraNREquiv c U n_max θ pfx x).val) (Fin.ext hxor)⟩

/-- Rewrites `sPrefLoad` at `intraNREquiv` image `s` in terms of the pre-permutation XOR slot. -/
theorem sPrefLoad_intraNREquiv_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (s : Fin (cubbySize n_max)) :
    let pfx := f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)
    sPrefLoad c U n_max θ Z f cl (intraNREquiv c U n_max θ pfx s) =
      #{u ∈ Z.attach | facOfSeed0 (bkt_hs5 hth) (θ 0) u.val = f.val ∧
        cLoc01Seed (bkt_hs5 hth) (θ 0) (θ 1) u.val = cl.val ∧
        ((((u.val.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) ^^^
          ((BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
            (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
            (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) (θ 2)
            (⟨0, Nat.two_pow_pos _⟩,
              ⟨inPre01Seed (bkt_hs5 hth) (θ 0) (θ 1) u.val,
                inPre01Seed_lt hth hkey (θ 0) (θ 1) u.val⟩)).val &&&
            (cubbySize n_max - 1))) = s.val} := by
  have hs5 := bkt_hs5 hth
  unfold sPrefLoad sPrefBucket
  refine Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩) ?_
    (fun _ _ _ _ h => congrArg Subtype.val h) ?_
  · intro u hu
    obtain ⟨_, hf, hc, hsp⟩ := Finset.mem_filter.mp hu
    have hf0 := (encodeKey_fac_eq_facOfSeed0 hs5 θ u).symm.trans hf
    have hc0 := (encodeKey_cLocal_eq_cLoc01Seed hth θ u).symm.trans hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hf0, hc0,
      (encodeKey_sPref_iff hth hkey hs5 θ f cl s u hf0 hc0).mp hsp⟩
  · intro u hu
    obtain ⟨_, hf0, hc0, hxor⟩ := Finset.mem_filter.mp hu
    exact ⟨u.val, Finset.mem_filter.mpr ⟨u.property,
      (encodeKey_fac_eq_facOfSeed0 hs5 θ u.val).trans hf0,
      (encodeKey_cLocal_eq_cLoc01Seed hth θ u.val).trans hc0,
      (encodeKey_sPref_iff hth hkey hs5 θ f cl s u.val hf0 hc0).mpr hxor⟩, Subtype.ext rfl⟩

/-- Raw intra-cubby slot field extracted from `u : Fin U` before `Seed 2` masking. -/
@[expose] def uSlotOf (n_max : ℕ) {U : ℕ} (u : Fin U) : ℕ :=
  ((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)

/-- Upper bound `uSlotOf n_max u < cubbySize n_max`. -/
theorem uSlotOf_lt (n_max : ℕ) {U : ℕ} (u : Fin U) : uSlotOf n_max u < cubbySize n_max :=
  Nat.and_two_pow_sub_one_lt _ (cubbyExp n_max)

/-- `Seed 2` low-bit masked `cubbySize n_max`-bit hash evaluation. -/
@[expose] def maskSaltedSeed2 {c U n_max : ℕ} (s2 : SingleKickSeed c U n_max)
    (x : Fin (2 ^ SuccinctWhp.w0Whp U)) : Fin (cubbySize n_max) :=
  maskLowBits (cubbyExp n_max)
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) s2
      (⟨0, Nat.two_pow_pos _⟩, x))

/-- `kDeg`-wise independence of `evalSalted` bottom-table evaluations conditioned on `GoodTop`. -/
theorem evalSalted_goodTop_kWise {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)))
    {α : Fin (2 ^ (SuccinctWhp.w0Whp U - 1))}
    {t1 : DoubleTabTopSeed (cTabKick c + 1) (dTabKick c) (SuccinctWhp.bCharWhp n_max)}
    (hp : BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (kIndepKick n_max) W α t1) :
    IsKWiseIndependentHash kDeg
      (fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max))
        (p : Fin (2 ^ SuccinctWhp.bCharWhp n_max) × W) =>
        BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α, t1, t2⟩
          (p.1, p.2.val)) := by
  have hcov_in : min (SuccinctWhp.w0Whp U) (redBitsKick c n_max) ≤
      cTabKick c * SuccinctWhp.bCharWhp n_max :=
    (min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth)
  exact BitPackedDoubleTabulation.isKWiseIndependentHash_evalSalted_of_goodTop
    (M_out := SuccinctWhp.bCharWhp n_max) (s_max := 2 ^ SuccinctWhp.bCharWhp n_max) le_rfl
    hcov_in ⟨hp.1, hp.2.mono hk⟩

/-- Reduces a single `SingleKickSeed c U n_max` tail event under an injective salt projection
`saltMap`, key set `W` (`#W ≤ 8 * n_max`), and `sOut ≤ SuccinctWhp.bCharWhp n_max` bit masking to
a bottom-table `kDeg`-wise independent density bound. -/
theorem toOuterMeasure_singleSeed_of_bot_dens_le {c U n_max kDeg sOut : ℕ} {α : Type}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (hsOut : sOut ≤ SuccinctWhp.bCharWhp n_max)
    (saltMap : α → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) (hsalt : Function.Injective saltMap)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max)
    (Bad : (α × W → Fin (2 ^ sOut)) → Prop)
    (hbot : ∀ {Bot : Type} [Fintype Bot] (H : Bot → α × W → Fin (2 ^ sOut)),
      IsKWiseIndependentHash kDeg H →
      ∀ [DecidablePred (fun t2 : Bot => Bad (H t2))],
        (dens ({t2 : Bot | Bad (H t2)} : Finset Bot) : ℝ) ≤
          1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {sj | Bad fun p => maskLowBits sOut
        (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
          (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
          (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) sj
          (saltMap p.1, p.2.val))} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine toOuterMeasure_seed_bad_of_goodTop_le W _
    (toOuterMeasure_not_goodTop_single_le hth W hW) fun α₀ t1 hp _ => ?_
  let emb : α × W ↪ Fin (2 ^ SuccinctWhp.bCharWhp n_max) × W :=
    ⟨fun p => (saltMap p.1, p.2), fun _ _ h =>
      Prod.ext (hsalt (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
  have hh_raw := (evalSalted_goodTop_kWise hth hk W hp).comp (e := emb) emb.injective
  exact hbot (fun t2 p => maskLowBits sOut
    (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α₀, t1, t2⟩
      (saltMap p.1, p.2.val)))
    (hh_raw.maskLowBits hsOut)

/-- Single-coordinate (`j : Fin 32`) `KickSeedPrefix` concentration reduction via
`toOuterMeasure_uniformOfFintype_pi_le_of_update` and `toOuterMeasure_singleSeed_of_bot_dens_le`. -/
theorem toOuterMeasure_kickSeed_of_bot_dens_le {c U n_max kDeg sOut : ℕ} {α : Type}
    (hth : kickThreshold c ≤ n_max) (hk : kDeg ≤ kIndepKick n_max)
    (hsOut : sOut ≤ SuccinctWhp.bCharWhp n_max) (j : Fin 32)
    (saltMap : α → Fin (2 ^ SuccinctWhp.bCharWhp n_max)) (hsalt : Function.Injective saltMap)
    (Ev : KickSeedPrefix c U n_max 32 → Prop)
    (hfib : ∀ θ₀ : KickSeedPrefix c U n_max 32,
      ∃ (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (Bad : (α × W → Fin (2 ^ sOut)) → Prop),
        #W ≤ 8 * n_max ∧
        (∀ sj : SingleKickSeed c U n_max, Ev (Function.update θ₀ j sj) →
          Bad fun p => maskLowBits sOut
            (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
              (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
              (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
              (2 ^ SuccinctWhp.bCharWhp n_max) sj (saltMap p.1, p.2.val))) ∧
        ∀ {Bot : Type} [Fintype Bot] (H : Bot → α × W → Fin (2 ^ sOut)),
          IsKWiseIndependentHash kDeg H →
          ∀ [DecidablePred (fun t2 : Bot => Bad (H t2))],
            (dens ({t2 : Bot | Bad (H t2)} : Finset Bot) : ℝ) ≤
              1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure {θ | Ev θ} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_pi_le_of_update j _ fun θ₀ => ?_
  obtain ⟨W, Bad, hW, hEv, hbot⟩ := hfib θ₀
  exact (MeasureTheory.measure_mono fun sj hsj => hEv sj hsj).trans
    (toOuterMeasure_singleSeed_of_bot_dens_le hth hk hsOut saltMap hsalt W hW Bad hbot)

/-- Conditioned `(Seed 0, Seed 1) → Seed 2` two-stage wrapper reducing `KickSeedPrefix`
concentration to bottom-table density. -/
theorem toOuterMeasure_seed2_of_bot_dens_le {c U n_max kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (hk : kDeg ≤ kIndepKick n_max)
    (ZOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (P01 : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Prop)
    (hZ : ∀ s0 s1, P01 s0 s1 → #(ZOf s0 s1) ≤ 8 * n_max)
    (Bad2 : ∀ (s0 s1 : SingleKickSeed c U n_max),
      ({x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ (ZOf s0 s1).image (fun u =>
        (⟨inPre01Seed (bkt_hs5 hth) s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)) → Prop)
    (hbot : ∀ (s0 s1 : SingleKickSeed c U n_max), P01 s0 s1 →
      ∀ {Bot₂ : Type} [Fintype Bot₂]
        (H : Bot₂ → {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ (ZOf s0 s1).image (fun u =>
          (⟨inPre01Seed (bkt_hs5 hth) s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
            Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)),
        IsKWiseIndependentHash kDeg H →
        ∀ [DecidablePred (fun t2 : Bot₂ => Bad2 s0 s1 (H t2))],
          (dens ({t2 : Bot₂ | Bad2 s0 s1 (H t2)} : Finset Bot₂) : ℝ) ≤
            1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | P01 (θ 0) (θ 1) ∧ Bad2 (θ 0) (θ 1) (fun z => maskSaltedSeed2 (θ 2) z.val)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have h640 := bCharWhp_ge_mul_ell hth
  have hsix_le_b : cubbyExp n_max ≤ SuccinctWhp.bCharWhp n_max := by wram_omega
  refine toOuterMeasure_kickSeed_of_bot_dens_le hth hk hsix_le_b 2
    (fun (_ : Unit) => (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ SuccinctWhp.bCharWhp n_max)))
    (fun _ _ _ => rfl) _ fun θ₀ => ?_
  by_cases hp01 : P01 (θ₀ 0) (θ₀ 1)
  · let W₂ := (ZOf (θ₀ 0) (θ₀ 1)).image fun u =>
      (⟨inPre01Seed (bkt_hs5 hth) (θ₀ 0) (θ₀ 1) u,
          inPre01Seed_lt hth hkey (θ₀ 0) (θ₀ 1) u⟩ :
        Fin (2 ^ SuccinctWhp.w0Whp U))
    refine ⟨W₂, fun h => Bad2 (θ₀ 0) (θ₀ 1) (fun z => h ((), z)),
      Finset.card_image_le.trans (hZ _ _ hp01), ?_, ?_⟩
    · intro sj ⟨_, hbad⟩
      simpa [Function.update, maskSaltedSeed2] using hbad
    · intro Bot₂ _ H hh_ind _
      have hh' := hh_ind.comp (e := fun z : W₂ => ((), z)) (fun _ _ h => (Prod.mk.inj h).2)
      exact hbot (θ₀ 0) (θ₀ 1) hp01 (fun t z => H t ((), z)) hh'
  · refine ⟨∅, fun _ => False, by simp, fun sj ⟨hp, _⟩ => hp01 hp, fun {Bot₂} _ _ _ _ => ?_⟩
    simp only [Finset.filter_false, Finset.dens_empty, NNRat.cast_zero]
    positivity

/-- Product bound `numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max ≤ n_max`. -/
theorem numFac_mul_cubbies_mul_cubbySize_le (n_max : ℕ) :
    SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max ≤ n_max := by
  calc SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max
      = SuccinctWhp.numBucketsWhp n_max * (cubbiesPerFac n_max * cubbySize n_max) := by ring
    _ ≤ SuccinctWhp.numBucketsWhp n_max * (n_max / SuccinctWhp.numBucketsWhp n_max) :=
        Nat.mul_le_mul_left _ ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))
    _ ≤ n_max := Nat.mul_div_le n_max _

/-- Derives global `#Z ≤ M * n_max` from per-cubby load bound `≤ M * cubbySize n_max`. -/
theorem card_le_mul_nMax_of_cubbyLoad_le {c U n_max M : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (s0 s1 : SingleKickSeed c U n_max) (Z : Finset (Fin U))
    (hcub : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facOfSeed0 (bkt_hs5 hth) s0 u = f.val ∧
        cLoc01Seed (bkt_hs5 hth) s0 s1 u = cl.val} ≤ M * cubbySize n_max) :
    #Z ≤ M * n_max := by
  let θ : KickSeedPrefix c U n_max 32 := fun i => if i = 1 then s1 else s0
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  calc #Z
      = ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), facLoad c U n_max θ Z f :=
        (sum_facLoad c U n_max θ Z).symm
    _ = ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          ∑ cl : Fin (cubbiesPerFac n_max), cubbyLoad c U n_max θ Z f cl :=
        Finset.sum_congr rfl fun f _ => (sum_cubbyLoad hcf_pos θ Z f).symm
    _ ≤ ∑ _f : Fin (SuccinctWhp.numBucketsWhp n_max),
          ∑ _cl : Fin (cubbiesPerFac n_max), (M * cubbySize n_max) := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun cl _ => ?_
        rw [cubbyLoad_eq_fac0_cLoc01 hth θ Z f cl]
        exact hcub f cl
    _ = M * (SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
    _ ≤ M * n_max := Nat.mul_le_mul_left M (numFac_mul_cubbies_mul_cubbySize_le n_max)

/-- Above `kickThreshold c`, `keyBits U < bWhp n_max + cubbyExp n_max + 2` implies
`keyBits U < Nat.log 2 n_max`. -/
theorem keyBits_lt_log_of_lt {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) :
    keyBits U < Nat.log 2 n_max := by
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hell := sixtyFive_le_logLogFactor hth
  wram_omega

/-- In the tiny-universe edge case `keyBits U < bWhp + cubbyExp + 2`, `sPrefLoad ≤ 2`. -/
theorem sPrefLoad_le_two_of_lt_keyBits {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (r : Fin (cubbySize n_max)) :
    sPrefLoad c U n_max θ S f cl r ≤ 2 := by
  have hlt_log := keyBits_lt_log_of_lt hth hkey
  have hquot0 : ∀ u : Fin U, (encodeKey c U n_max θ u).quot = 0 := by
    intro u
    have hq := (valid_encodeKey hth θ u).2.2.2.2
    have hfb : fullQuotBits U n_max = 0 := by wram_omega
    rw [hfb, pow_zero] at hq
    omega
  let g (u : Fin U) : Fin 2 := ⟨(encodeKey c U n_max θ u).bWrap, (valid_encodeKey hth θ u).2.2.1⟩
  refine (Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) fun u₁ hu₁ u₂ hu₂ h =>
    ?_).trans_eq (Fintype.card_fin 2)
  obtain ⟨_, hf₁, hcl₁, hr₁⟩ := Finset.mem_filter.mp hu₁
  obtain ⟨_, hf₂, hcl₂, hr₂⟩ := Finset.mem_filter.mp hu₂
  refine encodeKey_injective c U n_max θ ?_
  have hbw : (encodeKey c U n_max θ u₁).bWrap = (encodeKey c U n_max θ u₂).bWrap :=
    congrArg Fin.val h
  have hq : (encodeKey c U n_max θ u₁).quot = (encodeKey c U n_max θ u₂).quot := by
    rw [hquot0 u₁, hquot0 u₂]
  cases h1 : encodeKey c U n_max θ u₁
  cases h2 : encodeKey c U n_max θ u₂
  simp only [h1, h2] at hf₁ hf₂ hcl₁ hcl₂ hr₁ hr₂ hbw hq
  congr
  · exact hf₁.trans hf₂.symm
  · exact hcl₁.trans hcl₂.symm
  · exact hr₁.trans hr₂.symm

/-- Single-slot overflow density bound for a `cubbySize n_max` XOR-masked `hashHitIndicator` bin
when `#Zsub ≤ 6 * cubbySize n_max` and `6 ^ r * D ≤ r.factorial`. -/
theorem dens_cubby_hashHit_ge_le {Bot α W : Type*} [Fintype Bot] [DecidableEq W]
    {n_max r D : ℕ} (hD : 0 < D) (hfac : 6 ^ r * D ≤ r.factorial)
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < cubbySize n_max)
    (Zsub : Finset α) (hZ : #Zsub ≤ 6 * cubbySize n_max) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    {H : Bot → W → Fin (cubbySize n_max)} (hh : IsKWiseIndependentHash r H)
    (s : Fin (cubbySize n_max)) [instHit : DecidableRel (hashHitIndicator uSlot Zsub inPre s)] :
    (dens ({t : Bot | r ≤ #{z ∈ Zsub.image inPre |
      hashHitIndicator uSlot Zsub inPre s z (H t z)}} : Finset Bot) : ℝ) ≤ 1 / (D : ℝ) := by
  have hmean : ∑ z ∈ Zsub.image inPre,
      (𝔼 v : Fin (cubbySize n_max),
        if hashHitIndicator uSlot Zsub inPre s z v then (1 : ℝ) else 0) ≤ 6 := by
    let _ : DecidableRel (hashHitIndicator (K := 2 ^ cubbyExp n_max) uSlot Zsub inPre s) := instHit
    exact (sum_expect_hashHitIndicator_eq (kExp := cubbyExp n_max)
        uSlot huSlot Zsub inPre hinj s).le.trans
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.two_pow_pos _))).mpr (by exact_mod_cast hZ))
  have hhit := dens_card_hit_ge_le hh (Zsub.image inPre) (hashHitIndicator uSlot Zsub inPre s) hmean
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  refine ((le_div_iff₀' hfac_pos).mpr hhit).trans ?_
  rw [div_le_div_iff₀ hfac_pos (Nat.cast_pos.mpr hD), one_mul]
  exact_mod_cast hfac

/-- Scaled `ℕ`-valued disjoint-restriction tail bound at moment exponent `mConc c n_max`, combining
`dens_sum_restrict_gt_le_two_pow` with `two_mul_half_pow_mConc_le`. -/
theorem dens_sum_nat_restrict_gt_le {c n_max blkCap kIndep D p μ a : ℕ}
    {Bot α β Y : Type*} [Fintype Bot] [Fintype β] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (hth : kickThreshold c ≤ n_max) {H : Bot → α → Y}
    (hh : IsKWiseIndependentHash kIndep H) (hk : 2 * mConc c n_max * blkCap ≤ kIndep)
    (B : β → Finset α) (hB : ∀ b, #(B b) ≤ blkCap)
    (hdisj : Pairwise fun b₁ b₂ => Disjoint (B b₁) (B b₂))
    (raw : (b : β) → (B b → Y) → ℕ) (hraw : ∀ b ρ, raw b ρ ≤ D)
    (hper : ∀ b, 𝔼 t : Bot, (raw b ((B b).restrict (H t)) : ℝ) ≤ (p : ℝ))
    (hmean : Fintype.card β * p ≤ μ)
    (hD : 0 < D) (ha : 0 < a) (haμ : a ≤ μ) (h6 : 6 * mConc c n_max * μ * D ≤ a ^ 2)
    (S : Finset Bot) (hsub : ∀ t ∈ S, μ + a < ∑ b : β, raw b ((B b).restrict (H t))) :
    (dens S : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) := by
  classical
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let score (b : β) (ρ : B b → Y) : ℝ := (raw b ρ : ℝ) / (D : ℝ)
  have hmean' : ∑ b ∈ (Finset.univ : Finset β),
      (𝔼 t : Bot, score b ((B b).restrict (H t))) ≤ (μ : ℝ) / (D : ℝ) := by
    dsimp only [score]
    simp_rw [← Finset.expect_div, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hDr.le
    refine (Finset.sum_le_sum fun b _ => hper b).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast hmean
  have h6' : 6 * (mConc c n_max : ℝ) * ((μ : ℝ) / (D : ℝ)) ≤ ((a : ℝ) / (D : ℝ)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (pow_pos hDr 2), sq (D : ℝ), ← mul_div_assoc, ← mul_assoc,
      div_mul_cancel₀ _ hDr.ne']
    exact_mod_cast h6
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh hk Finset.univ B
    (fun b _ => hB b) (fun _ _ _ _ hne => hdisj hne) score
    (fun b _ ρ => ⟨by positivity, (div_le_one hDr).mpr (Nat.cast_le.mpr (hraw b ρ))⟩)
    hmean' (div_pos (Nat.cast_pos.mpr ha) hDr)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr haμ) hDr.le) h6'
  refine le_trans ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun t ht => ?_))
    (hconc.trans (two_mul_half_pow_mConc_le hth))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  dsimp only [score]
  rw [← add_div, ← Finset.sum_div, div_lt_div_iff_of_pos_right hDr, ← Nat.cast_add, ← Nat.cast_sum]
  exact Nat.cast_lt.mpr (hsub t ht)

/-- Conditioned `Seed 2` reduction for any slot-permutation-invariant `sPrefLoad` bad event under
per-cubby load `≤ M * cubbySize n_max` (`M ≤ 8`), handling the tiny-universe case
`keyBits U < bWhp n_max + cubbyExp n_max + 2` via `sPrefLoad_le_two_of_lt_keyBits`. -/
theorem toOuterMeasure_seed2_sPrefLoad_le {c U n_max M kDeg : ℕ}
    (hth : kickThreshold c ≤ n_max) (hM : M ≤ 8) (hk : kDeg ≤ kIndepKick n_max)
    (ZOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U))
    (BadLoad : (Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) →
      Fin (cubbySize n_max) → ℕ) → Prop)
    (hsmall : ∀ ld, (∀ f cl r, ld f cl r ≤ 2) → ¬ BadLoad ld)
    (hperm : ∀ ld (e : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) →
        Equiv.Perm (Fin (cubbySize n_max))),
      BadLoad ld → BadLoad fun f cl s => ld f cl (e f cl s))
    (hbot : ∀ {α W : Type} [DecidableEq W]
      (Zfc : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → Finset α)
      (uSlot : α → ℕ), (∀ u, uSlot u < cubbySize n_max) →
      ∀ (inPre : α → W),
      (∀ f cl, #(Zfc f cl) ≤ M * cubbySize n_max) →
      (Pairwise fun (p₁ p₂ : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) =>
        Disjoint ((Zfc p₁.1 p₁.2).image inPre) ((Zfc p₂.1 p₂.2).image inPre)) →
      (∀ u₁ u₂, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂) →
      ∀ {Bot : Type} [Fintype Bot] (H : Bot → W → Fin (cubbySize n_max)),
        IsKWiseIndependentHash kDeg H →
        ∀ (S : Finset Bot),
          (∀ t ∈ S, BadLoad fun f cl s =>
            hashLoad uSlot (Zfc f cl) inPre (((Zfc f cl).image inPre).restrict (H t)) s) →
          (dens S : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ (ZOf (θ 0) (θ 1)) f cl ≤ M * cubbySize n_max) ∧
        BadLoad (sPrefLoad c U n_max θ (ZOf (θ 0) (θ 1)))} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · have hs5 := bkt_hs5 hth
    let P01 (s0 s1 : SingleKickSeed c U n_max) : Prop :=
      ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
        #{u ∈ ZOf s0 s1 | facOfSeed0 hs5 s0 u = f.val ∧ cLoc01Seed hs5 s0 s1 u = cl.val} ≤
          M * cubbySize n_max
    let inPreFn (s0 s1 : SingleKickSeed c U n_max) (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
      ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩
    let ZfcOf (s0 s1 : SingleKickSeed c U n_max)
        (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :=
      (ZOf s0 s1).attach.filter fun u =>
        facOfSeed0 hs5 s0 u.val = f.val ∧ cLoc01Seed hs5 s0 s1 u.val = cl.val
    let inPreOf (s0 s1 : SingleKickSeed c U n_max) (u : {v : Fin U // v ∈ ZOf s0 s1}) :
        {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ (ZOf s0 s1).image (inPreFn s0 s1)} :=
      ⟨inPreFn s0 s1 u.val, Finset.mem_image_of_mem _ u.property⟩
    let Bad2 (s0 s1 : SingleKickSeed c U n_max)
        (h : {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ (ZOf s0 s1).image (inPreFn s0 s1)} →
          Fin (cubbySize n_max)) : Prop :=
      BadLoad fun f cl s => hashLoad (fun u => uSlotOf n_max u.val) (ZfcOf s0 s1 f cl)
        (inPreOf s0 s1) (((ZfcOf s0 s1 f cl).image (inPreOf s0 s1)).restrict h) s
    refine le_trans (MeasureTheory.measure_mono fun θ ⟨hcub, hbad⟩ => ?_)
      (toOuterMeasure_seed2_of_bot_dens_le hth hkey hk ZOf P01
        (fun s0 s1 hp => (card_le_mul_nMax_of_cubbyLoad_le hth s0 s1 _ hp).trans
          (Nat.mul_le_mul_right n_max hM))
        Bad2 fun s0 s1 hp {Bot} _ H hh _ => ?_)
    · refine ⟨fun f cl => (cubbyLoad_eq_fac0_cLoc01 hth θ _ f cl).symm.le.trans (hcub f cl), ?_⟩
      refine Eq.mp (congrArg BadLoad (funext fun f => funext fun cl => funext fun s => ?_))
        (hperm _ (fun f cl =>
          intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max))) hbad)
      dsimp only [ZfcOf]
      rw [sPrefLoad_intraNREquiv_eq hth hkey, hashLoad_filter_and_eq]
      exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
    · obtain ⟨hdisj, hinj⟩ := inPre01Seed_disj_and_inj hth hkey s0 s1
      refine hbot (ZfcOf s0 s1) (fun u => uSlotOf n_max u.val) (fun u => uSlotOf_lt n_max u.val)
        (inPreOf s0 s1) (fun f cl => ?_) (fun p₁ p₂ hne => ?_)
        (fun u₁ u₂ hp' hs' => Subtype.ext (hinj u₁.val u₂.val (congrArg Subtype.val hp') hs'))
        H hh _ (fun _ ht => (Finset.mem_filter.mp ht).2)
      · have h := hp f cl
        rwa [← Finset.attach_map_val (s := ZOf s0 s1), Finset.filter_map, Finset.card_map] at h
      · refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨u₂, hu₂, hzeq⟩ := Finset.mem_image.mp hz₂
        obtain ⟨_, hf₁, hc₁⟩ := Finset.mem_filter.mp hu₁
        obtain ⟨_, hf₂, hc₂⟩ := Finset.mem_filter.mp hu₂
        refine hdisj u₁.val u₂.val ?_ (congrArg Subtype.val hzeq.symm)
        by_contra h
        push Not at h
        exact hne (Prod.ext (Fin.ext (hf₁.symm.trans (h.1.trans hf₂)))
          (Fin.ext (hc₁.symm.trans (h.2.trans hc₂))))
  · exact le_trans (MeasureTheory.measure_mono (t := ∅) fun θ ⟨_, hbad⟩ =>
      hsmall _ (sPrefLoad_le_two_of_lt_keyBits hth (not_le.mp hkey) θ _) hbad)
      (MeasureTheory.measure_empty.trans_le zero_le)

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
