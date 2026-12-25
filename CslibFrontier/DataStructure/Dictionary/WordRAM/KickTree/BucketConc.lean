/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bucket Table-Space and Per-Facility Overflow Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint). This module establishes the `Seed 2` conditioned
`sPref`-bucket mini-table cell-sum bound (`bktCubeSum`, `toOuterMeasure_bktCubeSum_gt_le`) and
per-facility `bktCapKick` bucket-overflow count bound (`facBktOverflowCount`,
`toOuterMeasure_facBktOverflow_gt_le`) over uniformly sampled 32-seed prefixes
`KickSeedPrefix c U n_max 32`, supporting the large-capacity quotiented `k`-kick tree for
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (Section 5.1, printed pp. 27-30 / PDF pp. 28-31) over
Thorup's
double tabulation ([Thorup2013]) and Naor–Reingold permutations ([NaorReingold1999]). The seeded
`KickSeedPrefix` bucket-table and overflow concentration bounds are original formalization
adaptations toward #5186 rather than verbatim transcriptions of standalone paper lemmas. Shared
mini-table sizing and two-seed coordinate helpers (`bktCapKick`, `bktTableExp`, `bktTableCells`,
`bktTableCells_bounds`, `sPrefLoad`) are defined in and re-exported from
`CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.ConcHelpers`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.bktCubeSum`, `facBktOverflowCount`:
  total multi-item mini-table cell allocation across Zone 1 and per-facility overflow counts above
  `bktCapKick n_max`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_bktCubeSum_gt_le`,
  `toOuterMeasure_facBktOverflow_gt_le`: conditioned `Seed 2` high-probability bounds
  `bktCubeSum ≤ 256 * n_max` and `∀ f, facBktOverflowCount ≤ (slabScale n_max) ^ 10`, each holding
  outside probability `1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284-1297 (`arXiv:2111.00602v2`, Section 5.1, printed pp. 27-30 / PDF pp. 28-31).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Bucket definitions -/

/-- Total `bktTableCells` allocated across all multi-item Zone-1 `(f, cl, sPref)` buckets. -/
@[expose] def bktCubeSum (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U)) :
    ℕ :=
  ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
    ∑ r : Fin (cubbySize n_max),
      if 2 ≤ sPrefLoad c U n_max θ Z f cl r then
        bktTableCells (sPrefLoad c U n_max θ Z f cl r)
      else 0

/-- Per-facility count of items in `S` falling into `sPref`-buckets exceeding `bktCapKick`. -/
@[expose] def facBktOverflowCount (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32)
    (S : Finset (Fin U)) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) : ℕ :=
  ∑ cl : Fin (cubbiesPerFac n_max), ∑ r : Fin (cubbySize n_max),
    if bktCapKick n_max < sPrefLoad c U n_max θ S f cl r then
      sPrefLoad c U n_max θ S f cl r
    else 0

/-! ## Section 2: `bktCubeSum` concentration (`Seed 2`) -/

private theorem bktCube_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    3 ≤ 2 * mConc c n_max * cubbySize n_max ∧
      6 * mConc c n_max * (160 * n_max) * (32 * cubbySize n_max ^ 2 * cubbySize n_max) ≤
        (96 * n_max) ^ 2 := by
  have hK4 : 4 ≤ cubbySize n_max := by
    rw [cubbySize_eq_slabScale_pow]
    exact (by decide : 4 ≤ 2 ^ 6).trans
      (Nat.pow_le_pow_left (by linarith [le_slabScale_of_kickThreshold hth]) 6)
  refine ⟨by nlinarith [one_le_mConc c n_max], ?_⟩
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have h640 := bCharWhp_ge_mul_ell hth
  have h4b : 4 * SuccinctWhp.bCharWhp n_max ≤ Nat.log 2 n_max := Nat.mul_div_le _ 4
  have hL20 : (slabScale n_max) ^ 20 ≤ n_max :=
    calc (slabScale n_max) ^ 20 = 2 ^ (Dynamic.logLogFactor n_max * 20) := by
          rw [slabScale, ← Nat.pow_mul]
      _ ≤ 2 ^ Nat.log 2 n_max := Nat.pow_le_pow_right two_pos (by omega)
      _ ≤ n_max := Nat.pow_log_le_self 2 hn0
  have h30 : 30 * mConc c n_max * (cubbySize n_max ^ 2 * cubbySize n_max) ≤ 9 * n_max :=
    calc 30 * mConc c n_max * (cubbySize n_max ^ 2 * cubbySize n_max)
        = (30 * mConc c n_max) * (slabScale n_max) ^ 18 := by
          rw [cubbySize_eq_slabScale_pow]
          ring
      _ ≤ (slabScale n_max) ^ 2 * (slabScale n_max) ^ 18 :=
          Nat.mul_le_mul_right _ (mConc_scaled_le_slabScale_sq hth (k := 30) (by decide))
      _ = (slabScale n_max) ^ 20 := by ring
      _ ≤ 9 * n_max := hL20.trans (by omega)
  calc 6 * mConc c n_max * (160 * n_max) * (32 * cubbySize n_max ^ 2 * cubbySize n_max)
      = 1024 * n_max * (30 * mConc c n_max * (cubbySize n_max ^ 2 * cubbySize n_max)) := by ring
    _ ≤ 1024 * n_max * (9 * n_max) := Nat.mul_le_mul_left _ h30
    _ = (96 * n_max) ^ 2 := by ring

/-- **High-probability `sPref`-bucket table space (`Seed 2` conditioned on `Seeds 0, 1`)**: for any
`(Seed 0, Seed 1)`-determined `ZOf s0 s1 : Finset (Fin U)`, when every cubby has load at most
`cubbySize n_max`, `bktCubeSum c U n_max θ (ZOf (θ 0) (θ 1)) ≤ 256 * n_max` holds outside
probability `1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))`. -/
theorem toOuterMeasure_bktCubeSum_gt_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (ZOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ |
        let Z := ZOf (θ 0) (θ 1)
        (∀ f cl, cubbyLoad c U n_max θ Z f cl ≤ cubbySize n_max) ∧
          256 * n_max < bktCubeSum c U n_max θ Z} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  let K := cubbySize n_max
  obtain ⟨hk3, h6⟩ := bktCube_budget hth
  have hk : 2 * mConc c n_max * K ≤ kIndepKick n_max := by
    simpa only [K, cubbySize_eq_slabScale_pow, one_mul] using
      mConc_mul_scale_pow_le_kIndepKick hth (a := 1) (p := 6) (by decide) (by decide)
  refine le_trans (MeasureTheory.measure_mono fun _ ⟨hc, hgt⟩ => ?_)
    (toOuterMeasure_seed2_sPrefLoad_le (M := 1) hth (by decide) hk ZOf
      (fun ld => 256 * n_max <
        ∑ f, ∑ cl, ∑ s, if 2 ≤ ld f cl s then bktTableCells (ld f cl s) else 0)
      (fun ld hld => not_lt_of_ge ?_)
      (fun ld e hgt => hgt.trans_eq (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl
        fun cl _ => (Equiv.sum_comp (e f cl) fun r =>
          if 2 ≤ ld f cl r then bktTableCells (ld f cl r) else 0).symm))
      fun {α W} _ Zfc uSlot huSlot inPre hcard hdisj hinj {Bot} _ H hh S hS => ?_)
  · exact ⟨fun f cl => (hc f cl).trans_eq (one_mul _).symm, hgt⟩
  · have hcell (m : ℕ) (hm : m ≤ 2) : (if 2 ≤ m then bktTableCells m else 0) ≤ 32 := by
      interval_cases m <;> decide
    refine le_trans (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun cl _ =>
      Finset.sum_le_sum fun s _ => hcell _ (hld f cl s)) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    linarith [numFac_mul_cubbies_mul_cubbySize_le n_max]
  · classical
    have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
    have hK_pos : 0 < K := Nat.two_pow_pos _
    have : Nonempty (Fin K) := ⟨⟨0, hK_pos⟩⟩
    have hcard' f cl : #(Zfc f cl) ≤ K := (hcard f cl).trans_eq (one_mul _)
    refine le_trans (dens_sum_nat_restrict_gt_le (blkCap := K) (D := 32 * K ^ 2 * K) (p := 160 * K)
      (μ := 160 * n_max) (a := 96 * n_max) hth hh le_rfl
      (fun fc : _ × _ => (Zfc fc.1 fc.2).image inPre)
      (fun fc => Finset.card_image_le.trans (hcard' fc.1 fc.2)) hdisj
      (fun fc ρ => ∑ s : Fin K, let ms := hashLoad uSlot (Zfc fc.1 fc.2) inPre ρ s
        if 2 ≤ ms then bktTableCells ms else 0)
      (fun fc ρ => ?_) (fun fc => ?_) ?_ (by positivity) (by omega) (by omega) h6 S
      (fun t ht => ?_)) (inv_256_pow_five_le_four hth)
    · have hsum : ∑ s : Fin K, hashLoad uSlot (Zfc fc.1 fc.2) inPre ρ s ≤ K :=
        (sum_hashLoad_eq (kExp := cubbyExp n_max) uSlot huSlot (Zfc fc.1 fc.2) inPre ρ).le.trans
          (hcard' fc.1 fc.2)
      refine le_trans (Finset.sum_le_sum fun s _ => ?_)
        (sum_bktTableCells_trunc_le (rCap := K) _ hsum)
      have hms := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hsum
      dsimp only
      split_ifs <;> omega
    · rw [Nat.cast_mul, Nat.cast_ofNat]
      simp_rw [hashLoad_restrict_eq_card_hit uSlot (Zfc fc.1 fc.2) inPre
        (fun u₁ _ u₂ _ => hinj u₁ u₂)]
      refine expect_sum_bktTableCells_le (hh.mono hk3) ((Zfc fc.1 fc.2).image inPre)
        (fun s => hashHitIndicator uSlot (Zfc fc.1 fc.2) inPre s) fun s => ?_
      exact (sum_expect_hashHitIndicator_eq (kExp := cubbyExp n_max) uSlot huSlot (Zfc fc.1 fc.2)
          inPre (fun u₁ _ u₂ _ => hinj u₁ u₂) s).le.trans
        ((div_le_one (Nat.cast_pos.mpr (Nat.two_pow_pos _))).mpr
          (by exact_mod_cast hcard' fc.1 fc.2))
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      linarith [numFac_mul_cubbies_mul_cubbySize_le n_max]
    · rw [show 160 * n_max + 96 * n_max = 256 * n_max by omega, Fintype.sum_prod_type]
      exact hS t ht

/-! ## Section 3: `facBktOverflowCount` concentration (`Seed 2`) -/

private theorem expect_ovfCubby_le {Bot α W : Type*} [Fintype Bot] [DecidableEq W]
    {c n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < cubbySize n_max)
    (Zsub : Finset α) (hZ : #Zsub ≤ 6 * cubbySize n_max) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    {H : Bot → W → Fin (cubbySize n_max)}
    (hh : IsKWiseIndependentHash (4 * Dynamic.logLogFactor n_max) H) :
    𝔼 t : Bot, ((∑ s : Fin (cubbySize n_max),
      let ms := hashLoad uSlot Zsub inPre ((Zsub.image inPre).restrict (H t)) s
      if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) ≤ 6 := by
  classical
  let K := cubbySize n_max
  let r := 4 * Dynamic.logLogFactor n_max
  have hK_pos : 0 < K := Nat.two_pow_pos _
  have hell := sixtyFive_le_logLogFactor hth
  have hfac : 6 ^ r * K ^ 2 ≤ r.factorial := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by decide : 0 < 3) r)
    have heq : 3 ^ r * (6 ^ r * K ^ 2) = 144 ^ r := by
      rw [show K = 2 ^ (6 * Dynamic.logLogFactor n_max) from rfl, ← Nat.pow_mul,
        show 6 * Dynamic.logLogFactor n_max * 2 = 3 * r by omega, Nat.pow_mul 2 3 r,
        show (2 : ℕ) ^ 3 = 8 by decide, ← Nat.mul_pow, ← Nat.mul_pow]
    exact heq.le.trans ((Nat.pow_le_pow_left (by omega) r).trans
      (Nat.pow_self_le_three_pow_mul_factorial r))
  simp_rw [Nat.cast_sum, hashLoad_restrict_eq_card_hit uSlot Zsub inPre hinj]
  rw [Finset.expect_sum_comm]
  refine le_of_le_of_eq (Finset.sum_le_sum (g := fun _ => 6 / (K : ℝ)) fun s _ => ?_) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ 6 (by positivity)])
  have hd := dens_cubby_hashHit_ge_le (pow_pos hK_pos 2) hfac uSlot huSlot Zsub hZ inPre hinj hh s
  refine le_trans (Finset.expect_le_expect fun t _ => (show _ ≤ 6 * (K : ℝ) *
      (if r ≤ #{z ∈ Zsub.image inPre | hashHitIndicator uSlot Zsub inPre s z (H t z)}
        then 1 else 0) by
    split_ifs with hgt hge
    · rw [mul_one]
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hZ)
    · exact absurd ((Nat.le_add_right r 4).trans hgt.le) hge
    · simp only [Nat.cast_zero]
      positivity
    · norm_num)) ?_
  rw [← Finset.mul_expect, Fintype.expect_boole]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  rw [Nat.cast_pow, sq, mul_one_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hK_pos.ne')]

/-- **High-probability per-facility bucket-overflow bound (`Seed 2` conditioned on `Seeds 0, 1`)**:
for any `S : Finset (Fin U)`, when every cubby has load at most `6 * cubbySize n_max`, every
facility has `facBktOverflowCount ≤ (slabScale n_max) ^ 10` outside probability
`1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))`. -/
theorem toOuterMeasure_facBktOverflow_gt_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ S f cl ≤ 6 * cubbySize n_max) ∧
        ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          facBktOverflowCount c U n_max θ S f ≤ (slabScale n_max) ^ 10} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  let L := slabScale n_max
  let K := cubbySize n_max
  have hK_eq : K = L ^ 6 := cubbySize_eq_slabScale_pow n_max
  have hk : 2 * mConc c n_max * (6 * K) ≤ kIndepKick n_max := by
    simpa only [hK_eq] using
      mConc_mul_scale_pow_le_kIndepKick hth (a := 6) (p := 6) (by decide) (by decide)
  refine toOuterMeasure_seed2_sPrefLoad_le (M := 6) hth (by decide) hk (fun _ _ => S)
    (fun ld => ¬ ∀ f, (∑ cl, ∑ s, if bktCapKick n_max < ld f cl s then ld f cl s else 0) ≤ L ^ 10)
    (fun ld hld hbad => hbad fun f => le_of_eq_of_le (Finset.sum_eq_zero fun cl _ =>
      Finset.sum_eq_zero fun r _ => ite_eq_right (not_lt_of_ge ((hld f cl r).trans
        ((by decide : 2 ≤ 4).trans (Nat.le_add_left 4 _))))) (Nat.zero_le _))
    (fun ld e hbad hall => hbad fun f => le_of_eq_of_le (Finset.sum_congr rfl fun cl _ =>
      (Equiv.sum_comp (e f cl) fun r =>
        if bktCapKick n_max < ld f cl r then ld f cl r else 0).symm) (hall f))
    fun {α W} _ Zfc uSlot huSlot inPre hcard hdisj hinj {Bot} _ H hh Ev hEv => ?_
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hK_pos : 0 < K := Nat.two_pow_pos _
  have : Nonempty (Fin K) := ⟨⟨0, hK_pos⟩⟩
  have hL_ge : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  have hr_ind : 4 * Dynamic.logLogFactor n_max ≤ 2 * mConc c n_max * (6 * K) := by
    have hell_K : Dynamic.logLogFactor n_max ≤ K := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right two_pos (show _ ≤ 6 * Dynamic.logLogFactor n_max by omega))
    nlinarith [one_le_mConc c n_max]
  let raw f (cl : Fin (cubbiesPerFac n_max)) (ρ : (Zfc f cl).image inPre → Fin K) : ℕ :=
    ∑ s : Fin K, let ms := hashLoad uSlot (Zfc f cl) inPre ρ s
      if bktCapKick n_max < ms then ms else 0
  refine dens_union_le_inv_256 (M := n_max) hn_pos Finset.univ
    ((Finset.card_univ.trans (Fintype.card_fin _)).le.trans (SuccinctWhp.numBucketsWhp_le hn_pos))
    Ev (fun f => {t : Bot | L ^ 10 < ∑ cl, raw f cl (((Zfc f cl).image inPre).restrict (H t))})
    (fun t ht => by
      obtain ⟨f, hf⟩ := Classical.not_forall.mp (hEv t ht)
      exact ⟨f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hf⟩⟩)
    fun f _ => ?_
  refine le_of_le_of_eq (dens_sum_nat_restrict_gt_le (blkCap := 6 * K) (D := 6 * K) (p := 6)
    (μ := L ^ 9) (a := L ^ 9) hth hh le_rfl (fun cl => (Zfc f cl).image inPre)
    (fun cl => Finset.card_image_le.trans (hcard f cl))
    (fun _ _ hne => hdisj fun h => hne (Prod.mk.inj h).2) (raw f)
    (fun cl ρ => le_trans (Finset.sum_le_sum (g := hashLoad uSlot (Zfc f cl) inPre ρ) fun _ _ => by
      dsimp only
      split_ifs <;> omega) ((sum_hashLoad_eq (kExp := cubbyExp n_max) uSlot huSlot
        (Zfc f cl) inPre ρ).le.trans (hcard f cl)))
    (fun cl => (expect_ovfCubby_le hth uSlot huSlot (Zfc f cl) (hcard f cl) inPre
      (fun u₁ _ u₂ _ => hinj u₁ u₂) (hh.mono hr_ind)).trans_eq Nat.cast_ofNat.symm)
    ?_ (by omega) (pow_pos (by omega) 9) le_rfl ?_ _ (fun t ht => ?_))
    (congrArg (1 / ·) (by ring))
  · have hCf : cubbiesPerFac n_max ≤ 2 * K :=
      (cubbiesPerFac_lt n_max).le.trans_eq Nat.pow_succ'
    rw [Fintype.card_fin]
    linarith [pow_succ' L 6, Nat.mul_le_mul_right (L ^ 6) (by omega : 12 ≤ L),
      Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 7 ≤ 9)]
  · rw [hK_eq, show 6 * mConc c n_max * L ^ 9 * (6 * L ^ 6) = 36 * mConc c n_max * L ^ 15 by ring]
    exact ((Nat.mul_le_mul_right _ (mConc_scaled_le_slabScale_sq hth (k := 36)
      (by decide))).trans_eq (by ring : L ^ 2 * L ^ 15 = L ^ 17)).trans
      ((Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 17 ≤ 18)).trans_eq (by ring))
  · exact (by linarith [pow_succ' L 9, Nat.mul_le_mul_right (L ^ 9) (by omega : 2 ≤ L)] :
      L ^ 9 + L ^ 9 ≤ L ^ 10).trans_lt (Finset.mem_filter.mp ht).2

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
