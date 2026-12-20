/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCode
import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seed-Prefix Facility and Cubby Load Concentration for `k`-Kick Trees

Intermediate building block toward the STOC 2022 `k`-kick tree dynamic dictionary tracked in
#5186 (not the full dictionary endpoint). This module establishes the high-probability facility
load concentration (`FacConc`, `toOuterMeasure_not_facConc_le`), high-probability joint failure
bound on `FacConc ∧ ¬ CubbyConc` (`CubbyConc`, `toOuterMeasure_facConc_and_not_cubbyConc_le`),
and deterministic 3-case cubby-level Zone-2 spillover conservation
(`sum_cubbySpillover_le_zone2Slots`) over uniformly sampled 32-seed prefixes
`KickSeedPrefix c U n_max 32` for the large-capacity quotiented `k`-kick tree supporting
Section 5.1 (printed p. 27 / PDF p. 28) of [BenderFarachColtonKuszmaulKuszmaulLiu2022]
(`arXiv:2111.00602v2`) over Thorup's double tabulation ([Thorup2013]).

The concrete `KickSeedPrefix` facility/cubby load-concentration bounds and deterministic 3-case
cubby-level Zone-2 spillover accounting in this file are **original** formalization adaptations for
seeded Word-RAM execution toward #5186 rather than verbatim transcriptions of standalone paper
lemmas.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.deltaFac`, `deltaCub`, `zone2Slots`,
  `capBackFac`, `kIndepKick`, `mConc`: per-facility and per-cubby concentration margins, Zone-2
  overflow slot budget, per-facility spillover cap, seed independence degree, and moment exponent.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.facLoad`, `cubbyLoad`, `FacConc`, `CubbyConc`:
  per-facility and per-cubby key counts under `encodeKey` and their concentration predicates.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sum_cubbySpillover_le_zone2Slots`: deterministic
  3-case cubby-level spillover conservation bounding total Zone-2 overflow by `zone2Slots n_max`
  and per-facility spillover by `capBackFac n_max + deltaFac n_max`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_not_facConc_le`,
  `toOuterMeasure_facConc_and_not_cubbyConc_le`, `cubbyLoad_le_three_of_conc`,
  `toOuterMeasure_cubbyLoad_gt_six_le`: inverse-polynomial upper bounds
  `≤ 1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` on `¬ FacConc` (`Seed 0`) and
  `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`), plus the `≤ 6 * cubbySize n_max` cubby-load
  concentration bound for `#Z_pot ≤ 2 * n_max`.

## Interface lemmas

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.one_le_mConc`, `le_slabScale_of_kickThreshold`,
  `mConc_scaled_le_slabScale_sq`, `mConc_mul_scale_pow_le_kIndepKick`, `mConc_mul_le_kIndepKick`,
  `two_mul_half_pow_mConc_le`, `redBitsKick_le_cTab_mul_bChar`: positivity of `mConc` and
  large-regime scale, moment-budget, tail, and input-width bounds reused by downstream concentration
  modules.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.facOfSeed0`, `facOfSeed0_lt`,
  `encodeKey_fac_eq_facOfSeed0`: single-seed (`Seed 0`) facility coordinate map, range bound, and
  `encodeKey` projection identity reused by downstream `Seed 2` bucket-concentration modules.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.sum_facLoad`, `sum_cubbyLoad`: exact partition
  sum identities connecting `facLoad` and `cubbyLoad` to `sum_cubbySpillover_le_zone2Slots`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.toOuterMeasure_seed_bad_of_goodTop_le`,
  `toOuterMeasure_not_goodTop_single_le`: two-stage double-tabulation union bound and single-seed
  `GoodTop` failure bound `≤ 1 / (256 * n_max ^ (SuccinctWhp.cEff c + 4))`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.1, printed p. 27 / PDF p. 28).
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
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

/-! ## Section 1: Concentration margins, scale separation, and moment budget -/

/-- Per-facility load concentration margin
`n_max / (SuccinctWhp.numBucketsWhp n_max * (8 * (slabScale n_max) ^ 2))`. -/
@[expose] def deltaFac (n_max : ℕ) : ℕ :=
  n_max / (SuccinctWhp.numBucketsWhp n_max * (8 * (slabScale n_max) ^ 2))

/-- Per-cubby load concentration margin `(slabScale n_max) ^ 4 / 64`. -/
@[expose] def deltaCub (n_max : ℕ) : ℕ :=
  (slabScale n_max) ^ 4 / 64

/-- Total Zone-2 shared backyard overflow slots
`n_max - SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max`. -/
@[expose] def zone2Slots (n_max : ℕ) : ℕ :=
  n_max - SuccinctWhp.numBucketsWhp n_max * cubbiesPerFac n_max * cubbySize n_max

/-- Per-facility Zone-2 spillover budget `8 * deltaFac n_max + cubbySize n_max` before cubby-level
margin slack. -/
@[expose] def capBackFac (n_max : ℕ) : ℕ :=
  8 * deltaFac n_max + cubbySize n_max

/-- Required `k`-wise independence degree `(slabScale n_max) ^ 28` for large-regime
double-tabulation seeds. -/
@[expose] def kIndepKick (n_max : ℕ) : ℕ :=
  (slabScale n_max) ^ 28

/-- Moment exponent `(SuccinctWhp.cEff c + 6) * (⌊log₂ n_max⌋ + 1)` for `2m`-th moment
concentration. -/
@[expose] def mConc (c n_max : ℕ) : ℕ :=
  (SuccinctWhp.cEff c + 6) * (Nat.log 2 n_max + 1)

/-- Positivity `1 ≤ mConc c n_max`. -/
theorem one_le_mConc (c n_max : ℕ) : 1 ≤ mConc c n_max :=
  Nat.mul_pos (Nat.add_pos_right _ (by decide)) (Nat.succ_pos _)

/-- Above `kickThreshold c`, `64000000000000000000 ≤ slabScale n_max`. -/
theorem le_slabScale_of_kickThreshold {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    64000000000000000000 ≤ slabScale n_max :=
  (log_ge_big_of_kickThreshold hth).trans (SuccinctWhp.log_le_scaleWhp n_max)

private theorem deltaFac_bounds {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (slabScale n_max) ^ 10 / 8 ≤ deltaFac n_max ∧
      deltaFac n_max < 2 * (slabScale n_max) ^ 10 + 1 := by
  have hFL12 := numFac_mul_scale_pow12_le hth
  have hn_le := SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max
  have hF : 0 < SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
  have hL : 0 < slabScale n_max := slabScale_pos n_max
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr
      (((by ring : _ = SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 2 *
          (8 * ((slabScale n_max) ^ 10 / 8))).trans_le
        (Nat.mul_le_mul_left _ (Nat.mul_div_le _ 8))).trans
        ((by ring : _ = SuccinctWhp.numBucketsWhp n_max * (slabScale n_max) ^ 12).trans_le hFL12)),
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      have : 0 < SuccinctWhp.numBucketsWhp n_max * (8 * (slabScale n_max) ^ 2) := by positivity
      nlinarith
        [show (slabScale n_max) ^ 12 = (slabScale n_max) ^ 2 * (slabScale n_max) ^ 10 by ring])⟩

attribute [local wram_arith] cTabKick qTabKick SuccinctWhp.qTabWhp SuccinctWhp.cEff

/-- Above `kickThreshold c`, any `k ≤ 256000000` satisfies
`k * mConc c n_max ≤ (slabScale n_max) ^ 2`. -/
theorem mConc_scaled_le_slabScale_sq {c n_max k : ℕ} (hth : kickThreshold c ≤ n_max)
    (hk : k ≤ 256000000) :
    k * mConc c n_max ≤ (slabScale n_max) ^ 2 := by
  have hC1 : 448 ≤ cTabKick c + 4 := by stride_omega
  have hQ : 32 * (SuccinctWhp.cEff c + 6) ≤ qTabKick c := by stride_omega
  set M := 16 * (cTabKick c + 4) ^ 2 * qTabKick c
  have hM_ge : 512000000 * (SuccinctWhp.cEff c + 6) ≤ 16 * M :=
    (by omega : 512000000 * (SuccinctWhp.cEff c + 6) ≤
      16 * (16 * 448 ^ 2 * (32 * (SuccinctWhp.cEff c + 6)))).trans
      (Nat.mul_le_mul_left 16
        (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hC1 2)) hQ))
  have hM_sq : 16 * M ≤ bMinKick c := by
    rw [bMinKick_eq, show 16 * (cTabKick c + 4) ^ 2 * qTabKick c = M from rfl]
    nlinarith
  have hcEff : 512000000 * (SuccinctWhp.cEff c + 6) ≤ slabScale n_max :=
    (hM_ge.trans hM_sq).trans
      ((Nat.le_log_of_pow_le Nat.one_lt_two hth).trans (SuccinctWhp.log_le_scaleWhp n_max))
  have h2k : 2 * k * (SuccinctWhp.cEff c + 6) ≤ slabScale n_max := by nlinarith
  unfold mConc
  nlinarith [SuccinctWhp.log_le_scaleWhp n_max, le_slabScale_of_kickThreshold hth]

/-- Above `kickThreshold c`, `2 * mConc c n_max * (a * (slabScale n_max) ^ p) ≤ kIndepKick n_max`
whenever `2 * a ≤ 256000000` and `p + 2 ≤ 28`. -/
theorem mConc_mul_scale_pow_le_kIndepKick {c n_max a p : ℕ} (hth : kickThreshold c ≤ n_max)
    (ha : 2 * a ≤ 256000000) (hp : p + 2 ≤ 28) :
    2 * mConc c n_max * (a * (slabScale n_max) ^ p) ≤ kIndepKick n_max :=
  calc 2 * mConc c n_max * (a * (slabScale n_max) ^ p)
      = (2 * a * mConc c n_max) * (slabScale n_max) ^ p := by ring
    _ ≤ (slabScale n_max) ^ (2 + p) :=
        (Nat.mul_le_mul_right _ (mConc_scaled_le_slabScale_sq hth ha)).trans_eq
          (Nat.pow_add _ 2 p).symm
    _ ≤ kIndepKick n_max := Nat.pow_le_pow_right (slabScale_pos n_max) (by omega)

/-- Independence budget bound `20 * mConc c n_max * (slabScale n_max) ^ 6 ≤ kIndepKick n_max`. -/
theorem mConc_mul_le_kIndepKick {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    20 * mConc c n_max * (slabScale n_max) ^ 6 ≤ kIndepKick n_max :=
  (mConc_mul_scale_pow_le_kIndepKick hth (a := 10) (p := 6) (by decide) (by decide)).trans_eq'
    (by ring)

/-- Tail bound `2 * (1 / 2) ^ mConc c n_max ≤ 1 / (256 * n_max ^ (SuccinctWhp.cEff c + 5))`. -/
theorem two_mul_half_pow_mConc_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * ((1 : ℝ) / 2) ^ mConc c n_max ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5)) := by
  have hm := log_ge_of_kickThreshold hth
  have hexp : 9 + (SuccinctWhp.cEff c + 5) * (Nat.log 2 n_max + 1) ≤ mConc c n_max := by
    unfold mConc
    nlinarith
  have hpow_nat : 512 * n_max ^ (SuccinctWhp.cEff c + 5) ≤ 2 ^ mConc c n_max := by nat_log
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  linarith [show (512 : ℝ) * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5) ≤ (2 : ℝ) ^ mConc c n_max by
    exact_mod_cast hpow_nat]

/-! ## Section 2: Facility and cubby loads and deterministic 3-case spillover conservation -/

/-- Facility load count of `S` at facility `f` under `encodeKey`. -/
@[expose] def facLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) : ℕ :=
  #{u ∈ S | (encodeKey c U n_max θ u).fac = f.val}

/-- Cubby load count of `S` at `(f, cl)` under `encodeKey`. -/
@[expose] def cubbyLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) : ℕ :=
  #{u ∈ S | (encodeKey c U n_max θ u).fac = f.val ∧ (encodeKey c U n_max θ u).cLocal = cl.val}

/-- Per-facility load concentration event: every facility load lies within `deltaFac n_max + 1`
of `n / SuccinctWhp.numBucketsWhp n_max`. -/
@[expose] def FacConc (n_max n : ℕ) (load : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ) : Prop :=
  ∀ f, load f ≤ n / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1 ∧
    n / SuccinctWhp.numBucketsWhp n_max ≤ load f + deltaFac n_max + 1

/-- Per-cubby load concentration event: every cubby load at facility `f` lies within
`deltaCub n_max + 1` of `loadF f / cubbiesPerFac n_max`. -/
@[expose] def CubbyConc (n_max : ℕ) (loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ)
    (loadC : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → ℕ) : Prop :=
  ∀ f cl, loadC f cl ≤ loadF f / cubbiesPerFac n_max + deltaCub n_max + 1 ∧
    loadF f / cubbiesPerFac n_max ≤ loadC f cl + deltaCub n_max + 1

private theorem sum_card_fiber_eq {α β : Type*} [DecidableEq β]
    (S : Finset α) (toW : α → β) (W : Finset β) (hW : ∀ u ∈ S, toW u ∈ W) :
    ∑ z : W, #(S.filter fun u => toW u = z.val) = #S := by
  rw [Finset.sum_coe_sort W (fun z => #(S.filter fun u => toW u = z))]
  exact (Finset.card_eq_sum_card_fiberwise (f := toW) (s := S) (t := W)
    fun u hu => Finset.mem_coe.mpr (hW u hu)).symm

private theorem sum_fiber_hit_card_eq {α β γ : Type*} [DecidableEq β]
    (S : Finset α) (toW : α → β) (W : Finset β) (hW : ∀ u ∈ S, toW u ∈ W)
    (hVal : β → γ) (hit : α → γ → Prop) [∀ y, DecidablePred (fun u => hit u y)]
    [DecidablePred (fun u => hit u (hVal (toW u)))] :
    ∑ z : W, (#((S.filter fun u => toW u = z.val).filter fun u => hit u (hVal z.val)) : ℝ) =
      (#(S.filter fun u => hit u (hVal (toW u))) : ℝ) := by
  rw [← Nat.cast_sum, ← sum_card_fiber_eq (S.filter fun u => hit u (hVal (toW u))) toW W
    fun u hu => hW u (Finset.mem_filter.mp hu).1]
  exact congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_congr rfl fun z _ => congrArg Finset.card <|
    Finset.ext fun u => by
      simp only [Finset.mem_filter]
      grind)

/-- Facility loads partition `S`: `∑ f, facLoad c U n_max θ S f = #S` for every `c, U, n_max, θ`.
-/
theorem sum_facLoad (c U n_max : ℕ) (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) :
    ∑ f, facLoad c U n_max θ S f = #S := by
  let toF (u : Fin U) : Fin (SuccinctWhp.numBucketsWhp n_max) :=
    ⟨(encodeKey c U n_max θ u).fac,
      Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (evalFacSeed_lt c U n_max θ _)⟩
  simpa only [facLoad, Fin.ext_iff] using
    (Finset.card_eq_sum_card_fiberwise (f := toF) (s := S) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

/-- Cubby loads partition each facility whenever `0 < cubbiesPerFac n_max`:
`∑ cl, cubbyLoad c U n_max θ S f cl = facLoad c U n_max θ S f`. -/
theorem sum_cubbyLoad {c U n_max : ℕ} (hcf : 0 < cubbiesPerFac n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    ∑ cl, cubbyLoad c U n_max θ S f cl = facLoad c U n_max θ S f := by
  have hcl (u : Fin U) : (encodeKey c U n_max θ u).cLocal < cubbiesPerFac n_max := by
    change _ % max 1 (cubbiesPerFac n_max) < cubbiesPerFac n_max
    rw [max_eq_right hcf]
    exact Nat.mod_lt _ hcf
  let toCl (u : Fin U) : Fin (cubbiesPerFac n_max) := ⟨(encodeKey c U n_max θ u).cLocal, hcl u⟩
  simpa only [cubbyLoad, facLoad, Finset.filter_filter, toCl, Fin.ext_iff] using
    (Finset.card_eq_sum_card_fiberwise (f := toCl)
      (s := S.filter fun u => (encodeKey c U n_max θ u).fac = f.val) (t := Finset.univ)
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

private theorem cubbiesPerFac_mul_deltaCub_le_deltaFac {c n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) :
    cubbiesPerFac n_max * (deltaCub n_max + 1) + 4 ≤ deltaFac n_max := by
  have hcf_ub : cubbiesPerFac n_max < 2 * (slabScale n_max) ^ 6 := by
    have h := cubbiesPerFac_lt n_max
    rwa [Nat.pow_succ, Nat.mul_comm, ← cubbySize, cubbySize_eq_slabScale_pow] at h
  set L := slabScale n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ (by omega)
  have hL4 : 1024 ≤ L ^ 4 :=
    (by omega : 1024 ≤ L).trans (Nat.le_self_pow (by decide : 4 ≠ 0) L)
  have hdiv64 := Nat.mul_div_le (L ^ 4) 64
  refine ((Nat.le_div_iff_mul_le (by decide)).mpr ?_).trans (deltaFac_bounds hth).1
  have h1 : (cubbiesPerFac n_max * (L ^ 4 / 64 + 1) + 4) * 8 ≤
      L ^ 6 * (16 * (L ^ 4 / 64) + 48) := by
    nlinarith [Nat.mul_le_mul_right (L ^ 4 / 64 + 1) hcf_ub.le]
  exact h1.trans ((Nat.mul_le_mul_left (L ^ 6) (by omega : 16 * (L ^ 4 / 64) + 48 ≤ L ^ 4)).trans_eq
    (by ring))

private theorem four_mul_fac_deltaFac_le (n_max : ℕ) :
    SuccinctWhp.numBucketsWhp n_max * (cubbiesPerFac n_max * cubbySize n_max) +
      4 * (SuccinctWhp.numBucketsWhp n_max * deltaFac n_max) ≤ n_max := by
  set F := SuccinctWhp.numBucketsWhp n_max
  have h1 : F * (8 * (slabScale n_max) ^ 2) * deltaFac n_max ≤ n_max := Nat.mul_div_le _ _
  have hL2 : 1 ≤ (slabScale n_max) ^ 2 := one_le_pow₀ (slabScale_pos n_max)
  have h4δ : 4 * deltaFac n_max ≤ n_max / F :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by
      change 4 * deltaFac n_max * F ≤ n_max
      nlinarith)
  have hsum : cubbiesPerFac n_max * cubbySize n_max + 4 * deltaFac n_max ≤ n_max / F :=
    Nat.add_le_of_le_sub h4δ (Nat.div_mul_le_self _ _)
  nlinarith [Nat.mul_le_mul_left F hsum, Nat.mul_div_le n_max F]

private theorem facSpillover_le_capBackFac {n_max n : ℕ} (hδ : 1 ≤ deltaFac n_max)
    (hn : n ≤ n_max) {loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ}
    (hfac : FacConc n_max n loadF) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    loadF f - cubbiesPerFac n_max * cubbySize n_max ≤ capBackFac n_max := by
  have hlt : n_max / SuccinctWhp.numBucketsWhp n_max - 4 * deltaFac n_max <
      cubbySize n_max * (cubbiesPerFac n_max + 1) :=
    Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  have hcf_mul : cubbySize n_max * (cubbiesPerFac n_max + 1) =
      cubbiesPerFac n_max * cubbySize n_max + cubbySize n_max := by ring
  have hhi := (hfac f).1
  have hdiv_le : n / SuccinctWhp.numBucketsWhp n_max ≤ n_max / SuccinctWhp.numBucketsWhp n_max :=
    Nat.div_le_div_right hn
  unfold capBackFac
  omega

private theorem sum_cubbySpillover_fac_le {n_max : ℕ}
    {loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ}
    {loadC : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → ℕ}
    (hcub : CubbyConc n_max loadF loadC) (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    (∑ cl, (loadC f cl - cubbySize n_max)) ≤
      (loadF f - cubbiesPerFac n_max * cubbySize n_max) +
        cubbiesPerFac n_max * (deltaCub n_max + 1) :=
  calc ∑ cl : Fin (cubbiesPerFac n_max), (loadC f cl - cubbySize n_max)
      ≤ ∑ _cl : Fin (cubbiesPerFac n_max),
          (loadF f / cubbiesPerFac n_max - cubbySize n_max + (deltaCub n_max + 1)) :=
        Finset.sum_le_sum fun cl _ => by
          have := (hcub f cl).1
          omega
    _ = cubbiesPerFac n_max * (loadF f / cubbiesPerFac n_max) -
          cubbiesPerFac n_max * cubbySize n_max + cubbiesPerFac n_max * (deltaCub n_max + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_add,
          Nat.mul_sub]
    _ ≤ (loadF f - cubbiesPerFac n_max * cubbySize n_max) +
          cubbiesPerFac n_max * (deltaCub n_max + 1) :=
        Nat.add_le_add_right (Nat.sub_le_sub_right (Nat.mul_div_le _ _) _) _

/-- **3-case cubby-level spillover conservation**: for `kickThreshold c ≤ n_max`, `n ≤ n_max`,
facility loads summing to `n` (`∑ f, loadF f = n`), and cubby loads partitioning each facility
(`∀ f, ∑ cl, loadC f cl = loadF f`), whenever `FacConc n_max n loadF` and
`CubbyConc n_max loadF loadC` hold, total cubby-full spillover across all Zone-1 cubbies is at
most `zone2Slots n_max`, and every facility's cubby-full spillover is at most
`capBackFac n_max + deltaFac n_max`. -/
theorem sum_cubbySpillover_le_zone2Slots {c n_max n : ℕ}
    (hth : kickThreshold c ≤ n_max) (hn : n ≤ n_max)
    (loadF : Fin (SuccinctWhp.numBucketsWhp n_max) → ℕ)
    (loadC : Fin (SuccinctWhp.numBucketsWhp n_max) → Fin (cubbiesPerFac n_max) → ℕ)
    (hsumF : ∑ f, loadF f = n)
    (hsumC : ∀ f, ∑ cl, loadC f cl = loadF f)
    (hfac : FacConc n_max n loadF)
    (hcub : CubbyConc n_max loadF loadC) :
    (∑ f, ∑ cl, (loadC f cl - cubbySize n_max)) ≤ zone2Slots n_max ∧
      ∀ f, (∑ cl, (loadC f cl - cubbySize n_max)) ≤ capBackFac n_max + deltaFac n_max := by
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  have hCf_half := cubbiesPerFac_mul_deltaCub_le_deltaFac hth
  have h4Fδ := four_mul_fac_deltaFac_le n_max
  have hstep := sum_cubbySpillover_fac_le hcub
  refine ⟨?_, fun f => (hstep f).trans
    (Nat.add_le_add (facSpillover_le_capBackFac (by omega) hn hfac f) (by omega))⟩
  rw [zone2Slots, mul_assoc]
  by_cases hcase3 : cubbiesPerFac n_max * cubbySize n_max + 2 * deltaFac n_max ≤
      n / SuccinctWhp.numBucketsWhp n_max
  · have hgeF f : cubbiesPerFac n_max * (cubbySize n_max + deltaCub n_max + 1) ≤ loadF f := by
      nlinarith [(hfac f).2]
    have hall_ge f cl : cubbySize n_max ≤ loadC f cl := by
      have := (Nat.le_div_iff_mul_le hcf_pos).mpr (Nat.mul_comm _ _ ▸ hgeF f)
      have := (hcub f cl).2
      omega
    simp_rw [Finset.sum_tsub_distrib Finset.univ fun cl _ => hall_ge _ cl, hsumC,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_tsub_distrib Finset.univ fun f _ =>
          (Nat.mul_le_mul_left _ (by omega)).trans (hgeF f),
      hsumF, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.sub_le_sub_right hn _
  · exact (Finset.sum_le_sum fun f _ => by
      have := (hfac f).1
      have := hstep f
      omega : _ ≤ ∑ _f : Fin (SuccinctWhp.numBucketsWhp n_max), 4 * deltaFac n_max).trans (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm]
        omega)

/-! ## Section 3: Seed-prefix projections and two-stage `GoodTop` union bound -/

private theorem map_pair_uniformOfFintype_kickSeedPrefix (c U n_max k : ℕ)
    {idx₁ idx₂ : Fin k} (hne : idx₁ ≠ idx₂) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max k)).map (fun θ => (θ idx₁, θ idx₂)) =
      PMF.uniformOfFintype (SingleKickSeed c U n_max × SingleKickSeed c U n_max) := by
  let emb : Bool ↪ Fin k :=
    ⟨fun b => if b then idx₂ else idx₁, by
      rintro (_ | _) (_ | _) h <;> simp_all [hne.symm]⟩
  rw [show (fun θ : KickSeedPrefix c U n_max k => (θ idx₁, θ idx₂)) =
      Equiv.boolArrowEquivProd (SingleKickSeed c U n_max) ∘ (fun θ b => θ (emb b)) from rfl,
    ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding emb,
    PMF.uniformOfFintype_map_equiv]

private theorem one_div_two_mul_add_self (x : ℝ≥0∞) :
    1 / (2 * x) + 1 / (2 * x) = 1 / x := by
  rw [one_div, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← add_mul, ← one_div, ENNReal.add_halves 1, one_mul, ← one_div]

/-- Two-stage double-tabulation union bound combining `GoodTop` failure with a bottom-table
density bound. -/
theorem toOuterMeasure_seed_bad_of_goodTop_le {c n_max w₀ R c_tab d b : ℕ}
    (W : Finset (Fin (2 ^ w₀)))
    (Bad : BitPackedDoubleTabulation.Seed w₀ c_tab d b b → Prop)
    (hm : (PMF.uniformOfFintype (BitPackedDoubleTabulation.Seed w₀ c_tab d b b)).toOuterMeasure
      {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max)
        W s.alpha s.top} ≤
      1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞))
    (hbot : ∀ (α : Fin (2 ^ (w₀ - 1))) (t1 : DoubleTabTopSeed (c_tab + 1) d b),
      BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max) W α t1 →
      ∀ [DecidablePred (fun t2 : DoubleTabBotSeed d b b => Bad ⟨α, t1, t2⟩)],
        (dens ({t2 : DoubleTabBotSeed d b b | Bad ⟨α, t1, t2⟩} : Finset _) : ℝ) ≤
          1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4))) :
    (PMF.uniformOfFintype (BitPackedDoubleTabulation.Seed w₀ c_tab d b b)).toOuterMeasure
      {s | Bad s} ≤ 1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  rcases Nat.eq_zero_or_pos n_max with rfl | hn_pos
  · rw [Nat.cast_zero, zero_pow (by omega), mul_zero, ENNReal.div_zero (by norm_num)]
    exact le_top
  let e := BitPackedDoubleTabulation.Seed.equivTopBot (w₀ := w₀) (c_tab := c_tab) (d := d)
    (b_char := b) (M_out := b)
  let Good (p : Fin (2 ^ (w₀ - 1)) × DoubleTabTopSeed (c_tab + 1) d b) : Prop :=
    BitPackedDoubleTabulation.GoodTop (2 ^ w₀) w₀ R c_tab d b (kIndepKick n_max) W p.1 p.2
  have htop : (PMF.uniformOfFintype _).toOuterMeasure {p | ¬ Good p} ≤
      1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
    rw [← Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst e (fun p => ¬ Good p)]
    exact hm.trans_eq (by simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat])
  have hbot_enn : ∀ p, Good p →
      (PMF.uniformOfFintype (DoubleTabBotSeed d b b)).toOuterMeasure
        {t2 | Bad (e.symm (p, t2))} ≤
        1 / (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
    rintro ⟨α, t1⟩ hp
    refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_dens_le
      {t2 : DoubleTabBotSeed d b b | Bad ⟨α, t1, t2⟩}
      ({t2 : DoubleTabBotSeed d b b | Bad ⟨α, t1, t2⟩} : Finset _)
      (fun _ ht => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
      (hbot α t1 hp)).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (Nat.cast_nonneg n_max),
      ENNReal.ofReal_natCast, one_div]
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le e Good Bad htop
    hbot_enn).trans ?_
  rw [show (256 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4) =
      2 * (128 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) by ring,
    one_div_two_mul_add_self]
  refine ENNReal.div_le_div_left ?_ 1
  exact_mod_cast Nat.mul_le_mul (by decide : 64 ≤ 128)
    (Nat.pow_le_pow_right hn_pos (by omega : SuccinctWhp.cEff c + 3 ≤ SuccinctWhp.cEff c + 4))

/-- Above `kickThreshold c`, the stage-1 reduced width `redBitsKick c n_max` fits inside
`cTabKick c * SuccinctWhp.bCharWhp n_max`. -/
theorem redBitsKick_le_cTab_mul_bChar {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    redBitsKick c n_max ≤ cTabKick c * SuccinctWhp.bCharWhp n_max := by
  have hm := log_ge_of_kickThreshold hth
  have hbm := le_bMinKick c
  have hn4 : 4 ≤ n_max := by
    unfold kickThreshold at hth
    nat_log
  have hcl : Nat.clog 2 (max n_max 4) ≤ 8 * SuccinctWhp.bCharWhp n_max := by
    have h2 : Nat.log 2 n_max + 1 ≤ 8 * SuccinctWhp.bCharWhp n_max := by stride_omega
    rw [max_eq_left hn4]
    nat_log
  rw [redBitsKick, show cTabKick c = (8 * (max c 1 + 6) + 6) * 8 by stride_omega, mul_assoc]
  exact Nat.mul_le_mul_left _ hcl

private theorem two_mul_doubleTabCodeBound_c1_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    2 * doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c) (kIndepKick n_max) ≤
      2 ^ SuccinctWhp.bCharWhp n_max := by
  refine (Nat.mul_le_mul_left 2 ?_).trans (two_mul_doubleTabCodeBound_kick_le hth)
  unfold doubleTabCodeBound dTabKick
  have hk_pos : 0 < kIndepKick n_max := pow_pos (slabScale_pos n_max) 28
  have h1 : ((cTabKick c + 1) * kIndepKick n_max) ^ (2 * (cTabKick c + 1)) ≤
      ((cTabKick c + 4) * kIndepKick n_max) ^ (2 * (cTabKick c + 4)) :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hk_pos) (by omega))
  exact Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (by omega))) _)

private theorem goodTop_stage1_term_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    ((#W * (#W - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ redBitsKick c n_max ≤
      1 / (512 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  have hbm := le_bMinKick c
  have hn_ge29 : 2 ^ 9 ≤ n_max :=
    (Nat.pow_le_pow_right two_pos (by omega : 9 ≤ bMinKick c)).trans hth
  have hn4 : 4 ≤ n_max := (by decide : 4 ≤ 2 ^ 9).trans hn_ge29
  have hW2 : #W * (#W - 1) ≤ 64 * n_max ^ 2 := by nlinarith [Nat.sub_le #W 1]
  have hn_le_2cl : n_max ≤ 2 ^ Nat.clog 2 (max n_max 4) := by
    rw [max_eq_left hn4]
    exact Nat.le_pow_clog Nat.one_lt_two n_max
  have hnat : (#W * (#W - 1)) * (512 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤
      2 ^ redBitsKick c n_max := by
    have h9 : 9 ≤ Nat.clog 2 (max n_max 4) := by
      rw [max_eq_left hn4]
      nat_log
    have hexp : 6 + Nat.clog 2 (max n_max 4) * 2 +
        (9 + Nat.clog 2 (max n_max 4) * (SuccinctWhp.cEff c + 4)) ≤ redBitsKick c n_max := by
      have : SuccinctWhp.cEff c = max c 1 := rfl
      unfold redBitsKick
      nlinarith
    exact (Nat.mul_le_mul_right _ hW2).trans (by nat_log)
  have hn_pos : 0 < n_max := by omega
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (ENNReal.natCast_div_le_natCast_div_iff (a := #W * (#W - 1)) (b := 2 ^ redBitsKick c n_max)
      (c := 1) (d := 512 * n_max ^ (SuccinctWhp.cEff c + 4))
      (by positivity) (by positivity)).2 (by simpa only [one_mul] using hnat)

private theorem goodTop_stage2_term_le {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    (2 * (doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c)
        (kIndepKick n_max) : ℝ≥0∞) ^ 2) /
      ((2 : ℝ≥0∞) ^ ((qTabKick c - 1) * SuccinctWhp.bCharWhp n_max)) ^ 2 ≤
      1 / (512 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) := by
  have hm := log_ge_of_kickThreshold hth
  have hcode_c1 := two_mul_doubleTabCodeBound_c1_le hth
  have hq2 : 2 ≤ qTabKick c := by stride_omega
  set C_bd := doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c) (kIndepKick n_max)
  set b := SuccinctWhp.bCharWhp n_max
  have h2C_sq : 2 * C_bd ^ 2 ≤ (2 ^ b) ^ 2 := by nlinarith [Nat.pow_le_pow_left hcode_c1 2]
  have hexp_b : 9 + (SuccinctWhp.cEff c + 4) * (Nat.log 2 n_max + 1) ≤
      2 * ((qTabKick c - 2) * b) := by
    have hq_sub : qTabKick c - 2 = 4 * (8 * (SuccinctWhp.cEff c + 6) + 6) := by stride_omega
    have h4b : Nat.log 2 n_max ≤ 4 * b + 3 := by stride_omega
    have hb_big : 1000 ≤ b := by stride_omega
    rw [hq_sub]
    nlinarith
  have hnat : (2 * C_bd ^ 2) * (512 * n_max ^ (SuccinctWhp.cEff c + 4)) ≤
      (2 ^ ((qTabKick c - 1) * b)) ^ 2 := by
    have hq1_eq : qTabKick c - 1 = 1 + (qTabKick c - 2) := by omega
    have h512 : 512 * n_max ^ (SuccinctWhp.cEff c + 4) ≤ 2 ^ (2 * ((qTabKick c - 2) * b)) := by
      nat_log
    have : b * 2 + 2 * ((qTabKick c - 2) * b) = (qTabKick c - 1) * b * 2 := by
      rw [hq1_eq]
      ring
    nat_log
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hdiv := (ENNReal.natCast_div_le_natCast_div_iff (a := 2 * C_bd ^ 2)
    (b := (2 ^ ((qTabKick c - 1) * b)) ^ 2) (c := 1)
    (d := 512 * n_max ^ (SuccinctWhp.cEff c + 4))
    (by positivity) (by positivity)).2 (by simpa only [one_mul] using hnat)
  push_cast at hdiv
  exact hdiv

/-- Single-seed `GoodTop` failure bound on any subset `W` of size `≤ 8 * n_max`. -/
theorem toOuterMeasure_not_goodTop_single_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (W : Finset (Fin (2 ^ SuccinctWhp.w0Whp U))) (hW : #W ≤ 8 * n_max) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s | ¬ BitPackedDoubleTabulation.GoodTop (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
        (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
        (kIndepKick n_max) W s.alpha s.top} ≤
      1 / ((256 * n_max ^ (SuccinctWhp.cEff c + 4) : ℕ) : ℝ≥0∞) := by
  have hq2 : 2 ≤ qTabKick c := by stride_omega
  have hbound_qb : 2 * doubleTabCodeBound (cTabKick c + 1) (dTabKick c) (qTabKick c)
      (kIndepKick n_max) ≤ 2 ^ ((qTabKick c - 1) * SuccinctWhp.bCharWhp n_max) :=
    (two_mul_doubleTabCodeBound_c1_le hth).trans
      (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (by omega : 0 < qTabKick c - 1)))
  refine ((BitPackedDoubleTabulation.toOuterMeasure_not_goodTop_le
    (M_out := SuccinctWhp.bCharWhp n_max) (SuccinctWhp.w0Whp_pos U) le_rfl (by omega)
    rfl hbound_qb W).trans (add_le_add (goodTop_stage1_term_le hth W hW)
      (goodTop_stage2_term_le hth))).trans_eq ?_
  rw [show (512 : ℝ≥0∞) * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4) =
      2 * (256 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 4)) by ring,
    one_div_two_mul_add_self]
  push_cast
  rfl

/-! ## Section 4: Shared moment-concentration helper -/

private theorem dens_not_forall_load_conc_le {c n_max D δ : ℕ} {Bot ι WVal γ : Type*}
    [Fintype Bot] [Fintype ι] [Fintype γ] [Nonempty γ] [DecidableEq γ]
    (hth : kickThreshold c ≤ n_max) (hcard : Fintype.card ι ≤ n_max) (hD : 0 < D)
    {W : Finset WVal} {H : Bot → WVal → γ}
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max) (fun t2 (z : W) => H t2 z.val))
    (total : ι → ℕ) (load : Bot → ι → ℕ) (gFn : ι → W → γ → ℝ)
    {μ a scale err : ℝ} (hs : 0 < scale) (ha_pos : 0 < a) (haμ : a ≤ μ)
    (h6 : 6 * (mConc c n_max : ℝ) * μ ≤ a ^ 2) (hmargin : scale * a + err ≤ (δ : ℝ) + 1)
    (hg : ∀ i, ∀ z ∈ (Finset.univ : Finset W), ∀ y, gFn i z y ∈ Set.Icc 0 1)
    (hsum_g : ∀ i t2, ∑ z : W, gFn i z (H t2 z.val) = (load t2 i : ℝ) / scale)
    (hmean : ∀ i, ((total i : ℝ) / (D : ℝ) - err) / scale ≤ ∑ z : W, 𝔼 y, gFn i z y ∧
      ∑ z : W, 𝔼 y, gFn i z y ≤ ((total i : ℝ) / (D : ℝ) + err) / scale ∧
      ∑ z : W, 𝔼 y, gFn i z y ≤ μ)
    [DecidablePred fun t2 : Bot =>
      ¬ ∀ i : ι, load t2 i ≤ total i / D + δ + 1 ∧ total i / D ≤ load t2 i + δ + 1] :
    (dens ({t2 : Bot |
      ¬ ∀ i : ι, load t2 i ≤ total i / D + δ + 1 ∧ total i / D ≤ load t2 i + δ + 1} :
        Finset Bot) : ℝ) ≤ 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let bad (i : ι) : Finset Bot :=
    {t2 : Bot | ¬ (load t2 i ≤ total i / D + δ + 1 ∧ total i / D ≤ load t2 i + δ + 1)}
  have hper (i : ι) : ((bad i).dens : ℝ) ≤ 2 * ((1 : ℝ) / 2) ^ mConc c n_max := by
    obtain ⟨hlo, hhi, hμ⟩ := hmean i
    have hconc := dens_abs_sum_sub_expect_le_two_pow (one_le_mConc c n_max) hh_ind Finset.univ
      (gFn i) (hg i) hμ ha_pos haμ h6
    have hsub : bad i ⊆ ({t2 : Bot | a ≤ |∑ z ∈ (Finset.univ : Finset W),
        (gFn i z (H t2 z.val) - 𝔼 y, gFn i z y)|} : Finset Bot) := fun t2 ht2 => by
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at ht2 ⊢
      rw [Finset.sum_sub_distrib, hsum_g i t2]
      by_contra hlt
      have hdiv_lo : ((total i / D : ℕ) : ℝ) ≤ (total i : ℝ) / (D : ℝ) :=
        (le_div_iff₀ hD_pos).mpr (by exact_mod_cast Nat.div_mul_le_self (total i) D)
      have hdiv_hi : (total i : ℝ) / (D : ℝ) < ((total i / D : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hD_pos).mpr
          (by exact_mod_cast Nat.mul_comm D _ ▸ Nat.lt_mul_div_succ (total i) hD)
      have h1 := (div_le_iff₀ hs).mp hlo
      have h2 := (le_div_iff₀ hs).mp hhi
      have ⟨hneg, hpos⟩ := abs_lt.mp (not_le.mp hlt)
      have h3 : (load t2 i : ℝ) < (∑ z : W, 𝔼 y, gFn i z y + a) * scale :=
        (div_lt_iff₀ hs).mp (by linarith)
      have h4 : (∑ z : W, 𝔼 y, gFn i z y - a) * scale < (load t2 i : ℝ) :=
        (lt_div_iff₀ hs).mp (by linarith)
      have hlt1 : (load t2 i : ℝ) < ((total i / D + δ + 1 + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      have hlt2 : ((total i / D : ℕ) : ℝ) < ((load t2 i + δ + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact ht2 ⟨Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt1), (Nat.cast_lt.mp hlt2).le⟩
    exact (show ((bad i).dens : ℝ) ≤ _ by exact_mod_cast Finset.dens_le_dens hsub).trans hconc
  have hbi_sub : ({t2 : Bot |
      ¬ ∀ i : ι, load t2 i ≤ total i / D + δ + 1 ∧ total i / D ≤ load t2 i + δ + 1} : Finset Bot) ⊆
      Finset.univ.biUnion bad := fun t ht => by
    obtain ⟨i, hi⟩ := Classical.not_forall.mp (Finset.mem_filter.mp ht).2
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hi⟩⟩
  calc (dens _ : ℝ)
      ≤ ((Finset.univ.biUnion bad).dens : ℝ) := by exact_mod_cast Finset.dens_le_dens hbi_sub
    _ ≤ ∑ i : ι, ((bad i).dens : ℝ) :=
          ((NNRat.cast_le (K := ℝ)).2 Finset.dens_biUnion_le).trans_eq (NNRat.cast_sum _ _)
    _ ≤ (Fintype.card ι : ℝ) * (2 * ((1 : ℝ) / 2) ^ mConc c n_max) :=
          (Finset.sum_le_sum fun i _ => hper i).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    _ ≤ (n_max : ℝ) * (1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5))) :=
          mul_le_mul (by exact_mod_cast hcard) (two_mul_half_pow_mConc_le hth)
            (by positivity) (by positivity)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
          rw [show SuccinctWhp.cEff c + 5 = (SuccinctWhp.cEff c + 4) + 1 by omega, pow_succ,
            ← mul_assoc, mul_one_div, mul_comm (256 * _) (n_max : ℝ), ← div_div,
            div_self (Nat.cast_ne_zero.mpr hn_pos.ne')]

/-! ## Section 5: Facility load concentration (`Seed 0`) -/

private theorem facFiber_hit_card_le_one {U n_max w₀ : ℕ} (S : Finset (Fin U))
    (toW₀ : Fin U → Fin (2 ^ w₀)) (htoW₀ : ∀ u, (toW₀ u).val = u.val >>> SuccinctWhp.bWhp n_max)
    (W₀ : Finset (Fin (2 ^ w₀))) (f : Fin (SuccinctWhp.numBucketsWhp n_max))
    (z : W₀) (y : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    #((S.filter fun u => toW₀ u = z.val).filter fun u =>
      ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ y.val) = f.val) ≤ 1 := by
  refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
  simp only [Finset.mem_filter] at hu₁ hu₂
  have hfb (u : Fin U) (hx : ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ y.val) = f.val) :
      feistelBucket (SuccinctWhp.bWhp n_max) (fun _ => y.val) u.val = f.val := by
    rw [feistelBucket, keyLow,
      Nat.mod_eq_of_lt (show y.val < 2 ^ SuccinctWhp.bWhp n_max from y.isLt),
      Nat.xor_comm, ← Nat.and_two_pow_sub_one_eq_mod]
    exact hx
  have hq (u : Fin U) (hz : toW₀ u = z.val) :
      keyQuotient (SuccinctWhp.bWhp n_max) u.val = z.val.val := by
    rw [keyQuotient, ← Nat.shiftRight_eq_div_pow, ← htoW₀ u, hz]
  exact Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq
    ((hfb u₁ hu₁.2).trans (hfb u₂ hu₂.2).symm) ((hq u₁ hu₁.1.2).trans (hq u₂ hu₂.1.2).symm))

private theorem facConc_moment_params {c n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    {sCard : ℕ} (hsCard : sCard ≤ n_max) :
    0 < (deltaFac n_max : ℝ) ∧
    (deltaFac n_max : ℝ) ≤ 2 * (slabScale n_max : ℝ) ^ 12 ∧
    (sCard : ℝ) / (SuccinctWhp.numBucketsWhp n_max : ℝ) ≤ 2 * (slabScale n_max : ℝ) ^ 12 ∧
    6 * (mConc c n_max : ℝ) * (2 * (slabScale n_max : ℝ) ^ 12) ≤ (deltaFac n_max : ℝ) ^ 2 := by
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hδ_ge := (deltaFac_bounds hth).1
  have hn_le := SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
  set L := slabScale n_max
  set δ := deltaFac n_max
  have hL9_δ : L ^ 9 ≤ δ :=
    ((Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
      ((Nat.mul_le_mul_left _ (by omega : 8 ≤ L)).trans_eq (by ring))).trans hδ_ge
  have hδ_ub : δ ≤ 2 * L ^ 12 :=
    (Nat.div_le_div_left (Nat.le_mul_of_pos_right _ (by positivity)) hF_pos).trans
      (Nat.div_le_of_le_mul (by linarith))
  have hnat6 : 12 * mConc c n_max * L ^ 12 ≤ δ ^ 2 :=
    ((Nat.mul_le_mul_right _ (mConc_scaled_le_slabScale_sq hth (by decide))).trans_eq
      (by ring)).trans
      (((Nat.pow_le_pow_right (by omega) (by decide : 14 ≤ 18)).trans_eq (by ring)).trans
        (Nat.pow_le_pow_left hL9_δ 2))
  refine ⟨Nat.cast_pos.mpr (lt_of_lt_of_le (pow_pos (by omega) 9) hL9_δ), by exact_mod_cast hδ_ub,
    (div_le_iff₀ (Nat.cast_pos.mpr hF_pos)).mpr (by exact_mod_cast (by linarith :
      sCard ≤ 2 * L ^ 12 * SuccinctWhp.numBucketsWhp n_max)),
    by linarith [(show (12 : ℝ) * (mConc c n_max : ℝ) * (L : ℝ) ^ 12 ≤ (δ : ℝ) ^ 2 by
      exact_mod_cast hnat6)]⟩

/-- Single-seed (`Seed 0`) facility assignment of `u`. -/
@[expose] def facOfSeed0 {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) (u : Fin U) : ℕ :=
  (u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
    (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      0 5 (SuccinctWhp.bWhp n_max) (by simpa only [Nat.zero_add] using hs5) s0
      ⟨(u.val >>> SuccinctWhp.bWhp n_max) % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩).val

/-- Projection identity `(encodeKey c U n_max θ u).fac = facOfSeed0 hs5 (θ 0) u`. -/
theorem encodeKey_fac_eq_facOfSeed0 {c U n_max : ℕ}
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (θ : KickSeedPrefix c U n_max 32) (u : Fin U) :
    (encodeKey c U n_max θ u).fac = facOfSeed0 hs5 (θ 0) u := by
  unfold encodeKey evalFacSeed facOfSeed0
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hs5)]

private theorem facConc_proj_eq {c U n_max : ℕ}
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (S : Finset (Fin U))
    (toW₀ : Fin U → Fin (2 ^ SuccinctWhp.w0Whp U))
    (htoW₀ : ∀ u, (toW₀ u).val = u.val >>> SuccinctWhp.bWhp n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ FacConc n_max #S (facLoad c U n_max θ S)} =
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s0 | ¬ FacConc n_max #S (fun f =>
        #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
          (MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U)
            (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
            (SuccinctWhp.bCharWhp n_max) 0 5 (SuccinctWhp.bWhp n_max)
            (show 0 + 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max from hs5) s0
            (toW₀ u)).val) = f.val})} := by
  have hproj : (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).map (fun θ => θ 0) =
      PMF.uniformOfFintype (SingleKickSeed c U n_max) := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  rw [← hproj, PMF.toOuterMeasure_map_apply]
  congr 1
  ext θ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine not_congr (iff_of_eq (congrArg (FacConc n_max #S) (funext fun f =>
    congrArg Finset.card (Finset.filter_congr fun u _ => ?_))))
  rw [encodeKey_fac_eq_facOfSeed0 hs5, facOfSeed0,
    show (⟨(u.val >>> SuccinctWhp.bWhp n_max) % 2 ^ SuccinctWhp.w0Whp U,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ SuccinctWhp.w0Whp U)) = toW₀ u from
      Fin.ext ((Nat.mod_eq_of_lt (htoW₀ u ▸ (toW₀ u).isLt)).trans (htoW₀ u).symm)]

/-- **High-probability facility load concentration (`Seed 0`)**: for `kickThreshold c ≤ n_max`
and any `S : Finset (Fin U)` with `#S ≤ n_max`, the event
`¬ FacConc n_max #S (facLoad c U n_max θ S)` has probability at most
`1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` under a uniformly random
`KickSeedPrefix c U n_max 32`. -/
theorem toOuterMeasure_not_facConc_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) (hS : #S ≤ n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ FacConc n_max #S (facLoad c U n_max θ S)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hm_ge := log_ge_of_kickThreshold hth
  have hb_ge : 16 ≤ SuccinctWhp.bCharWhp n_max := by stride_omega
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max :=
    (by decide : 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (le_trans (by decide) hb_ge))
  have hcov_out : SuccinctWhp.bWhp n_max ≤ 5 * SuccinctWhp.bCharWhp n_max := by stride_omega
  let toW₀ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) :=
    ⟨u.val >>> SuccinctWhp.bWhp n_max,
      (Nat.shiftRight_le _ _).trans_lt (u.isLt.trans_le (SuccinctWhp.le_two_pow_w0Whp U))⟩
  let W₀ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := S.image toW₀
  have hW₀ : ∀ u ∈ S, toW₀ u ∈ W₀ := fun _ hu => Finset.mem_image_of_mem _ hu
  rw [facConc_proj_eq hs5 S toW₀ (fun _ => rfl)]
  refine toOuterMeasure_seed_bad_of_goodTop_le W₀ _
    (toOuterMeasure_not_goodTop_single_le hth W₀
      (Finset.card_image_le.trans (hS.trans (Nat.le_mul_of_pos_left n_max (by decide)))))
    fun α t1 hp _ => ?_
  have hk_ind : 5 * (2 * mConc c n_max) ≤ kIndepKick n_max :=
    ((Nat.mul_assoc 5 2 _).symm.trans_le (Nat.mul_le_mul_right _ (by decide : 5 * 2 ≤ 20))).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos (slabScale_pos n_max) 6)).trans
        (mConc_mul_le_kIndepKick hth))
  let H : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) → Fin (2 ^ SuccinctWhp.w0Whp U) →
      Fin (SuccinctWhp.numBucketsWhp n_max) := fun t2 z =>
    MultiLimbDoubleTabulation.evalMultiLimb (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) 0 5
      (SuccinctWhp.bWhp n_max) (show 0 + 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max from hs5)
      ⟨α, t1, t2⟩ z
  have hh_ind : IsKWiseIndependentHash (2 * mConc c n_max) (fun t2 (z : W₀) => H t2 z.val) :=
    MultiLimbDoubleTabulation.isKWiseIndependentHash_evalMultiLimb_of_goodTop
      (Nat.lt_of_lt_of_le (by decide) hb_ge) (show 0 + 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max from hs5)
      hcov_out ((min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth))
      ⟨hp.1, hp.2.mono hk_ind⟩
  have hF_pos : 0 < SuccinctWhp.numBucketsWhp n_max := Nat.two_pow_pos _
  have : Nonempty (Fin (SuccinctWhp.numBucketsWhp n_max)) := ⟨⟨0, hF_pos⟩⟩
  obtain ⟨ha_pos, haμ, hmean_le, h6⟩ := facConc_moment_params hth hS
  let gFn (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (z : W₀)
      (y : Fin (SuccinctWhp.numBucketsWhp n_max)) : ℝ :=
    (#{u ∈ S.filter fun u => toW₀ u = z.val |
      ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ y.val) = f.val} : ℝ)
  have hmean_sum (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
      ∑ z : W₀, (𝔼 y, gFn f z y) = (#S : ℝ) / (SuccinctWhp.numBucketsWhp n_max : ℝ) := by
    rw [← Finset.expect_sum_comm]
    refine (Finset.expect_congr rfl fun y _ =>
      (sum_fiber_hit_card_eq S toW₀ W₀ hW₀ (fun _ => y)
        (fun u y => ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ y.val) = f.val)).trans
        (congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (Finset.filter_congr fun u _ => by
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.xor_comm]
          rfl)))).trans (expect_card_xor_keyLow_eq (𝕜 := ℝ) S f)
  refine le_of_eq_of_le ?_ (dens_not_forall_load_conc_le (δ := deltaFac n_max) hth
    ((Fintype.card_fin _).trans_le
      (SuccinctWhp.numBucketsWhp_le ((Nat.two_pow_pos _).trans_le hth)))
    hF_pos hh_ind (fun _ => #S)
    (fun t2 f => #{u ∈ S | ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^
      (H t2 (toW₀ u)).val) = f.val})
    gFn (scale := 1) (err := 0) one_pos ha_pos haμ h6
    (((add_zero _).trans (one_mul _)).trans_le (le_add_of_nonneg_right zero_le_one))
    (fun f z _ y => ⟨Nat.cast_nonneg _,
      Nat.cast_le_one.mpr (facFiber_hit_card_le_one S toW₀ (fun _ => rfl) W₀ f z y)⟩)
    (fun f t2 => (sum_fiber_hit_card_eq S toW₀ W₀ hW₀ (H t2)
      (fun u y => ((u.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) ^^^ y.val) = f.val)).trans
      (div_one _).symm)
    (fun f => ⟨((div_one _).trans (sub_zero _)).trans_le (hmean_sum f).ge,
      (hmean_sum f).le.trans_eq ((add_zero _).symm.trans (div_one _).symm),
      (hmean_sum f).trans_le hmean_le⟩))
  exact congrArg (fun s : Finset _ => (s.dens : ℝ))
    (Finset.filter_congr fun _ _ => by simp only [FacConc, H])

/-! ## Section 6: Joint event `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`) -/

private theorem inCub_eq_or_shiftLeft {U n_max : ℕ} (facFn : Fin U → ℕ) (u : Fin U) :
    (facFn u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))) =
      facFn u ||| (((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) <<<
        SuccinctWhp.bWhp n_max) := by
  rw [Nat.or_assoc, Nat.add_comm (SuccinctWhp.bWhp n_max) (cubbyExp n_max),
    Nat.shiftLeft_add, ← Nat.shiftLeft_or_distrib]
  exact congrArg (facFn u ||| · <<< SuccinctWhp.bWhp n_max)
    (Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft _ _)

private theorem inCub_shiftRight_eq {U n_max : ℕ} {facFn : Fin U → ℕ}
    (hfac_lt : ∀ u, facFn u < 2 ^ SuccinctWhp.bWhp n_max) (u : Fin U) :
    (facFn u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))) >>> SuccinctWhp.bWhp n_max =
      (u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max := by
  rw [inCub_eq_or_shiftLeft]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_lt_two_pow
      ((hfac_lt u).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))]
  simp

private theorem cubbyFiber_hit_card_le_two {c U n_max w₀ b : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U))
    (facFn : Fin U → ℕ) (hfac_lt : ∀ u, facFn u < 2 ^ SuccinctWhp.bWhp n_max)
    (hfac_inj : ∀ u₁ u₂ : Fin U,
      u₁.val >>> SuccinctWhp.bWhp n_max = u₂.val >>> SuccinctWhp.bWhp n_max →
      facFn u₁ = facFn u₂ →
      (u₁.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) = (u₂.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)))
    (toW₁ : Fin U → Fin (2 ^ w₀))
    (htoW₁ : ∀ u, (toW₁ u).val =
      facFn u |||
        ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
          SuccinctWhp.bWhp n_max) |||
        ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
          (SuccinctWhp.bWhp n_max + cubbyExp n_max)))
    (W₁ : Finset (Fin (2 ^ w₀))) (f : Fin (SuccinctWhp.numBucketsWhp n_max))
    (cl : Fin (cubbiesPerFac n_max)) (z : W₁) (y : Fin (2 ^ b)) :
    #(((S.filter fun u => facFn u = f.val).filter fun u => toW₁ u = z.val).filter fun u =>
      (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
        y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val) ≤ 2 := by
  have hK_lt_2Cf : cubbySize n_max < 2 * cubbiesPerFac n_max := by
    have := cubbiesPerFac_bounds hth
    rw [cubbySize_eq_slabScale_pow]
    omega
  let cOf (u : Fin U) := (u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)
  have hq (u : Fin U) : cOf u / cubbiesPerFac n_max < 2 :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm 2 _ ▸
      (Nat.and_two_pow_sub_one_lt (u.val >>> SuccinctWhp.bWhp n_max) (cubbyExp n_max)).trans
        hK_lt_2Cf)
  refine (Finset.card_le_card_of_injOn
    (fun u : Fin U => (⟨(cOf u / cubbiesPerFac n_max) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) fun u₁ hu₁ u₂ hu₂ hmap => ?_).trans_eq
    (Fintype.card_fin 2)
  simp only [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
  have hq_eq : cOf u₁ / cubbiesPerFac n_max = cOf u₂ / cubbiesPerFac n_max := by
    have hv : cOf u₁ / cubbiesPerFac n_max % 2 = cOf u₂ / cubbiesPerFac n_max % 2 :=
      congrArg Fin.val hmap
    rwa [Nat.mod_eq_of_lt (hq u₁), Nat.mod_eq_of_lt (hq u₂)] at hv
  have hc_eq : cOf u₁ = cOf u₂ := by
    rw [← Nat.div_add_mod (cOf u₁) (cubbiesPerFac n_max),
      ← Nat.div_add_mod (cOf u₂) (cubbiesPerFac n_max),
      hq_eq, Nat.ModEq.add_right_cancel' (y.val % cubbiesPerFac n_max) (hu₁.2.trans hu₂.2.symm)]
  have hsh_eq : (u₁.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max =
      (u₂.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max := by
    have hz := (htoW₁ u₁).symm.trans
      ((congrArg Fin.val (hu₁.1.2.trans hu₂.1.2.symm)).trans (htoW₁ u₂))
    simpa only [inCub_shiftRight_eq hfac_lt] using congrArg (· >>> SuccinctWhp.bWhp n_max) hz
  have huRest_eq : u₁.val >>> SuccinctWhp.bWhp n_max = u₂.val >>> SuccinctWhp.bWhp n_max := by
    rw [← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft
          (u₁.val >>> SuccinctWhp.bWhp n_max) (cubbyExp n_max),
      ← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft
          (u₂.val >>> SuccinctWhp.bWhp n_max) (cubbyExp n_max)]
    exact congrArg₂ (· ||| · <<< cubbyExp n_max) hc_eq hsh_eq
  refine Fin.ext ?_
  rw [← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft u₁.val (SuccinctWhp.bWhp n_max),
    ← Nat.and_two_pow_sub_one_or_shiftRight_shiftLeft u₂.val (SuccinctWhp.bWhp n_max),
    huRest_eq, hfac_inj u₁ u₂ huRest_eq (hu₁.1.1.2.trans hu₂.1.1.2.symm)]

private theorem cubbyConc_loadF_and_bias {c n_max sCard loadF : ℕ}
    (hth : kickThreshold c ≤ n_max) (hsCard : sCard ≤ n_max)
    (hhi : loadF ≤ sCard / SuccinctWhp.numBucketsWhp n_max + deltaFac n_max + 1) :
    loadF ≤ 3 * (slabScale n_max) ^ 12 ∧
      (loadF : ℝ) / (2 ^ SuccinctWhp.bCharWhp n_max : ℝ) ≤ 1 / 4 := by
  have hn_le := SuccinctWhp.n_max_le_two_mul_numBuckets_scale_pow12 n_max
  have hδ_ub := (deltaFac_bounds hth).2
  set L := slabScale n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hdiv_S : sCard / SuccinctWhp.numBucketsWhp n_max ≤ 2 * L ^ 12 :=
    Nat.div_le_of_le_mul (by linarith)
  have hL10_12 : 2 * L ^ 10 + 2 ≤ L ^ 12 := by
    nlinarith [show L ^ 12 = L ^ 2 * L ^ 10 by ring, one_le_pow₀ (by omega : 1 ≤ L) (n := 10),
      Nat.pow_le_pow_left (by omega : 2 ≤ L) 2]
  have hload_ub : loadF ≤ 3 * L ^ 12 := by omega
  refine ⟨hload_ub, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have h640 := bCharWhp_ge_mul_ell hth
  have h4load : 4 * loadF ≤ 2 ^ SuccinctWhp.bCharWhp n_max :=
    calc 4 * loadF ≤ 12 * L ^ 12 := by omega
      _ ≤ L ^ 8 * L ^ 12 :=
          Nat.mul_le_mul_right _ ((by omega : 12 ≤ L).trans (Nat.le_self_pow (by decide) L))
      _ = 2 ^ (20 * Dynamic.logLogFactor n_max) := by
          dsimp only [L]
          unfold slabScale
          rw [← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ SuccinctWhp.bCharWhp n_max := Nat.pow_le_pow_right two_pos (by omega)
  linarith [show (4 : ℝ) * (loadF : ℝ) ≤ (2 : ℝ) ^ SuccinctWhp.bCharWhp n_max by
    exact_mod_cast h4load]

private theorem cubbyConc_moment_params {c n_max loadF : ℕ}
    (hth : kickThreshold c ≤ n_max) (hload_ub : loadF ≤ 3 * (slabScale n_max) ^ 12) :
    0 < (deltaCub n_max : ℝ) / 4 ∧
    (deltaCub n_max : ℝ) / 4 ≤ 4 * (slabScale n_max : ℝ) ^ 6 ∧
    ((loadF : ℝ) / (cubbiesPerFac n_max : ℝ) + 1 / 4) / 2 ≤ 4 * (slabScale n_max : ℝ) ^ 6 ∧
    6 * (mConc c n_max : ℝ) * (4 * (slabScale n_max : ℝ) ^ 6) ≤
      ((deltaCub n_max : ℝ) / 4) ^ 2 := by
  have hcf_lo := cubbiesPerFac_bounds hth
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt hcf_lo
  set L := slabScale n_max
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hL4 : 4096 ≤ L ^ 4 := (by omega : 4096 ≤ L).trans (Nat.le_self_pow (by decide) _)
  have hδc_pos : 0 < deltaCub n_max := Nat.div_pos ((by decide : 64 ≤ 4096).trans hL4) (by decide)
  have hδc_ub : (deltaCub n_max : ℝ) ≤ (L : ℝ) ^ 6 := by
    exact_mod_cast (Nat.div_le_self _ 64).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hL4_δc : (L : ℝ) ^ 4 ≤ 65 * (deltaCub n_max : ℝ) := by
    have hnat : L ^ 4 ≤ 65 * deltaCub n_max := by
      have := Nat.div_add_mod (L ^ 4) 64
      unfold deltaCub
      dsimp only [L] at *
      omega
    exact_mod_cast hnat
  refine ⟨div_pos (Nat.cast_pos.mpr hδc_pos) (by norm_num),
    by linarith [show (0 : ℝ) ≤ (L : ℝ) ^ 6 by positivity], ?_, ?_⟩
  · have hrat : (loadF : ℝ) / (cubbiesPerFac n_max : ℝ) ≤ 6 * (L : ℝ) ^ 6 :=
      (div_le_iff₀ (Nat.cast_pos.mpr hcf_pos)).mpr (by
        exact_mod_cast hload_ub.trans
          (((by ring : 3 * L ^ 12 = 3 * L ^ 6 * L ^ 6) ▸
            Nat.mul_le_mul_left (3 * L ^ 6) (by omega : L ^ 6 ≤ 2 * cubbiesPerFac n_max)).trans_eq
            (by ring)))
    have hL6_1 : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
    linarith
  · have hsq : (L : ℝ) ^ 8 ≤ 67600 * ((deltaCub n_max : ℝ) / 4) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (by positivity)
        (by linarith : (L : ℝ) ^ 4 ≤ 260 * ((deltaCub n_max : ℝ) / 4)) 2,
        show (L : ℝ) ^ 8 = ((L : ℝ) ^ 4) ^ 2 by ring]
    linarith [show (1622400 : ℝ) * (mConc c n_max : ℝ) * (L : ℝ) ^ 6 ≤ (L : ℝ) ^ 8 by
      exact_mod_cast
        (Nat.mul_le_mul_right _ (mConc_scaled_le_slabScale_sq hth (by decide))).trans_eq (by ring)]

private theorem expect_cubbyHit_sum_bounds {U n_max w₀ b : ℕ} (Sf : Finset (Fin U))
    (toW₁ : Fin U → Fin (2 ^ w₀)) (W₁ : Finset (Fin (2 ^ w₀))) (hW₁ : ∀ u ∈ Sf, toW₁ u ∈ W₁)
    (cl : Fin (cubbiesPerFac n_max)) (hbias : (#Sf : ℝ) / (2 ^ b : ℝ) ≤ 1 / 4) :
    ((#Sf : ℝ) / (cubbiesPerFac n_max : ℝ) - 1 / 4) / 2 ≤
      ∑ z : W₁, (𝔼 y : Fin (2 ^ b), (#{u ∈ Sf.filter fun u => toW₁ u = z.val |
        (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) / 2) ∧
    ∑ z : W₁, (𝔼 y : Fin (2 ^ b), (#{u ∈ Sf.filter fun u => toW₁ u = z.val |
      (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
        y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val} : ℝ) / 2) ≤
      ((#Sf : ℝ) / (cubbiesPerFac n_max : ℝ) + 1 / 4) / 2 := by
  let C := cubbiesPerFac n_max
  have hC : 0 < C := Nat.zero_lt_of_lt cl.isLt
  have hB_pos : (0 : ℝ) < 2 ^ b := by positivity
  have hC_pos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hdiv_le : (C : ℝ) * ((2 ^ b / C : ℕ) : ℝ) ≤ 2 ^ b := by
    exact_mod_cast Nat.mul_div_le (2 ^ b) C
  have hdiv_lt : (2 ^ b : ℝ) < (C : ℝ) * (((2 ^ b / C : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (2 ^ b) hC
  have hpt (a : ℕ) :
      1 / (C : ℝ) - 1 / (2 ^ b : ℝ) ≤
        (𝔼 y : Fin (2 ^ b), if (a + y.val % C) % C = cl.val then (1 : ℝ) else 0) ∧
      (𝔼 y : Fin (2 ^ b), if (a + y.val % C) % C = cl.val then (1 : ℝ) else 0) ≤
        1 / (C : ℝ) + 1 / (2 ^ b : ℝ) := by
    let r := (cl.val + C - a % C) % C
    have hr : r < C := Nat.mod_lt _ hC
    have ha : a % C < C := Nat.mod_lt a hC
    have hiff (y : Fin (2 ^ b)) : (a + y.val % C) % C = cl.val ↔ y.val % C = r :=
      ⟨fun h => (Nat.add_sub_mod_mod_eq_of_modEq hC (Nat.mod_lt y.val hC) (by
        change (y.val % C + a) % C = cl.val % C
        rw [Nat.add_comm, h, Nat.mod_eq_of_lt cl.isLt])).symm, fun h => by
        rw [← Nat.mod_add_mod, h, Nat.add_mod_mod, Nat.add_comm,
          Nat.sub_add_cancel (by omega : a % C ≤ cl.val + C), Nat.add_mod_right,
          Nat.mod_eq_of_lt cl.isLt]⟩
    simp_rw [hiff]
    rw [Fintype.expect_boole, nnratCast_dens, Fintype.card_fin]
    push_cast
    have hcard : #{y : Fin (2 ^ b) | y.val % C = r} =
        2 ^ b / C + if r < 2 ^ b % C then 1 else 0 := by
      have hcount := Nat.count_modEq_card (b := 2 ^ b) hC r
      rw [Nat.mod_eq_of_lt hr] at hcount
      rw [← hcount, Nat.count_eq_card_filter_range, Finset.card_filter, Finset.card_filter,
        Fin.sum_univ_eq_sum_range (fun k => if k % C = r then 1 else 0) (2 ^ b)]
      simp only [Nat.ModEq, Nat.mod_eq_of_lt hr]
    have hlo_r : ((2 ^ b / C : ℕ) : ℝ) ≤ #{y : Fin (2 ^ b) | y.val % C = r} := by
      exact_mod_cast hcard.symm ▸ Nat.le_add_right _ _
    have hhi_r : (#{y : Fin (2 ^ b) | y.val % C = r} : ℝ) ≤ ((2 ^ b / C : ℕ) : ℝ) + 1 := by
      exact_mod_cast le_of_eq_of_le hcard (Nat.add_le_add_left (by split_ifs <;> decide) _)
    refine ⟨?_, ?_⟩
    · rw [div_sub_div _ _ hC_pos.ne' hB_pos.ne', div_le_div_iff₀ (by positivity) hB_pos]
      nlinarith [mul_le_mul_of_nonneg_left hlo_r hC_pos.le]
    · rw [div_add_div _ _ hC_pos.ne' hB_pos.ne', div_le_div_iff₀ hB_pos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hhi_r hC_pos.le]
  let cOf (u : Fin U) := (u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)
  have heq : ∑ z : W₁, (𝔼 y : Fin (2 ^ b), (#{u ∈ Sf.filter fun u => toW₁ u = z.val |
      (cOf u + y.val % C) % C = cl.val} : ℝ) / 2) =
      (∑ u ∈ Sf, 𝔼 y : Fin (2 ^ b),
        if (cOf u + y.val % C) % C = cl.val then (1 : ℝ) else 0) / 2 := by
    rw [← Finset.expect_sum_comm, ← Finset.expect_sum_comm, Finset.expect_div]
    refine Finset.expect_congr rfl fun y _ => ?_
    rw [← Finset.sum_div, sum_fiber_hit_card_eq Sf toW₁ W₁ hW₁ (fun _ => y)
      (fun u y => (cOf u + y.val % C) % C = cl.val), Finset.sum_boole]
  change ((#Sf : ℝ) / (C : ℝ) - 1 / 4) / 2 ≤ _ ∧ _ ≤ ((#Sf : ℝ) / (C : ℝ) + 1 / 4) / 2
  rw [heq]
  have hlo := Finset.card_nsmul_le_sum Sf
    (fun u => 𝔼 y : Fin (2 ^ b), if (cOf u + y.val % C) % C = cl.val then (1 : ℝ) else 0) _
    fun u _ => (hpt (cOf u)).1
  have hhi := Finset.sum_le_card_nsmul Sf
    (fun u => 𝔼 y : Fin (2 ^ b), if (cOf u + y.val % C) % C = cl.val then (1 : ℝ) else 0) _
    fun u _ => (hpt (cOf u)).2
  rw [nsmul_eq_mul] at hlo hhi
  exact ⟨by linarith [(show (#Sf : ℝ) * (1 / (C : ℝ) - 1 / (2 ^ b : ℝ)) =
      (#Sf : ℝ) / (C : ℝ) - (#Sf : ℝ) / (2 ^ b : ℝ) by ring)],
    by linarith [(show (#Sf : ℝ) * (1 / (C : ℝ) + 1 / (2 ^ b : ℝ)) =
      (#Sf : ℝ) / (C : ℝ) + (#Sf : ℝ) / (2 ^ b : ℝ) by ring)]⟩

/-- Range bound `facOfSeed0 hs5 s0 u < 2 ^ SuccinctWhp.bWhp n_max`. -/
theorem facOfSeed0_lt {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) (u : Fin U) :
    facOfSeed0 hs5 s0 u < 2 ^ SuccinctWhp.bWhp n_max :=
  Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
    (MultiLimbDoubleTabulation.evalMultiLimb _ _ _ _ _ _ 0 5 _ _ _ _).isLt

private theorem facOfSeed0_inj {c U n_max : ℕ} (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max)
    (s0 : SingleKickSeed c U n_max) (u₁ u₂ : Fin U)
    (hsh : u₁.val >>> SuccinctWhp.bWhp n_max = u₂.val >>> SuccinctWhp.bWhp n_max)
    (hfeq : facOfSeed0 hs5 s0 u₁ = facOfSeed0 hs5 s0 u₂) :
    (u₁.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) =
      (u₂.val &&& (2 ^ SuccinctWhp.bWhp n_max - 1)) := by
  dsimp only [facOfSeed0] at hfeq
  simp only [hsh] at hfeq
  refine Nat.eq_of_testBit_eq fun i => ?_
  have hi := congrArg (Nat.testBit · i) hfeq
  simp only [Nat.testBit_xor] at hi
  grind

private theorem inCub_lt_two_pow_w0Whp {c U n_max : ℕ}
    (hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (s0 : SingleKickSeed c U n_max) (u : Fin U) :
    (facOfSeed0 hs5 s0 u |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)) <<<
        SuccinctWhp.bWhp n_max) |||
      ((((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) >>> cubbyExp n_max) <<<
        (SuccinctWhp.bWhp n_max + cubbyExp n_max))) < 2 ^ SuccinctWhp.w0Whp U := by
  rw [inCub_eq_or_shiftLeft]
  refine Nat.or_lt_two_pow ((facOfSeed0_lt hs5 s0 u).trans_le (Nat.pow_le_pow_right two_pos hb)) ?_
  have hsh_le : (((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) <<<
      SuccinctWhp.bWhp n_max) ≤ u.val := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)).trans (Nat.div_mul_le_self _ _)
  exact hsh_le.trans_lt (u.isLt.trans_le (SuccinctWhp.le_two_pow_w0Whp U))

private theorem cubbyConc_proj_eq {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (S : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | FacConc n_max #S (facLoad c U n_max θ S) ∧
        ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)} =
    (PMF.uniformOfFintype (SingleKickSeed c U n_max × SingleKickSeed c U n_max)).toOuterMeasure
      {q | FacConc n_max #S (fun f => #{u ∈ S | facOfSeed0 hs5 q.1 u = f.val}) ∧
        ¬ CubbyConc n_max (fun f => #{u ∈ S | facOfSeed0 hs5 q.1 u = f.val})
          (fun f cl => #{u ∈ S | facOfSeed0 hs5 q.1 u = f.val ∧
            (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
              (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
                (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
                (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
                (2 ^ SuccinctWhp.bCharWhp n_max) q.2
                (⟨0, Nat.two_pow_pos _⟩, ⟨_, inCub_lt_two_pow_w0Whp hb hs5 q.1 u⟩)).val %
                cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val})} := by
  have hmax_cf : max 1 (cubbiesPerFac n_max) = cubbiesPerFac n_max :=
    max_eq_right (Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth))
  rw [← map_pair_uniformOfFintype_kickSeedPrefix c U n_max 32 (by decide : (0 : Fin 32) ≠ 1),
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext θ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hfac_fn : facLoad c U n_max θ S = fun f => #{u ∈ S | facOfSeed0 hs5 (θ 0) u = f.val} :=
    funext fun f => by simp only [facLoad, encodeKey_fac_eq_facOfSeed0 hs5]
  refine and_congr (iff_of_eq (congrArg (FacConc n_max #S) hfac_fn))
    (not_congr (iff_of_eq (congrArg₂ (CubbyConc n_max) hfac_fn (funext fun f => funext fun cl =>
      congrArg Finset.card (Finset.filter_congr fun u _ =>
        and_congr (by rw [encodeKey_fac_eq_facOfSeed0 hs5]) ?_)))))
  have hf_raw := encodeKey_fac_eq_facOfSeed0 hs5 θ u
  unfold encodeKey at hf_raw ⊢
  dsimp only at hf_raw ⊢
  rw [hmax_cf, hf_raw, evalSingleSeed]
  dsimp only
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Fin.isLt _)]
  have harg :
      ((⟨0 % 2 ^ SuccinctWhp.bCharWhp n_max, Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
        ⟨_ % 2 ^ SuccinctWhp.w0Whp U, Nat.mod_lt _ (Nat.two_pow_pos _)⟩) :
        Fin (2 ^ SuccinctWhp.bCharWhp n_max) × Fin (2 ^ SuccinctWhp.w0Whp U)) =
      (⟨0, Nat.two_pow_pos _⟩, ⟨_, inCub_lt_two_pow_w0Whp hb hs5 (θ 0) u⟩) :=
    Prod.ext (Fin.ext (Nat.zero_mod _))
      (Fin.ext (Nat.mod_eq_of_lt (inCub_lt_two_pow_w0Whp hb hs5 (θ 0) u)))
  rw [harg]

private theorem cubbyConc_cond_seed1_le {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U)
    (hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max) (S : Finset (Fin U))
    (hS : #S ≤ n_max) (s0 : SingleKickSeed c U n_max)
    (hs0 : FacConc n_max #S (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})) :
    (PMF.uniformOfFintype (SingleKickSeed c U n_max)).toOuterMeasure
      {s1 | ¬ CubbyConc n_max (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})
        (fun f cl => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val ∧
          (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
            (BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U)
              (SuccinctWhp.w0Whp U) (redBitsKick c n_max) (cTabKick c) (dTabKick c)
              (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max)
              (2 ^ SuccinctWhp.bCharWhp n_max) s1
              (⟨0, Nat.two_pow_pos _⟩, ⟨_, inCub_lt_two_pow_w0Whp hb hs5 s0 u⟩)).val %
              cubbiesPerFac n_max) % cubbiesPerFac n_max = cl.val})} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let toW₁ (u : Fin U) : Fin (2 ^ SuccinctWhp.w0Whp U) := ⟨_, inCub_lt_two_pow_w0Whp hb hs5 s0 u⟩
  let W₁ : Finset (Fin (2 ^ SuccinctWhp.w0Whp U)) := S.image toW₁
  have hW₁ : ∀ u ∈ S, toW₁ u ∈ W₁ := fun _ hu => Finset.mem_image_of_mem _ hu
  refine toOuterMeasure_seed_bad_of_goodTop_le W₁ _
    (toOuterMeasure_not_goodTop_single_le hth W₁ (Finset.card_image_le.trans (hS.trans (by omega))))
    fun α t1 hp _ => ?_
  have hk_ind : 2 * mConc c n_max ≤ kIndepKick n_max :=
    (by ring : 2 * mConc c n_max = 2 * mConc c n_max * (1 * (slabScale n_max) ^ 0)) ▸
      mConc_mul_scale_pow_le_kIndepKick hth (by decide) (by decide)
  have hsalted := BitPackedDoubleTabulation.isKWiseIndependentHash_evalSalted_of_goodTop
    (M_out := SuccinctWhp.bCharWhp n_max) (s_max := 2 ^ SuccinctWhp.bCharWhp n_max) le_rfl
    ((min_le_right _ _).trans (redBitsKick_le_cTab_mul_bChar hth)) ⟨hp.1, hp.2.mono hk_ind⟩
  let H := fun (t2 : DoubleTabBotSeed (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max)) (z : Fin (2 ^ SuccinctWhp.w0Whp U)) =>
    BitPackedDoubleTabulation.evalSalted (2 ^ SuccinctWhp.w0Whp U) (SuccinctWhp.w0Whp U)
      (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
      (SuccinctWhp.bCharWhp n_max) (2 ^ SuccinctWhp.bCharWhp n_max) ⟨α, t1, t2⟩
      (⟨0, Nat.two_pow_pos _⟩, z)
  have hh_ind : IsKWiseIndependentHash (2 * mConc c n_max) (fun t2 (z : W₁) => H t2 z.val) :=
    hsalted.comp (e := fun z : W₁ => (⟨0, Nat.two_pow_pos _⟩, z)) (fun _ _ h => (Prod.mk.inj h).2)
  have hFC_le_n :
      Fintype.card (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) ≤ n_max := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _ : 0 < cubbySize n_max)).trans
      ((Nat.mul_assoc _ _ _).trans_le
        ((Nat.le_add_right _ _).trans (four_mul_fac_deltaFac_le n_max)))
  have hcf_pos : 0 < cubbiesPerFac n_max := Nat.zero_lt_of_lt (cubbiesPerFac_bounds hth)
  let Sf (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :=
    S.filter fun u => facOfSeed0 hs5 s0 u = f.val
  let gFn (fc : Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) (z : W₁)
      (y : Fin (2 ^ SuccinctWhp.bCharWhp n_max)) : ℝ :=
    (#{u ∈ (Sf fc.1).filter fun u => toW₁ u = z.val |
      (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
        y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = fc.2.val} : ℝ) / 2
  obtain ⟨ha_pos, haμ, _, h6⟩ := cubbyConc_moment_params hth (le_refl (3 * (slabScale n_max) ^ 12))
  convert dens_not_forall_load_conc_le (δ := deltaCub n_max) hth hFC_le_n hcf_pos hh_ind
    (fun fc => #(Sf fc.1))
    (fun t2 fc => #{u ∈ S | facOfSeed0 hs5 s0 u = fc.1.val ∧
      (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
        (H t2 (toW₁ u)).val % cubbiesPerFac n_max) % cubbiesPerFac n_max = fc.2.val})
    gFn (scale := 2) (err := 1 / 4) (by norm_num) ha_pos haμ h6
    (by linarith [Nat.cast_nonneg (α := ℝ) (deltaCub n_max)])
    (fun fc z _ y => ⟨by positivity, (div_le_one (by norm_num)).mpr (by
      exact_mod_cast cubbyFiber_hit_card_le_two hth S (facOfSeed0 hs5 s0) (facOfSeed0_lt hs5 s0)
        (facOfSeed0_inj hs5 s0) toW₁ (fun _ => rfl) W₁ fc.1 fc.2 z y)⟩)
    (fun fc t2 => by
      dsimp only [gFn]
      rw [← Finset.sum_div, sum_fiber_hit_card_eq (Sf fc.1) toW₁ W₁
        (fun u hu => hW₁ u (Finset.mem_filter.mp hu).1) (H t2)
        (fun u y => (((u.val >>> SuccinctWhp.bWhp n_max) &&& (cubbySize n_max - 1)) +
          y.val % cubbiesPerFac n_max) % cubbiesPerFac n_max = fc.2.val), Finset.filter_filter])
    (fun fc => by
      obtain ⟨hload_ub, hbias⟩ := cubbyConc_loadF_and_bias hth hS (hs0 fc.1).1
      have hmb := expect_cubbyHit_sum_bounds (Sf fc.1) toW₁ W₁
        (fun u hu => hW₁ u (Finset.mem_filter.mp hu).1) fc.2 hbias
      exact ⟨hmb.1, hmb.2, hmb.2.trans (cubbyConc_moment_params hth hload_ub).2.2.1⟩) using 2
  exact congrArg Finset.dens
    (Finset.filter_congr fun _ _ => by simp only [CubbyConc, Prod.forall, Sf, H, toW₁])

/-- When `w0Whp U < bWhp n_max`, every facility has load at most `1`, so `CubbyConc` holds
vacuously. -/
private theorem cubbyConc_of_w0Whp_lt_bWhp {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (hw : SuccinctWhp.w0Whp U < SuccinctWhp.bWhp n_max)
    (S : Finset (Fin U)) (θ : KickSeedPrefix c U n_max 32) :
    CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S) := by
  have hcf_ge : 2 ≤ cubbiesPerFac n_max := by
    have hcf := cubbiesPerFac_bounds hth
    have hL := le_slabScale_of_kickThreshold hth
    have hL6 : 4 ≤ (slabScale n_max) ^ 6 :=
      (by decide : 4 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left (by omega) 6)
    omega
  intro f cl
  have hwu (u : Fin U) : u.val < 2 ^ SuccinctWhp.bWhp n_max :=
    (u.isLt.trans_le (SuccinctWhp.le_two_pow_w0Whp U)).trans
      (Nat.pow_lt_pow_right Nat.one_lt_two hw)
  have henc (u : Fin U) : (encodeKey c U n_max θ u).fac = u.val ^^^ evalFacSeed c U n_max θ 0 := by
    unfold encodeKey
    dsimp only
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hwu u),
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (hwu u)]
  have hfac_le1 : facLoad c U n_max θ S f ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have heq := henc a ▸ henc b ▸ (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    refine Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
    have hi := congrArg (Nat.testBit · i) heq
    simp only [Nat.testBit_xor] at hi
    grind
  have hcub_le1 : cubbyLoad c U n_max θ S f cl ≤ 1 :=
    (Finset.card_le_card fun _ hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩).trans
        hfac_le1
  have hdiv0 : facLoad c U n_max θ S f / cubbiesPerFac n_max = 0 :=
    Nat.div_eq_of_lt (lt_of_le_of_lt hfac_le1 hcf_ge)
  omega

/-- **High-probability bound on the joint event `FacConc ∧ ¬ CubbyConc` (`Seed 1` given `Seed 0`)**:
for `kickThreshold c ≤ n_max` and any `S : Finset (Fin U)` with `#S ≤ n_max`, the joint event that
`FacConc n_max #S (facLoad c U n_max θ S)` holds while
`CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)` fails has probability at most
`1 / (64 * n_max ^ (SuccinctWhp.cEff c + 3))` under a uniformly random
`KickSeedPrefix c U n_max 32`. -/
theorem toOuterMeasure_facConc_and_not_cubbyConc_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U)) (hS : #S ≤ n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | FacConc n_max #S (facLoad c U n_max θ S) ∧
        ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hm_ge := log_ge_of_kickThreshold hth
  have hb_ge : 16 ≤ SuccinctWhp.bCharWhp n_max := by stride_omega
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max :=
    (by decide : 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))
  by_cases hb : SuccinctWhp.bWhp n_max ≤ SuccinctWhp.w0Whp U
  · rw [cubbyConc_proj_eq hth hb hs5 S, ← PMF.uniformOfFintype_prod]
    refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun s0 => ?_
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hs0 : FacConc n_max #S (fun f => #{u ∈ S | facOfSeed0 hs5 s0 u = f.val})
    · exact le_trans (MeasureTheory.measure_mono fun _ h => h.2)
        (cubbyConc_cond_seed1_le hth hb hs5 S hS s0 hs0)
    · exact le_trans (MeasureTheory.measure_mono (t := ∅) fun _ h => (hs0 h.1).elim)
        (MeasureTheory.measure_empty.trans_le zero_le)
  · exact le_trans (MeasureTheory.measure_mono (t := ∅) fun θ h =>
      h.2 (cubbyConc_of_w0Whp_lt_bWhp hth (lt_of_not_ge hb) S θ))
      (MeasureTheory.measure_empty.trans_le zero_le)

/-- Under `FacConc` and `CubbyConc` on `S` (`#S ≤ n_max`), every cubby `(f, cl)` receives at most
`3 * cubbySize n_max` items. -/
theorem cubbyLoad_le_three_of_conc {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U)) (hS : #S ≤ n_max)
    (hfac : FacConc n_max #S (facLoad c U n_max θ S))
    (hcub : CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)) :
    cubbyLoad c U n_max θ S f cl ≤ 3 * cubbySize n_max := by
  let L := slabScale n_max
  have hcf_lo : L ^ 6 / 2 < cubbiesPerFac n_max := cubbiesPerFac_bounds hth
  have hL : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  have hK_eq : cubbySize n_max = L ^ 6 := cubbySize_eq_slabScale_pow n_max
  have hδ_pos : 1 ≤ deltaFac n_max := by
    have := cubbiesPerFac_mul_deltaCub_le_deltaFac hth
    omega
  have hspill := facSpillover_le_capBackFac hδ_pos hS hfac f
  have hδ_ub : deltaFac n_max < 2 * L ^ 10 + 1 := (deltaFac_bounds hth).2
  have hcap_le : capBackFac n_max ≤ cubbiesPerFac n_max * cubbySize n_max := by
    have hL2 : 34 ≤ L ^ 2 := (by omega : 34 ≤ L).trans (Nat.le_self_pow (by decide) L)
    have hK_le : cubbySize n_max ≤ L ^ 10 := hK_eq ▸ Nat.pow_le_pow_right (by omega) (by decide)
    have h17 : 17 * L ^ 10 ≤ cubbiesPerFac n_max * L ^ 6 := by
      nlinarith [show L ^ 12 = L ^ 2 * L ^ 10 by ring, show L ^ 12 = L ^ 6 * L ^ 6 by ring,
        one_le_pow₀ (by omega : 1 ≤ L) (n := 10), show L ^ 6 ≤ 2 * cubbiesPerFac n_max by omega]
    unfold capBackFac
    rw [hK_eq]
    omega
  have hdiv : facLoad c U n_max θ S f / cubbiesPerFac n_max ≤ 2 * cubbySize n_max := by
    refine Nat.div_le_of_le_mul ?_
    rw [mul_left_comm]
    omega
  have hdel_le : deltaCub n_max + 1 ≤ cubbySize n_max := by
    have h64 : 64 ≤ L ^ 4 := (by omega : 64 ≤ L).trans (Nat.le_self_pow (by decide) L)
    have hL46 : L ^ 4 ≤ cubbySize n_max := hK_eq ▸ Nat.pow_le_pow_right (by omega) (by decide)
    unfold deltaCub
    dsimp only [L] at h64 hL46
    omega
  have hc := (hcub f cl).1
  omega

/-- **High-probability `6 * cubbySize` load bound for any `#Z_pot ≤ 2 * n_max`**:
splitting `Z_pot` into two halves of size at most `n_max`, every cubby `(f, cl)` receives at
most `6 * cubbySize n_max` items outside probability `1 / (16 * n_max ^ (SuccinctWhp.cEff c + 3))`.
-/
theorem toOuterMeasure_cubbyLoad_gt_six_le {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (Z_pot : Finset (Fin U)) (hZ : #Z_pot ≤ 2 * n_max) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | ¬ ∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max} ≤
      1 / (16 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  let Z_a : Finset (Fin U) := (Z_pot.toList.take n_max).toFinset
  let Z_b : Finset (Fin U) := (Z_pot.toList.drop n_max).toFinset
  have hZa : #Z_a ≤ n_max := (List.toFinset_card_le _).trans (List.length_take_le _ _)
  have hZb : #Z_b ≤ n_max := (List.toFinset_card_le _).trans (by
    rw [List.length_drop, Z_pot.length_toList]
    omega)
  have hunion : Z_pot ⊆ Z_a ∪ Z_b := fun u hu =>
    (List.mem_append.mp
      ((List.take_append_drop n_max Z_pot.toList).symm ▸ Finset.mem_toList.mpr hu)).elim
      (fun h1 => Finset.mem_union_left _ (List.mem_toFinset.mpr h1))
      (fun h2 => Finset.mem_union_right _ (List.mem_toFinset.mpr h2))
  let D := (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)
  let Bad (S : Finset (Fin U)) := {θ : KickSeedPrefix c U n_max 32 |
    ¬ (FacConc n_max #S (facLoad c U n_max θ S) ∧
      CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S))}
  have hbad (S : Finset (Fin U)) (hS : #S ≤ n_max) :
      (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure (Bad S) ≤
        1 / (32 * D) := by
    refine (MeasureTheory.OuterMeasure.mono _ (fun θ h => by
      simp only [Bad, Set.mem_union, Set.mem_ofPred_eq] at h ⊢
      grind : Bad S ⊆ {θ | ¬ FacConc n_max #S (facLoad c U n_max θ S)} ∪
        {θ | FacConc n_max #S (facLoad c U n_max θ S) ∧
          ¬ CubbyConc n_max (facLoad c U n_max θ S) (cubbyLoad c U n_max θ S)})).trans ?_
    refine ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add (toOuterMeasure_not_facConc_le hth S hS)
        (toOuterMeasure_facConc_and_not_cubbyConc_le hth S hS))).trans_eq ?_
    rw [show (64 : ℝ≥0∞) * D = 2 * (32 * D) by ring, one_div_two_mul_add_self]
  have hsub : {θ | ¬ ∀ f cl, cubbyLoad c U n_max θ Z_pot f cl ≤ 6 * cubbySize n_max} ⊆
      Bad Z_a ∪ Bad Z_b := fun θ hbadθ => by
    by_contra hmem
    simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    refine hbadθ fun f cl => ?_
    have ha := cubbyLoad_le_three_of_conc hth θ Z_a hZa hmem.1.1 hmem.1.2 f cl
    have hb := cubbyLoad_le_three_of_conc hth θ Z_b hZb hmem.2.1 hmem.2.2 f cl
    have hcard : cubbyLoad c U n_max θ Z_pot f cl ≤
        cubbyLoad c U n_max θ Z_a f cl + cubbyLoad c U n_max θ Z_b f cl :=
      (Finset.card_le_card ((Finset.filter_subset_filter _ hunion).trans_eq
        (Finset.filter_union _ Z_a Z_b))).trans (Finset.card_union_le _ _)
    omega
  refine ((MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans
      (add_le_add (hbad Z_a hZa) (hbad Z_b hZb)))).trans_eq ?_
  rw [show (32 : ℝ≥0∞) * D = 2 * (16 * D) by ring, one_div_two_mul_add_self]

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
