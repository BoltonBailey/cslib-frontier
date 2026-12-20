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
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Tactic.FieldSimp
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
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (Section 5.1, printed p. 27 / PDF p. 28) over Thorup's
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
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Section 5.1, printed p. 27 / PDF p. 28).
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
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.Probability
open Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Bucket definitions and large-regime power bound -/

private theorem scale_pow_le_nMax {c n_max r : ℕ} (hth : kickThreshold c ≤ n_max) (hr : r ≤ 2560) :
    (slabScale n_max) ^ r ≤ n_max := by
  have hn0 : n_max ≠ 0 := ((Nat.two_pow_pos _).trans_le hth).ne'
  have h640 := bCharWhp_ge_mul_ell hth
  have hmul : Dynamic.logLogFactor n_max * r ≤ Nat.log 2 n_max := by
    unfold SuccinctWhp.bCharWhp at h640
    have := Nat.mul_le_mul_left (Dynamic.logLogFactor n_max) hr
    omega
  calc (slabScale n_max) ^ r = 2 ^ (Dynamic.logLogFactor n_max * r) := by
        rw [slabScale, ← Nat.pow_mul]
    _ ≤ 2 ^ Nat.log 2 n_max := by gcongr
    _ ≤ n_max := Nat.pow_log_le_self 2 hn0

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

/-! ## Section 4: Shared slot-load falling-moment and disjoint-restriction concentration helpers -/

private theorem cubby_inj_on_filter {U n_max w₂ : ℕ} (Z : Finset (Fin U))
    (facFn cLocalFn : Fin U → ℕ) (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂) (f cl : ℕ) :
    ∀ u₁ ∈ Z.attach.filter (fun u => facFn u.val = f ∧ cLocalFn u.val = cl),
      ∀ u₂ ∈ Z.attach.filter (fun u => facFn u.val = f ∧ cLocalFn u.val = cl),
        (⟨inPreFn u₁.val, hmem_W₂ u₁.val u₁.property⟩ : W₂) =
          ⟨inPreFn u₂.val, hmem_W₂ u₂.val u₂.property⟩ →
        uSlotOf n_max u₁.val = uSlotOf n_max u₂.val → u₁ = u₂ :=
  fun u₁ _ u₂ _ hp hs =>
    Subtype.ext (hinj_uSlot u₁.val u₁.property u₂.val u₂.property (congrArg Subtype.val hp) hs)

/-! ## Section 5: `bktCubeSum` bottom-table concentration (`Seed 2`) -/

private theorem rawBktCube_le {α W : Type*} [DecidableEq W] {kExp : ℕ}
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < 2 ^ kExp)
    (Zsub : Finset α) (hZ : #Zsub ≤ 2 ^ kExp) (inPre : α → W)
    (ρ : (Zsub.image inPre) → Fin (2 ^ kExp)) :
    (∑ s : Fin (2 ^ kExp),
      let ms := hashLoad uSlot Zsub inPre ρ s
      if 2 ≤ ms then bktTableCells ms else 0) ≤ 32 * (2 ^ kExp) ^ 3 := by
  have hsum : ∑ s : Fin (2 ^ kExp), hashLoad uSlot Zsub inPre ρ s ≤ 2 ^ kExp :=
    (sum_hashLoad_eq uSlot huSlot Zsub inPre ρ).le.trans hZ
  calc (∑ s : Fin (2 ^ kExp),
        let ms := hashLoad uSlot Zsub inPre ρ s
        if 2 ≤ ms then bktTableCells ms else 0)
      ≤ ∑ s : Fin (2 ^ kExp), 32 * hashLoad uSlot Zsub inPre ρ s * (2 ^ kExp) ^ 2 := by
        refine Finset.sum_le_sum fun s _ => ?_
        dsimp only
        have hms : hashLoad uSlot Zsub inPre ρ s ≤ 2 ^ kExp :=
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hsum
        split_ifs with h2
        · calc bktTableCells (hashLoad uSlot Zsub inPre ρ s)
              ≤ 32 * (hashLoad uSlot Zsub inPre ρ s) ^ 3 := (bktTableCells_bounds (by omega)).2
            _ = 32 * hashLoad uSlot Zsub inPre ρ s * (hashLoad uSlot Zsub inPre ρ s) ^ 2 := by ring
            _ ≤ 32 * hashLoad uSlot Zsub inPre ρ s * (2 ^ kExp) ^ 2 := by gcongr
        · exact Nat.zero_le _
    _ = 32 * (∑ s : Fin (2 ^ kExp), hashLoad uSlot Zsub inPre ρ s) * (2 ^ kExp) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 32 * 2 ^ kExp * (2 ^ kExp) ^ 2 := by gcongr
    _ = 32 * (2 ^ kExp) ^ 3 := by ring

private theorem expect_bktCube_cubby_le {Bot₂ α W : Type*} [Fintype Bot₂] [DecidableEq W]
    {kExp kIndep : ℕ} (hk3 : 3 ≤ kIndep) (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < 2 ^ kExp)
    (Zsub : Finset α) (hZ : #Zsub ≤ 2 ^ kExp) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (H : Bot₂ → W → Fin (2 ^ kExp)) (hh : IsKWiseIndependentHash kIndep H) :
    𝔼 t2 : Bot₂, ((∑ s : Fin (2 ^ kExp),
      let ms := hashLoad uSlot Zsub inPre ((Zsub.image inPre).restrict (H t2)) s
      if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) ≤ 160 * ((2 ^ kExp : ℕ) : ℝ) := by
  classical
  let B := Zsub.image inPre
  have hmean_s (s : Fin (2 ^ kExp)) :
      ∑ z ∈ B, (𝔼 v : Fin (2 ^ kExp),
        if hashHitIndicator uSlot Zsub inPre s z v then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_expect_hashHitIndicator_eq uSlot huSlot Zsub inPre hinj s,
      div_le_one (by positivity)]
    exact_mod_cast hZ
  have hexp_s (s : Fin (2 ^ kExp)) :
      𝔼 t2 : Bot₂, ((let c := #{z ∈ B | hashHitIndicator uSlot Zsub inPre s z (H t2 z)}
        if 2 ≤ c then bktTableCells c else 0 : ℕ) : ℝ) ≤ 160 := by
    have h2 := expect_choose_hit_le (hh.mono (by omega : 2 ≤ kIndep)) B
      (hashHitIndicator uSlot Zsub inPre s) (hmean_s s)
    have h3 := expect_choose_hit_le (hh.mono hk3) B
      (hashHitIndicator uSlot Zsub inPre s) (hmean_s s)
    norm_num [Nat.factorial] at h2 h3
    have hpt (t2 : Bot₂) :
        ((let c := #{z ∈ B | hashHitIndicator uSlot Zsub inPre s z (H t2 z)}
          if 2 ≤ c then bktTableCells c else 0 : ℕ) : ℝ) ≤
        192 * (((#{z ∈ B | hashHitIndicator uSlot Zsub inPre s z (H t2 z)}).choose 3 : ℕ) : ℝ) +
        256 * (((#{z ∈ B | hashHitIndicator uSlot Zsub inPre s z (H t2 z)}).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast bktTableCells_le_choose _
    refine (Finset.expect_le_expect fun t2 _ => hpt t2).trans ?_
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
    linarith
  simp_rw [Nat.cast_sum, hashLoad_restrict_eq_card_hit uSlot Zsub inPre hinj]
  rw [Finset.expect_sum_comm]
  calc ∑ s : Fin (2 ^ kExp), _
      ≤ ∑ _s : Fin (2 ^ kExp), (160 : ℝ) := Finset.sum_le_sum fun s _ => hexp_s s
    _ = 160 * ((2 ^ kExp : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private theorem bktCube_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let K := cubbySize n_max
    let μ : ℝ := 5 * (n_max : ℝ) / (K : ℝ) ^ 3
    let a : ℝ := 3 * (n_max : ℝ) / (K : ℝ) ^ 3
    0 < a ∧ a ≤ μ ∧ 6 * (mConc c n_max : ℝ) * μ ≤ a ^ 2 := by
  intro K μ a
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hK_pos : 0 < K := Nat.two_pow_pos _
  have hL_ge := le_slabScale_of_kickThreshold hth
  have hm_L2 : 20 * mConc c n_max ≤ (slabScale n_max) ^ 2 :=
    mConc_scaled_le_slabScale_sq hth (by decide)
  have hnat : 30 * mConc c n_max * K ^ 3 ≤ 9 * n_max :=
    calc 30 * mConc c n_max * K ^ 3
        = 30 * mConc c n_max * (slabScale n_max) ^ 18 := by
          rw [show K = (slabScale n_max) ^ 6 from cubbySize_eq_slabScale_pow n_max]
          ring
      _ ≤ (2 * (20 * mConc c n_max)) * (slabScale n_max) ^ 18 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * (slabScale n_max) ^ 2) * (slabScale n_max) ^ 18 := by gcongr
      _ = 2 * (slabScale n_max) ^ 20 := by ring
      _ ≤ slabScale n_max * (slabScale n_max) ^ 20 := Nat.mul_le_mul_right _ (by omega)
      _ = (slabScale n_max) ^ 21 := by ring
      _ ≤ n_max := scale_pow_le_nMax hth (by decide)
      _ ≤ 9 * n_max := by omega
  refine ⟨by positivity, ?_, ?_⟩
  · dsimp only [a, μ]
    gcongr
    norm_num
  have hr : 30 * (mConc c n_max : ℝ) * (K : ℝ) ^ 3 ≤ 9 * (n_max : ℝ) := by exact_mod_cast hnat
  dsimp only [μ, a]
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc 6 * (mConc c n_max : ℝ) * (5 * (n_max : ℝ) / (K : ℝ) ^ 3) * ((K : ℝ) ^ 3) ^ 2
      = (30 * (mConc c n_max : ℝ) * (K : ℝ) ^ 3) * (n_max : ℝ) := by
        field_simp
        ring
    _ ≤ (9 * (n_max : ℝ)) * (n_max : ℝ) := by gcongr
    _ = (3 * (n_max : ℝ)) ^ 2 := by ring

private theorem bktCubeSum_mean_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z : Finset (Fin U))
    (facFn cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max * cubbySize n_max) H) :
    let F := SuccinctWhp.numBucketsWhp n_max
    let Cf := cubbiesPerFac n_max
    let K := cubbySize n_max
    let uSlot (u : {v : Fin U // v ∈ Z}) : ℕ := uSlotOf n_max u.val
    let inPre (u : {v : Fin U // v ∈ Z}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
    let Zfc (fc : Fin F × Fin Cf) :=
      Z.attach.filter fun u => facFn u.val = fc.1.val ∧ cLocalFn u.val = fc.2.val
    ∑ fc ∈ (Finset.univ : Finset (Fin F × Fin Cf)),
      (𝔼 t2 : Bot₂, ((∑ s : Fin K,
        let ms := hashLoad uSlot (Zfc fc) inPre (((Zfc fc).image inPre).restrict (H t2)) s
        if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) / (32 * (K : ℝ) ^ 3)) ≤
      5 * (n_max : ℝ) / (K : ℝ) ^ 3 := by
  intro F Cf K uSlot inPre Zfc
  have hk3 : 3 ≤ 2 * mConc c n_max * K := by
    have hm1 := one_le_mConc c n_max
    have hL := le_slabScale_of_kickThreshold hth
    have hK4 : 4 ≤ K := by
      rw [show K = (slabScale n_max) ^ 6 from cubbySize_eq_slabScale_pow n_max]
      exact (by decide : 4 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left (by omega) 6)
    nlinarith
  have hK_pos : 0 < K := Nat.two_pow_pos _
  have hper (fc : Fin F × Fin Cf) :
      (𝔼 t2 : Bot₂, ((∑ s : Fin K,
        let ms := hashLoad uSlot (Zfc fc) inPre (((Zfc fc).image inPre).restrict (H t2)) s
        if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) / (32 * (K : ℝ) ^ 3)) ≤
        5 / (K : ℝ) ^ 2 := by
    have hcard : #(Zfc fc) ≤ K := by
      have h := hcub_le fc.1 fc.2
      rwa [← attach_map_val (s := Z), filter_map, card_map] at h
    have hexp := expect_bktCube_cubby_le hk3 uSlot (fun u => uSlotOf_lt n_max u.val)
      (Zfc fc) hcard inPre (cubby_inj_on_filter Z facFn cLocalFn inPreFn hinj_uSlot W₂ hmem_W₂
        fc.1.val fc.2.val) H hh_ind
    simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← div_eq_mul_inv]
    calc _ ≤ (160 * (K : ℝ)) / (32 * (K : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right hexp (by positivity)
      _ = 5 / (K : ℝ) ^ 2 := by
            field_simp
            ring
  calc ∑ fc ∈ (Finset.univ : Finset (Fin F × Fin Cf)), _
      ≤ ∑ _fc ∈ (Finset.univ : Finset (Fin F × Fin Cf)), (5 / (K : ℝ) ^ 2) :=
        Finset.sum_le_sum fun fc _ => hper fc
    _ = ((F * Cf : ℕ) : ℝ) * (5 / (K : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((n_max : ℝ) / (K : ℝ)) * (5 / (K : ℝ) ^ 2) := by
        gcongr
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast numFac_mul_cubbies_mul_cubbySize_le n_max
    _ = 5 * (n_max : ℝ) / (K : ℝ) ^ 3 := by ring

private theorem cubby_image_pairwiseDisjoint {U w₂ : ℕ} {ι : Type*} [Fintype ι]
    (Z : Finset (Fin U))
    (facFn cLocalFn : Fin U → ℕ) (inPreFn : Fin U → Fin (2 ^ w₂))
    (hdisj_cub : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      (facFn u₁ ≠ facFn u₂ ∨ cLocalFn u₁ ≠ cLocalFn u₂) → inPreFn u₁ ≠ inPreFn u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (toFac toCl : ι → ℕ)
    (hinjIdx : ∀ i₁ i₂ : ι, toFac i₁ = toFac i₂ → toCl i₁ = toCl i₂ → i₁ = i₂) :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i₁ i₂ =>
      Disjoint
        ((Z.attach.filter fun u => facFn u.val = toFac i₁ ∧ cLocalFn u.val = toCl i₁).image
          fun u => (⟨inPreFn u.val, hmem_W₂ u.val u.property⟩ : W₂))
        ((Z.attach.filter fun u => facFn u.val = toFac i₂ ∧ cLocalFn u.val = toCl i₂).image
          fun u => (⟨inPreFn u.val, hmem_W₂ u.val u.property⟩ : W₂)) := by
  intro i₁ _ i₂ _ hne
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hz₁
  obtain ⟨u₂, hu₂, hzeq⟩ := Finset.mem_image.mp hz₂
  obtain ⟨_, hf₁, hc₁⟩ := Finset.mem_filter.mp hu₁
  obtain ⟨_, hf₂, hc₂⟩ := Finset.mem_filter.mp hu₂
  exact hdisj_cub u₁.val u₁.property u₂.val u₂.property (by grind) (congrArg Subtype.val hzeq.symm)

private theorem bktCubeSum_bot_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (Z : Finset (Fin U))
    (facFn : Fin U → ℕ) (cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ Z | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hdisj_cub : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      (facFn u₁ ≠ facFn u₂ ∨ cLocalFn u₁ ≠ cLocalFn u₂) → inPreFn u₁ ≠ inPreFn u₂)
    (hinj_uSlot : ∀ u₁ ∈ Z, ∀ u₂ ∈ Z,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ Z, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (2 * mConc c n_max * cubbySize n_max) H)
    [inst : DecidablePred (fun t2 : Bot₂ => 256 * n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
        ∑ s : Fin (cubbySize n_max),
          let ms := #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
            (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
          if 2 ≤ ms then bktTableCells ms else 0)] :
    (dens ({t2 : Bot₂ | 256 * n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
        ∑ s : Fin (cubbySize n_max),
          let ms := #{u ∈ Z.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
            (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
          if 2 ≤ ms then bktTableCells ms else 0} : Finset Bot₂) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have : Nonempty (Fin (cubbySize n_max)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hK_pos : (0 : ℝ) < cubbySize n_max := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  let F := SuccinctWhp.numBucketsWhp n_max
  let Cf := cubbiesPerFac n_max
  let K := cubbySize n_max
  let uSlot (u : {v : Fin U // v ∈ Z}) : ℕ := uSlotOf n_max u.val
  let inPre (u : {v : Fin U // v ∈ Z}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
  let Zfc (fc : Fin F × Fin Cf) : Finset {v : Fin U // v ∈ Z} :=
    Z.attach.filter fun u => facFn u.val = fc.1.val ∧ cLocalFn u.val = fc.2.val
  let Bfc (fc : Fin F × Fin Cf) : Finset W₂ := (Zfc fc).image inPre
  have hZfc_card (fc : Fin F × Fin Cf) : #(Zfc fc) ≤ K := by
    have h := hcub_le fc.1 fc.2
    rwa [← attach_map_val (s := Z), filter_map, card_map] at h
  have hB_disj := cubby_image_pairwiseDisjoint Z facFn cLocalFn inPreFn hdisj_cub W₂ hmem_W₂
    (fun fc : Fin F × Fin Cf => fc.1.val) (fun fc => fc.2.val)
    (fun _ _ hf hc => Prod.ext (Fin.ext hf) (Fin.ext hc))
  let score (fc : Fin F × Fin Cf) (ρ : Bfc fc → Fin K) : ℝ :=
    ((∑ s : Fin K, let ms := hashLoad uSlot (Zfc fc) inPre ρ s
      if 2 ≤ ms then bktTableCells ms else 0 : ℕ) : ℝ) / (32 * (K : ℝ) ^ 3)
  have hscore_Icc : ∀ fc ∈ (Finset.univ : Finset (Fin F × Fin Cf)), ∀ ρ,
      score fc ρ ∈ Set.Icc 0 1 := fun fc _ ρ => ⟨by positivity, by
    rw [div_le_one (by positivity : (0 : ℝ) < 32 * (K : ℝ) ^ 3)]
    exact_mod_cast rawBktCube_le uSlot (fun u => uSlotOf_lt n_max u.val) (Zfc fc) (hZfc_card fc)
      inPre ρ⟩
  obtain ⟨ha_pos, haμ, h6⟩ := bktCube_moment_budget hth
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh_ind le_rfl
    Finset.univ Bfc (fun fc _ => Finset.card_image_le.trans (hZfc_card fc))
    hB_disj score hscore_Icc
    (bktCubeSum_mean_le hth Z facFn cLocalFn hcub_le inPreFn hinj_uSlot W₂ hmem_W₂ H hh_ind)
    ha_pos haμ h6
  refine ((NNRat.cast_le (K := ℝ)).mpr (Finset.dens_le_dens fun t2 ht2 => ?_)).trans
    (hconc.trans ?_)
  · rw [Finset.mem_filter] at ht2 ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hthresh : 5 * (n_max : ℝ) / (K : ℝ) ^ 3 + 3 * (n_max : ℝ) / (K : ℝ) ^ 3 =
        ((256 * n_max : ℕ) : ℝ) / (32 * (K : ℝ) ^ 3) := by
      push_cast
      ring
    rw [hthresh]
    dsimp only [score]
    rw [← Finset.sum_div, ← Nat.cast_sum]
    refine div_lt_div_of_pos_right (Nat.cast_lt.mpr ?_) (by positivity)
    rw [Fintype.sum_prod_type]
    exact ht2.2.trans_eq (Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun cl _ =>
      Finset.sum_congr rfl fun s _ => by rw [hashLoad_filter_and_eq])
  · refine (two_mul_half_pow_mConc_le hth).trans ?_
    have hn1 : (1 : ℝ) ≤ n_max := by exact_mod_cast hn_pos
    gcongr
    omega

/-! ## Section 6: `facBktOverflowCount` bottom-table concentration (`Seed 2`) -/

private theorem six_pow_mul_L12_le_factorial {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    6 ^ (4 * Dynamic.logLogFactor n_max) * (slabScale n_max) ^ 12 ≤
      (4 * Dynamic.logLogFactor n_max).factorial := by
  have hell := sixtyFive_le_logLogFactor hth
  set r := 4 * Dynamic.logLogFactor n_max
  have h1 : (3 * 48) ^ r ≤ 3 ^ r * r.factorial :=
    (Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_self_le_three_pow_mul_factorial r)
  rw [Nat.mul_pow] at h1
  have h48 : 48 ^ r ≤ r.factorial := Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h6L : 6 ^ r * (slabScale n_max) ^ 12 = 48 ^ r := by
    rw [show (48 : ℕ) = 6 * 8 by decide, Nat.mul_pow, show (8 : ℕ) = 2 ^ 3 by decide,
      ← Nat.pow_mul, slabScale, ← Nat.pow_mul]
    congr 2
    dsimp only [r]
    ring
  rwa [h6L]

private theorem expect_ovfSlot_le {Bot₂ α W : Type*} [Fintype Bot₂] [DecidableEq W]
    {c n_max kIndep : ℕ} (hth : kickThreshold c ≤ n_max)
    (hr_ind : 4 * Dynamic.logLogFactor n_max ≤ kIndep)
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < cubbySize n_max)
    (Zsub : Finset α) (hZ : #Zsub ≤ 6 * cubbySize n_max) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (H : Bot₂ → W → Fin (cubbySize n_max)) (hh : IsKWiseIndependentHash kIndep H)
    (s : Fin (cubbySize n_max)) [instHit : DecidableRel (hashHitIndicator uSlot Zsub inPre s)] :
    let B := Zsub.image inPre
    𝔼 t2 : Bot₂, ((if bktCapKick n_max < #{z ∈ B |
        hashHitIndicator uSlot Zsub inPre s z (H t2 z)} then
      #{z ∈ B | hashHitIndicator uSlot Zsub inPre s z (H t2 z)} else 0 : ℕ) : ℝ) ≤
      6 / (cubbySize n_max : ℝ) := by
  intro B
  let K := cubbySize n_max
  let r := 4 * Dynamic.logLogFactor n_max
  have hK_pos : 0 < K := Nat.two_pow_pos _
  have hmean : ∑ z ∈ B,
      (𝔼 v : Fin K, if hashHitIndicator uSlot Zsub inPre s z v then (1 : ℝ) else 0) ≤ 6 := by
    let _ : DecidableRel (hashHitIndicator (K := 2 ^ cubbyExp n_max) uSlot Zsub inPre s) := instHit
    exact (sum_expect_hashHitIndicator_eq (kExp := cubbyExp n_max)
        uSlot huSlot Zsub inPre hinj s).le.trans
      ((div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hZ))
  have hd := dens_card_hit_ge_le (hh.mono hr_ind) B (hashHitIndicator uSlot Zsub inPre s) hmean
  let evR : Finset Bot₂ :=
    {t2 : Bot₂ | r ≤ #{z ∈ B | hashHitIndicator uSlot Zsub inPre s z (H t2 z)}}
  have hd_le : (dens evR : ℝ) ≤ 1 / (K : ℝ) ^ 2 := by
    have hK2 : (K : ℝ) ^ 2 = (slabScale n_max : ℝ) ^ 12 := by
      rw [show (K : ℝ) = (slabScale n_max : ℝ) ^ 6 by
        exact_mod_cast cubbySize_eq_slabScale_pow n_max]
      ring
    have hreal_fac : (6 : ℝ) ^ r * (slabScale n_max : ℝ) ^ 12 ≤ (r.factorial : ℝ) := by
      exact_mod_cast six_pow_mul_L12_le_factorial hth
    have hL_pos : 0 < slabScale n_max := slabScale_pos n_max
    rw [hK2, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (6 : ℝ) ^ r)
    calc (6 : ℝ) ^ r * ((dens evR : ℝ) * (slabScale n_max : ℝ) ^ 12)
        = (dens evR : ℝ) * ((6 : ℝ) ^ r * (slabScale n_max : ℝ) ^ 12) := by ring
      _ ≤ (r.factorial : ℝ) * (dens evR : ℝ) := by
            rw [mul_comm (r.factorial : ℝ)]
            gcongr
      _ ≤ (6 : ℝ) ^ r * 1 := by simpa only [mul_one] using hd
  refine (Finset.expect_le_expect fun t2 _ => (show _ ≤ (6 * (K : ℝ)) *
      (if r ≤ #{z ∈ B | hashHitIndicator uSlot Zsub inPre s z (H t2 z)} then 1 else 0) by
    split_ifs with hgt hge
    · rw [mul_one]
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hZ)
    · exfalso
      unfold bktCapKick at hgt
      omega
    · simp only [Nat.cast_zero]
      positivity
    · norm_num)).trans ?_
  rw [← Finset.mul_expect, Fintype.expect_boole]
  calc (6 * (K : ℝ)) * (dens evR : ℝ) ≤ (6 * (K : ℝ)) * (1 / (K : ℝ) ^ 2) := by gcongr
    _ = 6 / (K : ℝ) := by field_simp

private theorem expect_ovfCubby_le {Bot₂ α W : Type*} [Fintype Bot₂] [DecidableEq W]
    {c n_max kIndep : ℕ} (hth : kickThreshold c ≤ n_max)
    (hr_ind : 4 * Dynamic.logLogFactor n_max ≤ kIndep)
    (uSlot : α → ℕ) (huSlot : ∀ u, uSlot u < cubbySize n_max)
    (Zsub : Finset α) (hZ : #Zsub ≤ 6 * cubbySize n_max) (inPre : α → W)
    (hinj : ∀ u₁ ∈ Zsub, ∀ u₂ ∈ Zsub, inPre u₁ = inPre u₂ → uSlot u₁ = uSlot u₂ → u₁ = u₂)
    (H : Bot₂ → W → Fin (cubbySize n_max)) (hh : IsKWiseIndependentHash kIndep H) :
    𝔼 t2 : Bot₂, ((∑ s : Fin (cubbySize n_max),
      let ms := hashLoad uSlot Zsub inPre ((Zsub.image inPre).restrict (H t2)) s
      if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) ≤ 6 := by
  classical
  have hK_pos : 0 < cubbySize n_max := Nat.two_pow_pos _
  simp_rw [Nat.cast_sum, hashLoad_restrict_eq_card_hit uSlot Zsub inPre hinj]
  rw [Finset.expect_sum_comm]
  calc ∑ s : Fin (cubbySize n_max), _
      ≤ ∑ _s : Fin (cubbySize n_max), (6 / (cubbySize n_max : ℝ)) :=
        Finset.sum_le_sum fun s _ =>
          expect_ovfSlot_le hth hr_ind uSlot huSlot Zsub hZ inPre hinj H hh s
    _ = 6 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ 6 (by positivity)]

private theorem facOvf_moment_budget {c n_max : ℕ} (hth : kickThreshold c ≤ n_max) :
    let L := slabScale n_max
    let μ : ℝ := (L : ℝ) ^ 4 / 12
    0 < μ ∧ 2 ≤ μ ∧ 6 * (mConc c n_max : ℝ) * μ ≤ μ ^ 2 := by
  intro L μ
  have hL_ge : 64000000000000000000 ≤ L := le_slabScale_of_kickThreshold hth
  have hL_pos : 0 < L := by omega
  have hm_L4 : 72 * mConc c n_max ≤ L ^ 4 :=
    calc 72 * mConc c n_max ≤ L ^ 2 := mConc_scaled_le_slabScale_sq hth (by decide)
      _ ≤ L ^ 4 := Nat.pow_le_pow_right hL_pos (by decide)
  refine ⟨by positivity, ?_, ?_⟩
  · have h24 : 24 ≤ L ^ 4 :=
      (by decide : 24 ≤ 3 ^ 4).trans (Nat.pow_le_pow_left (by omega : 3 ≤ L) 4)
    dsimp only [μ]
    cast_linarith [h24]
  · dsimp only [μ]
    cast_nlinarith [hm_L4, pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) 4]

private theorem facBktOverflow_mean_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U))
    (facFn cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ S | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hinj_uSlot : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ S, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (12 * mConc c n_max * cubbySize n_max) H)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    let Cf := cubbiesPerFac n_max
    let K := cubbySize n_max
    let uSlot (u : {v : Fin U // v ∈ S}) : ℕ := uSlotOf n_max u.val
    let inPre (u : {v : Fin U // v ∈ S}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
    let Zcl (cl : Fin Cf) :=
      S.attach.filter fun u => facFn u.val = f.val ∧ cLocalFn u.val = cl.val
    ∑ cl ∈ (Finset.univ : Finset (Fin Cf)),
      (𝔼 t2 : Bot₂, ((∑ s : Fin K,
        let ms := hashLoad uSlot (Zcl cl) inPre (((Zcl cl).image inPre).restrict (H t2)) s
        if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) / (6 * (K : ℝ))) ≤
      (slabScale n_max : ℝ) ^ 4 / 12 := by
  intro Cf K uSlot inPre Zcl
  have hr_ind : 4 * Dynamic.logLogFactor n_max ≤ 12 * mConc c n_max * K := by
    have hell_K : Dynamic.logLogFactor n_max ≤ K :=
      (@Nat.lt_two_pow_self (Dynamic.logLogFactor n_max)).le.trans
        (Nat.pow_le_pow_right two_pos (by
          unfold cubbyExp
          omega))
    have hm1 := one_le_mConc c n_max
    nlinarith
  have hK_pos : 0 < K := Nat.two_pow_pos _
  have hper (cl : Fin Cf) :
      (𝔼 t2 : Bot₂, ((∑ s : Fin K,
        let ms := hashLoad uSlot (Zcl cl) inPre (((Zcl cl).image inPre).restrict (H t2)) s
        if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) / (6 * (K : ℝ))) ≤ 1 / (K : ℝ) := by
    have hcard : #(Zcl cl) ≤ 6 * K := by
      have h := hcub_le f cl
      rwa [← attach_map_val (s := S), filter_map, card_map] at h
    have hexp := expect_ovfCubby_le hth hr_ind uSlot (fun u => uSlotOf_lt n_max u.val)
      (Zcl cl) hcard inPre (cubby_inj_on_filter S facFn cLocalFn inPreFn hinj_uSlot W₂ hmem_W₂
        f.val cl.val) H hh_ind
    simp_rw [div_eq_mul_inv, ← Finset.expect_mul, ← div_eq_mul_inv]
    calc _ ≤ 6 / (6 * (K : ℝ)) := by gcongr
      _ = 1 / (K : ℝ) := by field_simp
  calc ∑ cl ∈ (Finset.univ : Finset (Fin Cf)), _
      ≤ ∑ _cl ∈ (Finset.univ : Finset (Fin Cf)), (1 / (K : ℝ)) :=
        Finset.sum_le_sum fun cl _ => hper cl
    _ = (Cf : ℝ) / (K : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
          ← div_eq_mul_inv]
    _ ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hCf_le : Cf ≤ 2 * K := by
          have h := (cubbiesPerFac_lt n_max).le
          rwa [Nat.pow_succ', ← show K = 2 ^ cubbyExp n_max from rfl] at h
        exact_mod_cast hCf_le
    _ ≤ (slabScale n_max : ℝ) ^ 4 / 12 := (facOvf_moment_budget hth).2.1

private theorem facBktOverflow_per_fac_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U))
    (facFn : Fin U → ℕ) (cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ S | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hdisj_cub : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      (facFn u₁ ≠ facFn u₂ ∨ cLocalFn u₁ ≠ cLocalFn u₂) → inPreFn u₁ ≠ inPreFn u₂)
    (hinj_uSlot : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ S, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (12 * mConc c n_max * cubbySize n_max) H)
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    (dens ({t2 : Bot₂ | (slabScale n_max) ^ 10 <
      ∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
        let ms := #{u ∈ S.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
        if bktCapKick n_max < ms then ms else 0} : Finset Bot₂) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ mConc c n_max := by
  classical
  have : Nonempty (Fin (cubbySize n_max)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  let L := slabScale n_max
  let Cf := cubbiesPerFac n_max
  let K := cubbySize n_max
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  let uSlot (u : {v : Fin U // v ∈ S}) : ℕ := uSlotOf n_max u.val
  let inPre (u : {v : Fin U // v ∈ S}) : W₂ := ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩
  let Zcl (cl : Fin Cf) : Finset {v : Fin U // v ∈ S} :=
    S.attach.filter fun u => facFn u.val = f.val ∧ cLocalFn u.val = cl.val
  let Bcl (cl : Fin Cf) : Finset W₂ := (Zcl cl).image inPre
  have hZcl_card (cl : Fin Cf) : #(Zcl cl) ≤ 6 * K := by
    have h := hcub_le f cl
    rwa [← attach_map_val (s := S), filter_map, card_map] at h
  have hB_disj := cubby_image_pairwiseDisjoint S facFn cLocalFn inPreFn hdisj_cub W₂ hmem_W₂
    (fun _ : Fin Cf => f.val) (fun cl => cl.val) (fun _ _ _ hc => Fin.ext hc)
  let score (cl : Fin Cf) (ρ : Bcl cl → Fin K) : ℝ :=
    ((∑ s : Fin K, let ms := hashLoad uSlot (Zcl cl) inPre ρ s
      if bktCapKick n_max < ms then ms else 0 : ℕ) : ℝ) / (6 * (K : ℝ))
  have hscore_Icc : ∀ cl ∈ (Finset.univ : Finset (Fin Cf)), ∀ ρ,
      score cl ρ ∈ Set.Icc 0 1 := fun cl _ ρ => ⟨by positivity,
    (div_le_one (by positivity : (0 : ℝ) < 6 * (K : ℝ))).mpr <| by
      exact_mod_cast (Finset.sum_le_sum fun s _ => by
        dsimp only
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _).trans
        ((sum_hashLoad_eq uSlot (fun u => uSlotOf_lt n_max u.val) (Zcl cl) inPre ρ).le.trans
          (hZcl_card cl))⟩
  obtain ⟨hμ_pos, _, h6⟩ := facOvf_moment_budget hth
  have hconc := dens_sum_restrict_gt_le_two_pow (one_le_mConc c n_max) hh_ind
    (le_of_eq (by ring : 2 * mConc c n_max * (6 * K) = 12 * mConc c n_max * K))
    Finset.univ Bcl (fun cl _ => Finset.card_image_le.trans (hZcl_card cl))
    hB_disj score hscore_Icc
    (facBktOverflow_mean_le hth S facFn cLocalFn hcub_le inPreFn hinj_uSlot W₂ hmem_W₂ H hh_ind f)
    hμ_pos le_rfl h6
  refine (NNRat.cast_le.mpr (Finset.dens_le_dens fun t2 ht2 => ?_)).trans hconc
  rw [Finset.mem_filter] at ht2 ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  have hL6_ne : (L : ℝ) ^ 6 ≠ 0 := (pow_pos (Nat.cast_pos.mpr (slabScale_pos n_max)) 6).ne'
  have hK_eq : (K : ℝ) = (L : ℝ) ^ 6 := by exact_mod_cast cubbySize_eq_slabScale_pow n_max
  have hthresh : (L : ℝ) ^ 4 / 12 + (L : ℝ) ^ 4 / 12 = ((L ^ 10 : ℕ) : ℝ) / (6 * (K : ℝ)) := by
    rw [hK_eq]
    push_cast
    field_simp [hL6_ne]
    ring
  rw [hthresh]
  dsimp only [score]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  refine div_lt_div_of_pos_right (Nat.cast_lt.mpr ?_) (by positivity)
  exact ht2.2.trans_eq (Finset.sum_congr rfl fun cl _ => Finset.sum_congr rfl fun s _ => by
    rw [hashLoad_filter_and_eq])

private theorem facBktOverflow_bot_dens_le {Bot₂ : Type*} [Fintype Bot₂] {c U n_max w₂ : ℕ}
    (hth : kickThreshold c ≤ n_max) (S : Finset (Fin U))
    (facFn : Fin U → ℕ) (cLocalFn : Fin U → ℕ)
    (hcub_le : ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ S | facFn u = f.val ∧ cLocalFn u = cl.val} ≤ 6 * cubbySize n_max)
    (inPreFn : Fin U → Fin (2 ^ w₂))
    (hdisj_cub : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      (facFn u₁ ≠ facFn u₂ ∨ cLocalFn u₁ ≠ cLocalFn u₂) → inPreFn u₁ ≠ inPreFn u₂)
    (hinj_uSlot : ∀ u₁ ∈ S, ∀ u₂ ∈ S,
      inPreFn u₁ = inPreFn u₂ → uSlotOf n_max u₁ = uSlotOf n_max u₂ → u₁ = u₂)
    (W₂ : Finset (Fin (2 ^ w₂))) (hmem_W₂ : ∀ u ∈ S, inPreFn u ∈ W₂)
    (H : Bot₂ → W₂ → Fin (cubbySize n_max))
    (hh_ind : IsKWiseIndependentHash (12 * mConc c n_max * cubbySize n_max) H)
    [inst : DecidablePred (fun t2 : Bot₂ => ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      (∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
        let ms := #{u ∈ S.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
        if bktCapKick n_max < ms then ms else 0) ≤ (slabScale n_max) ^ 10)] :
    (dens ({t2 : Bot₂ | ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      (∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
        let ms := #{u ∈ S.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) = s.val}
        if bktCapKick n_max < ms then ms else 0) ≤ (slabScale n_max) ^ 10} : Finset Bot₂) : ℝ) ≤
      1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
  classical
  have hn_pos : 0 < n_max := (Nat.two_pow_pos _).trans_le hth
  have hF_le_n : SuccinctWhp.numBucketsWhp n_max ≤ n_max :=
    (Nat.le_mul_of_pos_right _ (pow_pos (slabScale_pos n_max) 12)).trans
      (numFac_mul_scale_pow12_le hth)
  refine ((NNRat.cast_le (K := ℝ)).mpr ((Finset.dens_le_dens (t :=
      (Finset.univ : Finset (Fin (SuccinctWhp.numBucketsWhp n_max))).biUnion (fun f =>
        {t2 : Bot₂ | (slabScale n_max) ^ 10 <
          ∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
            let ms := #{u ∈ S.attach | facFn u.val = f.val ∧ cLocalFn u.val = cl.val ∧
              (uSlotOf n_max u.val ^^^ (H t2 ⟨inPreFn u.val, hmem_W₂ u.val u.property⟩).val) =
                s.val}
            if bktCapKick n_max < ms then ms else 0})) fun t2 ht2 => by
      obtain ⟨f, hf⟩ := Classical.not_forall.mp (Finset.mem_filter.mp ht2).2
      exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hf⟩⟩).trans
      Finset.dens_biUnion_le)).trans ?_
  rw [NNRat.cast_sum]
  calc _ ≤ (SuccinctWhp.numBucketsWhp n_max : ℝ) * (2 * ((1 : ℝ) / 2) ^ mConc c n_max) :=
        (Finset.sum_le_sum fun f _ => facBktOverflow_per_fac_dens_le hth S facFn cLocalFn hcub_le
          inPreFn hdisj_cub hinj_uSlot W₂ hmem_W₂ H hh_ind f).trans_eq (by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    _ ≤ (n_max : ℝ) * (1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 5))) :=
        mul_le_mul (by exact_mod_cast hF_le_n) (two_mul_half_pow_mConc_le hth)
          (by positivity) (by positivity)
    _ = 1 / (256 * (n_max : ℝ) ^ (SuccinctWhp.cEff c + 4)) := by
        field_simp
        ring

/-! ## Section 7: Conditioned `Seed 2` pipeline and main concentration theorems -/

private theorem kIndep_mul_le {c n_max k : ℕ} (hth : kickThreshold c ≤ n_max) (hk : k ≤ 20) :
    k * mConc c n_max * cubbySize n_max ≤ kIndepKick n_max := by
  rw [cubbySize_eq_slabScale_pow]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)).trans (mConc_mul_le_kIndepKick hth)

private theorem sum_sPrefLoad {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U)) :
    ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
      ∑ r : Fin (cubbySize n_max), sPrefLoad c U n_max θ Z f cl r = #Z := by
  let keyFn (u : Fin U) :
      (Fin (SuccinctWhp.numBucketsWhp n_max) × Fin (cubbiesPerFac n_max)) ×
        Fin (cubbySize n_max) :=
    let hv := valid_encodeKey hth θ u
    ((⟨_, hv.1⟩, ⟨_, hv.2.1⟩), ⟨_, hv.2.2.2.1⟩)
  have heq : (∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
      ∑ r : Fin (cubbySize n_max), sPrefLoad c U n_max θ Z f cl r) =
      ∑ x ∈ Finset.univ, #{u ∈ Z | keyFn u = x} := by
    unfold sPrefLoad sPrefBucket
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun x _ => congrArg Finset.card ?_
    ext u
    simp only [keyFn, Finset.mem_filter, Prod.ext_iff, Fin.ext_iff, eq_comm, and_assoc]
  rw [heq]
  exact (Finset.card_eq_sum_card_fiberwise (f := keyFn) (s := Z) (t := Finset.univ)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm

private theorem bktCubeSum_le_of_lt_keyBits {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U)) :
    bktCubeSum c U n_max θ Z ≤ 256 * n_max := by
  have hZ_le_n : #Z ≤ n_max :=
    ((Finset.card_le_univ Z).trans_eq (Fintype.card_fin U)).trans
      ((Nat.le_pow_clog Nat.one_lt_two U).trans
        ((Nat.pow_le_pow_right two_pos (keyBits_lt_log_of_lt hth hkey).le).trans
          (Nat.pow_log_le_self 2 ((Nat.two_pow_pos _).trans_le hth).ne')))
  have hcell_le (m : ℕ) (hm : m ≤ 2) : (if 2 ≤ m then bktTableCells m else 0) ≤ 16 * m := by
    interval_cases m <;> decide
  calc bktCubeSum c U n_max θ Z
      ≤ 16 * ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
          ∑ r : Fin (cubbySize n_max), sPrefLoad c U n_max θ Z f cl r := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun cl _ =>
          Finset.sum_le_sum fun r _ =>
            hcell_le _ (sPrefLoad_le_two_of_lt_keyBits hth hkey θ Z f cl r)
    _ ≤ 256 * n_max := by
        rw [sum_sPrefLoad hth θ Z]
        omega

private theorem facBktOverflowCount_eq_zero_of_lt_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : keyBits U < SuccinctWhp.bWhp n_max + cubbyExp n_max + 2)
    (θ : KickSeedPrefix c U n_max 32) (S : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) :
    facBktOverflowCount c U n_max θ S f = 0 := by
  unfold facBktOverflowCount
  refine Finset.sum_eq_zero fun cl _ => Finset.sum_eq_zero fun r _ => ?_
  have hle := sPrefLoad_le_two_of_lt_keyBits hth hkey θ S f cl r
  have hcap : 4 ≤ bktCapKick n_max := by
    unfold bktCapKick
    omega
  split_ifs <;> omega

private theorem sum_sPrefLoad_intraNREquiv {c U n_max : ℕ} (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (θ : KickSeedPrefix c U n_max 32) (Z : Finset (Fin U))
    (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max))
    (g : ℕ → ℕ) :
    ∑ r : Fin (cubbySize n_max), g (sPrefLoad c U n_max θ Z f cl r) =
      ∑ s : Fin (cubbySize n_max), g #{u ∈ Z.attach |
        facOfSeed0 (bkt_hs5 hth) (θ 0) u.val = f.val ∧
        cLoc01Seed (bkt_hs5 hth) (θ 0) (θ 1) u.val = cl.val ∧
        (uSlotOf n_max u.val ^^^ (maskSaltedSeed2 (θ 2)
          ⟨inPre01Seed (bkt_hs5 hth) (θ 0) (θ 1) u.val,
            inPre01Seed_lt hth hkey (θ 0) (θ 1) u.val⟩).val) = s.val} := by
  rw [← Equiv.sum_comp
    (intraNREquiv c U n_max θ (f.val ||| (cl.val <<< SuccinctWhp.bWhp n_max)))]
  exact Finset.sum_congr rfl fun s _ =>
    congrArg g (sPrefLoad_intraNREquiv_eq hth hkey θ Z f cl s)

private theorem toOuterMeasure_bktCubeSum_gt_le_of_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (ZOf : SingleKickSeed c U n_max → SingleKickSeed c U n_max → Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ |
        let Z := ZOf (θ 0) (θ 1)
        (∀ f cl, cubbyLoad c U n_max θ Z f cl ≤ cubbySize n_max) ∧
          256 * n_max < bktCubeSum c U n_max θ Z} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hs5 := bkt_hs5 hth
  let P01 (s0 s1 : SingleKickSeed c U n_max) : Prop :=
    ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ ZOf s0 s1 | facOfSeed0 hs5 s0 u = f.val ∧ cLoc01Seed hs5 s0 s1 u = cl.val} ≤
        cubbySize n_max
  let Bad2 (s0 s1 : SingleKickSeed c U n_max)
      (h : {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ (ZOf s0 s1).image (fun u =>
        (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)) : Prop :=
    256 * n_max <
      ∑ f : Fin (SuccinctWhp.numBucketsWhp n_max), ∑ cl : Fin (cubbiesPerFac n_max),
        ∑ s : Fin (cubbySize n_max),
          let ms := #{u ∈ (ZOf s0 s1).attach | facOfSeed0 hs5 s0 u.val = f.val ∧
            cLoc01Seed hs5 s0 s1 u.val = cl.val ∧
            (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
              inPre01Seed_lt hth hkey s0 s1 u.val⟩,
              Finset.mem_image_of_mem _ u.property⟩).val) = s.val}
          if 2 ≤ ms then bktTableCells ms else 0
  have hset :
      ({θ : KickSeedPrefix c U n_max 32 | let Z := ZOf (θ 0) (θ 1)
        (∀ f cl, cubbyLoad c U n_max θ Z f cl ≤ cubbySize n_max) ∧
          256 * n_max < bktCubeSum c U n_max θ Z} : Set _) =
      {θ | P01 (θ 0) (θ 1) ∧ Bad2 (θ 0) (θ 1) (fun z => maskSaltedSeed2 (θ 2) z.val)} := by
    ext θ
    simp only [Set.mem_ofPred_eq, P01, Bad2, bktCubeSum,
      sum_sPrefLoad_intraNREquiv hth hkey θ (ZOf (θ 0) (θ 1)) _ _ (fun m =>
        if 2 ≤ m then bktTableCells m else 0),
      cubbyLoad_eq_fac0_cLoc01 hth θ (ZOf (θ 0) (θ 1))]
  rw [hset]
  refine toOuterMeasure_seed2_of_bot_dens_le hth hkey (kIndep_mul_le hth (by decide : 2 ≤ 20))
    ZOf P01 (fun s0 s1 hcub => (card_le_mul_nMax_of_cubbyLoad_le hth s0 s1 (ZOf s0 s1)
      fun f cl => (hcub f cl).trans_eq (one_mul _).symm).trans (by omega))
    Bad2 fun s0 s1 hcub _ _ H hh _ => ?_
  obtain ⟨hdisj, hinj⟩ := inPre01Seed_disj_and_inj hth hkey s0 s1
  exact bktCubeSum_bot_dens_le hth (ZOf s0 s1) (facOfSeed0 hs5 s0) (cLoc01Seed hs5 s0 s1) hcub
    (fun u => ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩)
    (fun u₁ _ u₂ _ hd => hdisj u₁ u₂ hd) (fun u₁ _ u₂ _ => hinj u₁ u₂) _
    (fun u hu => Finset.mem_image_of_mem _ hu) H hh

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
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · exact toOuterMeasure_bktCubeSum_gt_le_of_keyBits hth hkey ZOf
  · have hempty : {θ : KickSeedPrefix c U n_max 32 |
        let Z := ZOf (θ 0) (θ 1)
        (∀ f cl, cubbyLoad c U n_max θ Z f cl ≤ cubbySize n_max) ∧
          256 * n_max < bktCubeSum c U n_max θ Z} = ∅ :=
      Set.eq_empty_of_forall_notMem fun θ h =>
        not_lt_of_ge (bktCubeSum_le_of_lt_keyBits hth (not_le.mp hkey) θ _) h.2
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

private theorem toOuterMeasure_facBktOverflow_gt_le_of_keyBits {c U n_max : ℕ}
    (hth : kickThreshold c ≤ n_max)
    (hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U)
    (S : Finset (Fin U)) :
    (PMF.uniformOfFintype (KickSeedPrefix c U n_max 32)).toOuterMeasure
      {θ | (∀ f cl, cubbyLoad c U n_max θ S f cl ≤ 6 * cubbySize n_max) ∧
        ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
          facBktOverflowCount c U n_max θ S f ≤ (slabScale n_max) ^ 10} ≤
      1 / (64 * (n_max : ℝ≥0∞) ^ (SuccinctWhp.cEff c + 3)) := by
  classical
  have hs5 := bkt_hs5 hth
  let P01 (s0 s1 : SingleKickSeed c U n_max) : Prop :=
    ∀ (f : Fin (SuccinctWhp.numBucketsWhp n_max)) (cl : Fin (cubbiesPerFac n_max)),
      #{u ∈ S | facOfSeed0 hs5 s0 u = f.val ∧ cLoc01Seed hs5 s0 s1 u = cl.val} ≤ 6 * cubbySize n_max
  let Bad2 (s0 s1 : SingleKickSeed c U n_max)
      (h : {x : Fin (2 ^ SuccinctWhp.w0Whp U) // x ∈ S.image (fun u =>
        (⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩ :
          Fin (2 ^ SuccinctWhp.w0Whp U)))} → Fin (cubbySize n_max)) : Prop :=
    ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
      (∑ cl : Fin (cubbiesPerFac n_max), ∑ s : Fin (cubbySize n_max),
        let ms := #{u ∈ S.attach | facOfSeed0 hs5 s0 u.val = f.val ∧
          cLoc01Seed hs5 s0 s1 u.val = cl.val ∧
          (uSlotOf n_max u.val ^^^ (h ⟨⟨inPre01Seed hs5 s0 s1 u.val,
            inPre01Seed_lt hth hkey s0 s1 u.val⟩,
            Finset.mem_image_of_mem _ u.property⟩).val) = s.val}
        if bktCapKick n_max < ms then ms else 0) ≤ (slabScale n_max) ^ 10
  have hset :
      ({θ : KickSeedPrefix c U n_max 32 |
        (∀ f cl, cubbyLoad c U n_max θ S f cl ≤ 6 * cubbySize n_max) ∧
          ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
            facBktOverflowCount c U n_max θ S f ≤ (slabScale n_max) ^ 10} : Set _) =
      {θ | P01 (θ 0) (θ 1) ∧ Bad2 (θ 0) (θ 1) (fun z => maskSaltedSeed2 (θ 2) z.val)} := by
    ext θ
    simp only [Set.mem_ofPred_eq, P01, Bad2, facBktOverflowCount,
      sum_sPrefLoad_intraNREquiv hth hkey θ S _ _ (fun m =>
        if bktCapKick n_max < m then m else 0),
      cubbyLoad_eq_fac0_cLoc01 hth θ S]
  rw [hset]
  refine toOuterMeasure_seed2_of_bot_dens_le hth hkey (kIndep_mul_le hth (by decide : 12 ≤ 20))
    (fun _ _ => S) P01 (fun s0 s1 hcub =>
      (card_le_mul_nMax_of_cubbyLoad_le hth s0 s1 S hcub).trans (by omega))
    Bad2 fun s0 s1 hcub _ _ H hh _ => ?_
  obtain ⟨hdisj, hinj⟩ := inPre01Seed_disj_and_inj hth hkey s0 s1
  exact facBktOverflow_bot_dens_le hth S (facOfSeed0 hs5 s0) (cLoc01Seed hs5 s0 s1) hcub
    (fun u => ⟨inPre01Seed hs5 s0 s1 u, inPre01Seed_lt hth hkey s0 s1 u⟩)
    (fun u₁ _ u₂ _ hd => hdisj u₁ u₂ hd) (fun u₁ _ u₂ _ => hinj u₁ u₂) _
    (fun u hu => Finset.mem_image_of_mem _ hu) H hh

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
  by_cases hkey : SuccinctWhp.bWhp n_max + cubbyExp n_max + 2 ≤ keyBits U
  · exact toOuterMeasure_facBktOverflow_gt_le_of_keyBits hth hkey S
  · have hempty : {θ : KickSeedPrefix c U n_max 32 |
        (∀ f cl, cubbyLoad c U n_max θ S f cl ≤ 6 * cubbySize n_max) ∧
          ¬ ∀ f : Fin (SuccinctWhp.numBucketsWhp n_max),
            facBktOverflowCount c U n_max θ S f ≤ (slabScale n_max) ^ 10} = ∅ :=
      Set.eq_empty_of_forall_notMem fun θ h => h.2 fun f => by
        rw [facBktOverflowCount_eq_zero_of_lt_keyBits hth (not_le.mp hkey) θ S f]
        exact Nat.zero_le _
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
