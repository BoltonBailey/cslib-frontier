/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.CombinatorialAuction.DynamicProgramming
import CslibFrontier.Algorithms.Lean.CombinatorialAuction.SingleMindedProcurement
import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.ItemPriceImpossibility

/-!
# Checked tests for combinatorial auction DP, greedy procurement, and item-price impossibility

Non-vacuous client examples and boundary witnesses for:

* `CslibFrontier.Algorithms.Lean.CombinatorialAuction.DynamicProgramming`
  ([BlumrosenNisan2007], Exercises 11.1–11.2, p. 298, optimality steps):
  - interval-bidder DP picking `{0, 2}` (welfare `7`) over overlapping bidder `1` (welfare `6`),
    plus a negative-value bid that the DP skips;
  - subset DP on 2 bidders and 2 items with complementary valuations.
* `CslibFrontier.Algorithms.Lean.CombinatorialAuction.SingleMindedProcurement`
  ([BlumrosenNisan2007], Exercise 11.9(b), p. 299, mechanism-design and approximation step):
  - a monopoly-free 3-supplier, 2-item procurement instance verifying `IsMonopolyFree`,
    `greedyCriticalValue`, exact critical payment vs. `sSup` of winning bids, DSIC/IR,
    bundle-and-cost monotonicity, and `(1 + log 2)` approximation;
  - a monopoly boundary witness where removing `IsMonopolyFree` leaves a supplier winning for
    every nonnegative bid `z ≥ 0` (so no finite critical threshold exists).
* `CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.ItemPriceImpossibility`
  ([BlumrosenNisan2007], Exercise 11.8, p. 299):
  - optimal allocation switching between `allocAliceA` and `allocAliceB` across `α > β` vs. `α < β`;
  - concrete ascending demand-query witness checking `IsAscendingDemandProg` nonvacuity, alongside
    a 2-query non-ascending probe `nonAscendingProbe` on 3 points, a 4-query non-ascending `FreeM`
    solver `nonAscendingGridSolver` that solves `aliceImpossVal` optimally on all 9 pairs of the
    3-point finite grid `{1 / 4, 1 / 2, 3 / 4}²` (and fails `IsAscendingDemandProg`), and a
    2-query ascending `FreeM` solver `ascendingAddGridSolver` that solves the additive
    (gross-substitutes) valuation analogue on all 9 pairs of `{1 / 4, 1 / 2, 3 / 4}²`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.CombinatorialAuctionExercises

open Cslib
open Cslib.Algorithms.Lean.CombinatorialAuction
open Cslib.Algorithms.Lean.SetCover
open Cslib.GameTheory.CombinatorialAuction
open Cslib.GameTheory.CombinatorialAuction.SingleMinded
open Cslib.GameTheory.Mechanism.Frugality
open Cslib.Query

/-! ### Exercise 11.1: Single-minded interval bidders DP -/

private def sampleIntervals : Fin 4 → IntervalBid 4
  | 0 => ⟨0, 1, by decide, 4⟩
  | 1 => ⟨1, 2, by decide, 6⟩
  | 2 => ⟨2, 3, by decide, 3⟩
  | 3 => ⟨0, 3, by decide, -2⟩

private theorem sampleIntervals_comp02 :
    IsCompatible (fun i => (sampleIntervals i).toSingleMindedBid) ({0, 2} : Finset (Fin 4)) := by
  intro i hi j hj hij
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (hij rfl).elim
  · exact (IntervalBid.disjoint_bundle_iff _ _).2 (Or.inl (by decide))
  · exact (IntervalBid.disjoint_bundle_iff _ _).2 (Or.inr (by decide))
  · exact (hij rfl).elim

example : 7 ≤ ∑ i ∈ intervalDP sampleIntervals, (sampleIntervals i).value := by
  have hle := sum_le_intervalDP sampleIntervals sampleIntervals_comp02
  have hsum : ∑ i ∈ ({0, 2} : Finset (Fin 4)), (sampleIntervals i).value = 7 := by
    rw [Finset.sum_pair (by decide)]
    norm_num [sampleIntervals]
  linarith

example :
    IsCompatible (fun i => (sampleIntervals i).toSingleMindedBid) (intervalDP sampleIntervals) :=
  intervalDP_isCompatible sampleIntervals

/-! ### Exercise 11.2: Subset DP optimality -/

example : 2 + (3 / 4 : ℝ) ≤
    welfare (itemPriceImpossProfile (3 / 4) (1 / 4))
      (subsetDPAllocation (itemPriceImpossProfile (3 / 4) (1 / 4))) := by
  have h := welfare_le_subsetDP (itemPriceImpossProfile (3 / 4) (1 / 4)) allocAliceA
  rw [welfare_allocAliceA] at h
  linarith

/-! ### Exercise 11.9(b): Greedy set-cover procurement mechanism -/

/-- Monopoly-free 3-supplier, 2-item procurement instance:
supplier `0` offers `{0, 1}`, supplier `1` offers `{0}`, supplier `2` offers `{1}`. -/
private def procSets : Fin 3 → Finset (Fin 2)
  | 0 => {0, 1}
  | 1 => {0}
  | 2 => {1}

private def procUniverse : Finset (Fin 2) := Finset.univ

private theorem procSets_covers : ∀ a ∈ procUniverse, ∃ i : Fin 3, a ∈ procSets i := by
  intro a _
  exact ⟨0, by fin_cases a <;> simp [procSets]⟩

private theorem procSets_monopolyFree : IsMonopolyFree (setCoverFamily procSets procUniverse) := by
  rw [isMonopolyFree_setCoverFamily_iff]
  intro i a _
  fin_cases i <;> fin_cases a
  · exact ⟨1, by decide, by simp [procSets]⟩
  · exact ⟨2, by decide, by simp [procSets]⟩
  · exact ⟨0, by decide, by simp [procSets]⟩
  · exact ⟨0, by decide, by simp [procSets]⟩
  · exact ⟨0, by decide, by simp [procSets]⟩
  · exact ⟨0, by decide, by simp [procSets]⟩

private noncomputable def sampleProcMech :
    ProcurementMechanism (Fin 3) (setCoverFamily procSets procUniverse) :=
  greedyProcurementMechanism procSets procUniverse procSets_covers

example : sampleProcMech.IsDSIC :=
  greedyProcurementMechanism_isDSIC procSets procUniverse procSets_covers procSets_monopolyFree

example : sampleProcMech.IsIR :=
  greedyProcurementMechanism_isIR procSets procUniverse procSets_covers procSets_monopolyFree

example : sampleProcMech.LosersPaidZero :=
  greedyProcurementMechanism_losersPaidZero procSets procUniverse procSets_covers

/-- Under bid profile `(3, 2, 3)`, supplier `0` has ratio `3/2`, supplier `1` has ratio `2`, and
supplier `2` has ratio `3`; without supplier `0`, greedy picks `1` (threshold `4`) then `2`
(threshold `3`), so supplier `0`'s critical value is `max 4 3 = 4`. -/
private def sampleProcBids : Fin 3 → ℝ := ![3, 2, 3]

private theorem supplierList_fin3 : supplierList (Fin 3) = [0, 1, 2] := by
  unfold supplierList
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·))
    (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (Finset.pairwise_sort _ _) (by decide) ?_
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)).2 fun x => ?_
  fin_cases x <;> simp

example :
    greedyCriticalValue procSets sampleProcBids (supplierList (Fin 3)) procUniverse 0 = 4 := by
  rw [greedyCriticalValue, supplierList_fin3]
  have hfilt : ([0, 1, 2] : List (Fin 3)).filter (· ≠ 0) = [1, 2] := by decide
  have hcard : procUniverse.card = 2 := by decide
  rw [hcard]
  unfold greedyCriticalValueLoop
  rw [hfilt]
  have hbest1 : bestSet procSets sampleProcBids [1, 2] procUniverse = some 1 := by
    unfold bestSet
    have hf : ([1, 2] : List (Fin 3)).filter
        (fun j => decide (procSets j ∩ procUniverse).Nonempty) = [1, 2] := by decide
    rw [hf, List.argmin_cons, List.argmin_singleton]
    have hlt : ¬ costPerUncovered procSets sampleProcBids procUniverse 2 <
        costPerUncovered procSets sampleProcBids procUniverse 1 := by
      have hc1 : (procSets 1 ∩ procUniverse).card = 1 := by decide
      have hc2 : (procSets 2 ∩ procUniverse).card = 1 := by decide
      simp only [costPerUncovered, hc1, hc2, sampleProcBids]
      norm_num
    simp [hlt]
  rw [hbest1]
  dsimp only
  have hrem : procUniverse \ procSets 1 = ({1} : Finset (Fin 2)) := by decide
  rw [hrem]
  unfold greedyCriticalValueLoop
  rw [hfilt]
  have hbest2 : bestSet procSets sampleProcBids [1, 2] ({1} : Finset (Fin 2)) = some 2 := by
    unfold bestSet
    have hf : ([1, 2] : List (Fin 3)).filter
        (fun j => decide (procSets j ∩ ({1} : Finset (Fin 2))).Nonempty) = [2] := by decide
    rw [hf, List.argmin_singleton]
  rw [hbest2]
  dsimp only
  have hrem2 : ({1} : Finset (Fin 2)) \ procSets 2 = ∅ := by decide
  rw [hrem2]
  unfold greedyCriticalValueLoop
  have hc0u : (procSets 0 ∩ procUniverse).card = 2 := by decide
  have hc1u : (procSets 1 ∩ procUniverse).card = 1 := by decide
  have hc01 : (procSets 0 ∩ ({1} : Finset (Fin 2))).card = 1 := by decide
  have hc21 : (procSets 2 ∩ ({1} : Finset (Fin 2))).card = 1 := by decide
  simp only [costPerUncovered, hc0u, hc1u, hc01, hc21, sampleProcBids]
  norm_num

/-- Boundary witness: without `IsMonopolyFree`, a monopoly supplier `0` (sole coverer of item `0`)
is selected by `SetCover.greedy` for every nonnegative bid `z ≥ 0`. -/
private def monopolySets : Fin 2 → Finset (Fin 2)
  | 0 => {0, 1}
  | 1 => {1}

example : ¬ IsMonopolyFree (setCoverFamily monopolySets procUniverse) := by
  rw [isMonopolyFree_setCoverFamily_iff]
  push Not
  refine ⟨0, 0, Finset.mem_univ 0, fun j hne => ?_⟩
  fin_cases j
  · exact (hne rfl).elim
  · decide

example (z : ℝ) :
    (0 : Fin 2) ∈ greedy monopolySets (Function.update ![0, 1] 0 z) (supplierList (Fin 2))
      procUniverse := by
  have hcov := greedy_covers (S := monopolySets) (w := Function.update (![0, 1] : Fin 2 → ℝ) 0 z)
    (J := supplierList (Fin 2)) (U := procUniverse)
    (fun a _ => ⟨0, by simp [supplierList], by fin_cases a <;> simp [monopolySets]⟩)
    0 (Finset.mem_univ 0)
  obtain ⟨i, hi, h0i⟩ := hcov
  fin_cases i
  · exact hi
  · exfalso; exact (by decide : (0 : Fin 2) ∉ monopolySets 1) h0i

/-! ### Exercise 11.8: Ascending item-price impossibility & non-ascending contrast -/

example : aliceImpossVal (1 / 4) (3 / 4) {0} = 1 / 4 := aliceImpossVal_zero _ _

/-- Non-vacuity of `IsAscendingDemandProg`: a 2-round ascending demand program querying `(0, 0)`
then `(1 / 2, 3 / 2)` is ascending. -/
private noncomputable def sampleAscendingProg : FreeM (DemandQuery (Fin 2)) (Finset (Fin 2)) :=
  FreeM.liftBind (.demand ![0, 0]) fun _ =>
    FreeM.liftBind (.demand ![1 / 2, 3 / 2]) fun S => .pure S

example : IsAscendingDemandProg sampleAscendingProg := by
  refine ⟨fun _ h => (by cases h), fun _ => ⟨?_, fun _ => trivial⟩⟩
  intro q hq j
  injection hq with hq
  rw [← hq]
  fin_cases j <;> norm_num

/-- Contrast witness: dropping the ascending requirement allows a genuine 2-query non-monotone
program querying `(3 / 8, 15 / 8)` (Region A) and then `(15 / 8, 3 / 8)` (Region B). -/
private noncomputable def nonAscendingProbe :
    FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2)) :=
  FreeM.liftBind (.demand ![3 / 8, 15 / 8]) fun S₁ =>
    FreeM.liftBind (.demand ![15 / 8, 3 / 8]) fun S₂ =>
      if S₁ = {0} ∧ S₂ = ∅ then .pure allocAliceA else .pure allocAliceB

/-- `nonAscendingProbe` itself violates `IsAscendingDemandProg` because item `1`'s price drops
from `15 / 8` to `3 / 8`. -/
example : ¬ IsAscendingDemandProg nonAscendingProbe := by
  rintro ⟨_, hnext⟩
  have hle := (hnext ∅).1 _ rfl 1
  norm_num at hle

private theorem finset_fin2_dichotomy (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases ha : (0 : Fin 2) ∈ S <;> by_cases hb : (1 : Fin 2) ∈ S
  · right; right; right; ext x; fin_cases x <;> simp [ha, hb]
  · right; left; ext x; fin_cases x <;> simp [ha, hb]
  · right; right; left; ext x; fin_cases x <;> simp [ha, hb]
  · left; ext x; fin_cases x <;> simp [ha, hb]

private theorem demand_probeA_of_gt {α β : ℝ} (hα : 3 / 8 < α) (hβ : β < 1)
    {S : Finset (Fin 2)} (hdem : IsDemand (aliceImpossVal α β) ![3 / 8, 15 / 8] S) :
    S = {0} := by
  have h0 := hdem {0}
  rcases finset_fin2_dichotomy S with rfl | rfl | rfl | rfl
  · simp at h0; linarith
  · rfl
  · simp at h0; linarith
  · simp [Fin.sum_univ_two] at h0; linarith

private theorem demand_probeA_of_lt {α β : ℝ} (hα : α < 3 / 8) (hβ : β < 1)
    {S : Finset (Fin 2)} (hdem : IsDemand (aliceImpossVal α β) ![3 / 8, 15 / 8] S) :
    S = ∅ := by
  have h0 := hdem ∅
  rcases finset_fin2_dichotomy S with rfl | rfl | rfl | rfl
  · rfl
  · simp at h0; linarith
  · simp at h0; linarith
  · simp [Fin.sum_univ_two] at h0; linarith

private theorem demand_probeB_of_gt {α β : ℝ} (hα : α < 1) (hβ : 3 / 8 < β)
    {S : Finset (Fin 2)} (hdem : IsDemand (aliceImpossVal α β) ![15 / 8, 3 / 8] S) :
    S = {1} := by
  have h0 := hdem {1}
  rcases finset_fin2_dichotomy S with rfl | rfl | rfl | rfl
  · simp at h0; linarith
  · simp at h0; linarith
  · rfl
  · simp [Fin.sum_univ_two] at h0; linarith

private theorem demand_probeB_of_lt {α β : ℝ} (hα : α < 1) (hβ : β < 3 / 8)
    {S : Finset (Fin 2)} (hdem : IsDemand (aliceImpossVal α β) ![15 / 8, 3 / 8] S) :
    S = ∅ := by
  have h0 := hdem ∅
  rcases finset_fin2_dichotomy S with rfl | rfl | rfl | rfl
  · rfl
  · simp at h0; linarith
  · simp at h0; linarith
  · simp [Fin.sum_univ_two] at h0; linarith

/-- On `(1 / 2, 1 / 4)`, `nonAscendingProbe` receives `S₁ = {0}` and `S₂ = ∅`, outputting the
optimal allocation `allocAliceA`. -/
example (o : {ι : Type} → DemandQuery (Fin 2) ι → ι)
    (ho : DemandQuery.IsValidOracle (aliceImpossVal (1 / 2) (1 / 4)) o) :
    nonAscendingProbe.eval o = allocAliceA := by
  have h1 : o (.demand ![3 / 8, 15 / 8]) = {0} :=
    demand_probeA_of_gt (by norm_num) (by norm_num) (ho _)
  have h2 : o (.demand ![15 / 8, 3 / 8]) = ∅ :=
    demand_probeB_of_lt (by norm_num) (by norm_num) (ho _)
  change (if o (.demand ![3 / 8, 15 / 8]) = {0} ∧ o (.demand ![15 / 8, 3 / 8]) = ∅ then
    FreeM.pure allocAliceA else FreeM.pure allocAliceB).eval o = allocAliceA
  simp [h1, h2]

/-- Varying only `β` to `(1 / 2, 3 / 4)`, `nonAscendingProbe` receives `S₁ = {0}` and `S₂ = {1}`,
outputting the optimal allocation `allocAliceB`. -/
example (o : {ι : Type} → DemandQuery (Fin 2) ι → ι)
    (ho : DemandQuery.IsValidOracle (aliceImpossVal (1 / 2) (3 / 4)) o) :
    nonAscendingProbe.eval o = allocAliceB := by
  have h1 : o (.demand ![3 / 8, 15 / 8]) = {0} :=
    demand_probeA_of_gt (by norm_num) (by norm_num) (ho _)
  have h2 : o (.demand ![15 / 8, 3 / 8]) = {1} :=
    demand_probeB_of_gt (by norm_num) (by norm_num) (ho _)
  change (if o (.demand ![3 / 8, 15 / 8]) = {0} ∧ o (.demand ![15 / 8, 3 / 8]) = ∅ then
    FreeM.pure allocAliceA else FreeM.pure allocAliceB).eval o = allocAliceB
  simp [h1, h2]

/-- On `(1 / 4, 1 / 2)`, `nonAscendingProbe` receives `S₁ = ∅` and `S₂ = {1}`, outputting the
optimal allocation `allocAliceB`. -/
example (o : {ι : Type} → DemandQuery (Fin 2) ι → ι)
    (ho : DemandQuery.IsValidOracle (aliceImpossVal (1 / 4) (1 / 2)) o) :
    nonAscendingProbe.eval o = allocAliceB := by
  have h1 : o (.demand ![3 / 8, 15 / 8]) = ∅ :=
    demand_probeA_of_lt (by norm_num) (by norm_num) (ho _)
  have h2 : o (.demand ![15 / 8, 3 / 8]) = {1} :=
    demand_probeB_of_gt (by norm_num) (by norm_num) (ho _)
  change (if o (.demand ![3 / 8, 15 / 8]) = {0} ∧ o (.demand ![15 / 8, 3 / 8]) = ∅ then
    FreeM.pure allocAliceA else FreeM.pure allocAliceB).eval o = allocAliceB
  simp [h1, h2]

/-- A 4-query non-ascending `FreeM` program solving `aliceImpossVal` across all 9 pairs of
`{1 / 4, 1 / 2, 3 / 4}²` by probing `(3/8, 2)`, `(5/8, 2)` (determining `α`), then
`(2, 3/8)`, `(2, 5/8)` (determining `β`). -/
private noncomputable def nonAscendingGridSolver :
    FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2)) :=
  FreeM.liftBind (.demand ![3 / 8, 2]) fun S₁ =>
    FreeM.liftBind (.demand ![5 / 8, 2]) fun S₂ =>
      FreeM.liftBind (.demand ![2, 3 / 8]) fun S₃ =>
        FreeM.liftBind (.demand ![2, 5 / 8]) fun S₄ =>
          let rA : ℕ := (if S₁ = {0} then 1 else 0) + (if S₂ = {0} then 1 else 0)
          let rB : ℕ := (if S₃ = {1} then 1 else 0) + (if S₄ = {1} then 1 else 0)
          if rB ≤ rA then .pure allocAliceA else .pure allocAliceB

/-- Negative witness: `nonAscendingGridSolver` fails `IsAscendingDemandProg` because item `1`'s
price drops from `2` at query 2 to `3 / 8` at query 3. -/
example : ¬ IsAscendingDemandProg nonAscendingGridSolver := by
  rintro ⟨_, h1⟩
  have h3 := ((h1 ∅).2 ∅).1 _ rfl 1
  norm_num at h3

private theorem demand_regionA_iff {α β t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hβ1 : β < 1)
    {S : Finset (Fin 2)} (hdem : IsDemand (aliceImpossVal α β) ![t, 2] S) :
    (t < α → S = {0}) ∧ (α < t → S = ∅) := by
  constructor
  · intro hlt
    have h0 := hdem {0}
    rcases finset_fin2_dichotomy S with rfl | rfl | rfl | rfl
    · simp at h0; linarith
    · rfl
    · simp at h0; linarith
    · simp [Fin.sum_univ_two] at h0; linarith
  · intro hgt
    have h0 := hdem ∅
    rcases finset_fin2_dichotomy S with rfl | rfl | rfl | rfl
    · rfl
    · simp at h0; linarith
    · simp at h0; linarith
    · simp [Fin.sum_univ_two] at h0; linarith

private theorem demand_regionB_iff {α β t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hα1 : α < 1)
    {S : Finset (Fin 2)} (hdem : IsDemand (aliceImpossVal α β) ![2, t] S) :
    (t < β → S = {1}) ∧ (β < t → S = ∅) := by
  constructor
  · intro hlt
    have h0 := hdem {1}
    rcases finset_fin2_dichotomy S with rfl | rfl | rfl | rfl
    · simp at h0; linarith
    · simp at h0; linarith
    · rfl
    · simp [Fin.sum_univ_two] at h0; linarith
  · intro hgt
    have h0 := hdem ∅
    rcases finset_fin2_dichotomy S with rfl | rfl | rfl | rfl
    · rfl
    · simp at h0; linarith
    · simp at h0; linarith
    · simp [Fin.sum_univ_two] at h0; linarith

private theorem welfare_itemPriceImposs_le_max {α β : ℝ} (hα0 : 0 ≤ α)
    (b : Allocation (Fin 2) (Fin 2)) :
    welfare (itemPriceImpossProfile α β) b ≤ max α β + 2 := by
  simp only [welfare, Fin.sum_univ_two, itemPriceImpossProfile]
  have hdisj : Disjoint (b.bundle 0) (b.bundle 1) := b.disjoint (by decide : (0 : Fin 2) ≠ 1)
  by_cases h1 : (b.bundle 1).Nonempty
  · simp only [bobImpossVal, h1, ↓reduceIte]
    rcases finset_fin2_dichotomy (b.bundle 0) with h0 | h0 | h0 | h0
    · simp only [h0, aliceImpossVal_empty]; linarith [le_max_left α β]
    · simp only [h0, aliceImpossVal_zero]; linarith [le_max_left α β]
    · simp only [h0, aliceImpossVal_one]; linarith [le_max_right α β]
    · obtain ⟨x, hx⟩ := h1
      exact (Finset.disjoint_left.1 hdisj (h0 ▸ Finset.mem_univ x) hx).elim
  · simp only [bobImpossVal, h1, ↓reduceIte, add_zero]
    rcases finset_fin2_dichotomy (b.bundle 0) with h0 | h0 | h0 | h0
    · simp only [h0, aliceImpossVal_empty]; linarith [le_max_left α β]
    · simp only [h0, aliceImpossVal_zero]; linarith [le_max_left α β]
    · simp only [h0, aliceImpossVal_one]; linarith [le_max_right α β]
    · simp only [h0, aliceImpossVal_univ]; linarith [le_max_left α β]

/-- Positive contrast witness: without monotonicity, the 4-query non-ascending program
`nonAscendingGridSolver` finds a welfare-maximizing allocation for `aliceImpossVal` on all 9 pairs
of `{1 / 4, 1 / 2, 3 / 4}²` and every valid demand oracle. -/
example (α β : ℝ) (hα : α ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ))
    (hβ : β ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ))
    (o : {ι : Type} → DemandQuery (Fin 2) ι → ι)
    (ho : DemandQuery.IsValidOracle (aliceImpossVal α β) o)
    (b : Allocation (Fin 2) (Fin 2)) :
    welfare (itemPriceImpossProfile α β) b ≤
      welfare (itemPriceImpossProfile α β) (nonAscendingGridSolver.eval o) := by
  have h1 := demand_regionA_iff (by norm_num) (by norm_num)
    (by rcases hβ with rfl | rfl | rfl <;> norm_num) (ho ![3 / 8, 2])
  have h2 := demand_regionA_iff (by norm_num) (by norm_num)
    (by rcases hβ with rfl | rfl | rfl <;> norm_num) (ho ![5 / 8, 2])
  have h3 := demand_regionB_iff (by norm_num) (by norm_num)
    (by rcases hα with rfl | rfl | rfl <;> norm_num) (ho ![2, 3 / 8])
  have h4 := demand_regionB_iff (by norm_num) (by norm_num)
    (by rcases hα with rfl | rfl | rfl <;> norm_num) (ho ![2, 5 / 8])
  have hmax : welfare (itemPriceImpossProfile α β) b ≤ max α β + 2 :=
    welfare_itemPriceImposs_le_max
      (by rcases hα with rfl | rfl | rfl <;> norm_num) b
  change welfare (itemPriceImpossProfile α β) b ≤
    welfare (itemPriceImpossProfile α β)
      ((if (if o (.demand ![2, 3 / 8]) = {1} then 1 else 0) +
              (if o (.demand ![2, 5 / 8]) = {1} then 1 else 0) ≤
            (if o (.demand ![3 / 8, 2]) = {0} then 1 else 0) +
              (if o (.demand ![5 / 8, 2]) = {0} then 1 else 0)
        then FreeM.pure allocAliceA else FreeM.pure allocAliceB).eval o)
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;>
    simp only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2,
      show (3 / 8 : ℝ) < 1 / 2 by norm_num, show (3 / 8 : ℝ) < 3 / 4 by norm_num,
      show (1 / 4 : ℝ) < 3 / 8 by norm_num, show (5 / 8 : ℝ) < 3 / 4 by norm_num,
      show (1 / 4 : ℝ) < 5 / 8 by norm_num, show (1 / 2 : ℝ) < 5 / 8 by norm_num,
      show (∅ : Finset (Fin 2)) ≠ {0} by decide, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
      ↓reduceIte] <;>
    · norm_num [welfare_allocAliceA, welfare_allocAliceB] at hmax ⊢
      linarith

/-- Additive (gross-substitutes) valuation analogue of `aliceImpossVal`:
`v(S) = (if 0 ∈ S then α else 0) + (if 1 ∈ S then β else 0)`. -/
private def aliceAddVal (α β : ℝ) (S : Finset (Fin 2)) : ℝ :=
  (if (0 : Fin 2) ∈ S then α else 0) + (if (1 : Fin 2) ∈ S then β else 0)

private def addImpossProfile (α β : ℝ) : Fin 2 → Finset (Fin 2) → ℝ
  | 0 => aliceAddVal α β
  | 1 => bobImpossVal

/-- A 2-query ascending `FreeM` program solving `addImpossProfile` on all 9 pairs of
`{1 / 4, 1 / 2, 3 / 4}²` by querying `(3 / 8, 3 / 8)` then `(5 / 8, 5 / 8)`. -/
private noncomputable def ascendingAddGridSolver :
    FreeM (DemandQuery (Fin 2)) (Allocation (Fin 2) (Fin 2)) :=
  FreeM.liftBind (.demand ![3 / 8, 3 / 8]) fun S₁ =>
    FreeM.liftBind (.demand ![5 / 8, 5 / 8]) fun S₂ =>
      let rA : ℕ := (if (0 : Fin 2) ∈ S₁ then 1 else 0) + (if (0 : Fin 2) ∈ S₂ then 1 else 0)
      let rB : ℕ := (if (1 : Fin 2) ∈ S₁ then 1 else 0) + (if (1 : Fin 2) ∈ S₂ then 1 else 0)
      if rB ≤ rA then .pure allocAliceA else .pure allocAliceB

/-- `ascendingAddGridSolver` is genuinely ascending (`3 / 8 ≤ 5 / 8` coordinatewise). -/
example : IsAscendingDemandProg ascendingAddGridSolver := by
  refine ⟨fun _ h => (by cases h), fun _ => ⟨?_, fun _ => by dsimp only; split_ifs <;> trivial⟩⟩
  intro q hq j
  injection hq with hq
  rw [← hq]
  fin_cases j <;> norm_num

private theorem addDemand_mem_iff {α β t : ℝ} {S : Finset (Fin 2)}
    (hdem : IsDemand (aliceAddVal α β) ![t, t] S) :
    (t < α → (0 : Fin 2) ∈ S) ∧ (α < t → (0 : Fin 2) ∉ S) ∧
    (t < β → (1 : Fin 2) ∈ S) ∧ (β < t → (1 : Fin 2) ∉ S) := by
  refine ⟨fun hlt => ?_, fun hgt => ?_, fun hlt => ?_, fun hgt => ?_⟩
  · by_contra h0
    have h := hdem (insert 0 S)
    have hsum : ∑ j ∈ insert (0 : Fin 2) S, (![t, t] : Fin 2 → ℝ) j =
        t + ∑ j ∈ S, (![t, t] : Fin 2 → ℝ) j := by
      rw [Finset.sum_insert h0]; rfl
    simp only [aliceAddVal, Finset.mem_insert, true_or, ↓reduceIte, h0,
      show (1 : Fin 2) ≠ 0 by decide, false_or, hsum] at h
    linarith
  · intro h0
    have h := hdem (S.erase 0)
    have hsum : ∑ j ∈ S, (![t, t] : Fin 2 → ℝ) j =
        t + ∑ j ∈ S.erase 0, (![t, t] : Fin 2 → ℝ) j := by
      rw [← Finset.add_sum_erase S _ h0]; rfl
    have h10 : ((1 : Fin 2) ≠ 0) ↔ True := by decide
    simp only [aliceAddVal, Finset.mem_erase, show (0 : Fin 2) ≠ 0 ↔ False by decide, false_and,
      h10, true_and, ↓reduceIte, h0, hsum] at h
    linarith
  · by_contra h1
    have h := hdem (insert 1 S)
    have hsum : ∑ j ∈ insert (1 : Fin 2) S, (![t, t] : Fin 2 → ℝ) j =
        t + ∑ j ∈ S, (![t, t] : Fin 2 → ℝ) j := by
      rw [Finset.sum_insert h1]; rfl
    simp only [aliceAddVal, Finset.mem_insert, true_or, ↓reduceIte, h1,
      show (0 : Fin 2) ≠ 1 by decide, false_or, hsum] at h
    linarith
  · intro h1
    have h := hdem (S.erase 1)
    have hsum : ∑ j ∈ S, (![t, t] : Fin 2 → ℝ) j =
        t + ∑ j ∈ S.erase 1, (![t, t] : Fin 2 → ℝ) j := by
      rw [← Finset.add_sum_erase S _ h1]; rfl
    have h01 : ((0 : Fin 2) ≠ 1) ↔ True := by decide
    simp only [aliceAddVal, Finset.mem_erase, show (1 : Fin 2) ≠ 1 ↔ False by decide, false_and,
      h01, true_and, ↓reduceIte, h1, hsum] at h
    linarith

/-- Positive contrast witness: without complementarity, the 2-query ascending program
`ascendingAddGridSolver` solves the additive (gross-substitutes) analogue `addImpossProfile`
optimally on all 9 pairs of `{1 / 4, 1 / 2, 3 / 4}²` and every valid demand oracle. -/
example (α β : ℝ) (hα : α ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ))
    (hβ : β ∈ ({1 / 4, 1 / 2, 3 / 4} : Set ℝ))
    (o : {ι : Type} → DemandQuery (Fin 2) ι → ι)
    (ho : DemandQuery.IsValidOracle (aliceAddVal α β) o)
    (b : Allocation (Fin 2) (Fin 2)) :
    welfare (addImpossProfile α β) b ≤
      welfare (addImpossProfile α β) (ascendingAddGridSolver.eval o) := by
  have h1 := addDemand_mem_iff (ho ![3 / 8, 3 / 8])
  have h2 := addDemand_mem_iff (ho ![5 / 8, 5 / 8])
  have hα0 : 0 ≤ α := by rcases hα with rfl | rfl | rfl <;> norm_num
  have hmax : welfare (addImpossProfile α β) b ≤ max α β + 2 := by
    simp only [welfare, Fin.sum_univ_two, addImpossProfile, aliceAddVal]
    have hdisj : Disjoint (b.bundle 0) (b.bundle 1) := b.disjoint (by decide : (0 : Fin 2) ≠ 1)
    by_cases hb1 : (b.bundle 1).Nonempty
    · simp only [bobImpossVal, hb1, ↓reduceIte]
      rcases finset_fin2_dichotomy (b.bundle 0) with h0 | h0 | h0 | h0
      · simp only [h0, Finset.notMem_empty, ↓reduceIte, add_zero]
        linarith [le_max_left α β]
      · simp only [h0, Finset.mem_singleton, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, add_zero]
        linarith [le_max_left α β]
      · simp only [h0, Finset.mem_singleton, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_add]
        linarith [le_max_right α β]
      · obtain ⟨x, hx⟩ := hb1
        exact (Finset.disjoint_left.1 hdisj (h0 ▸ Finset.mem_univ x) hx).elim
    · simp only [bobImpossVal, hb1, ↓reduceIte, add_zero]
      rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;>
        rcases finset_fin2_dichotomy (b.bundle 0) with h0 | h0 | h0 | h0 <;>
        simp [h0] <;> norm_num
  have hA : welfare (addImpossProfile α β) allocAliceA = α + 2 := by
    simp [welfare, Fin.sum_univ_two, addImpossProfile, aliceAddVal, allocAliceA, bobImpossVal]
  have hB : welfare (addImpossProfile α β) allocAliceB = β + 2 := by
    simp [welfare, Fin.sum_univ_two, addImpossProfile, aliceAddVal, allocAliceB, bobImpossVal]
  change welfare (addImpossProfile α β) b ≤
    welfare (addImpossProfile α β)
      ((if (if (1 : Fin 2) ∈ o (.demand ![3 / 8, 3 / 8]) then 1 else 0) +
              (if (1 : Fin 2) ∈ o (.demand ![5 / 8, 5 / 8]) then 1 else 0) ≤
            (if (0 : Fin 2) ∈ o (.demand ![3 / 8, 3 / 8]) then 1 else 0) +
              (if (0 : Fin 2) ∈ o (.demand ![5 / 8, 5 / 8]) then 1 else 0)
        then FreeM.pure allocAliceA else FreeM.pure allocAliceB).eval o)
  rcases hα with rfl | rfl | rfl <;> rcases hβ with rfl | rfl | rfl <;>
    simp only [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2,
      show (3 / 8 : ℝ) < 1 / 2 by norm_num, show (3 / 8 : ℝ) < 3 / 4 by norm_num,
      show (1 / 4 : ℝ) < 3 / 8 by norm_num, show (5 / 8 : ℝ) < 3 / 4 by norm_num,
      show (1 / 4 : ℝ) < 5 / 8 by norm_num, show (1 / 2 : ℝ) < 5 / 8 by norm_num,
      ↓reduceIte] <;>
    · norm_num [hA, hB] at hmax ⊢
      linarith

end CslibFrontierTests.GameTheory.CombinatorialAuctionExercises
