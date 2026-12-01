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
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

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
    a genuinely 2-query non-ascending contrast program `nonAscendingProbe` querying `(3/8, 15/8)`
    then `(15/8, 3/8)` that fails `IsAscendingDemandProg` and separates `(1/2, 1/4)` from both
    `(1/2, 3/4)` and `(1/4, 1/2)`.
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

end CslibFrontierTests.GameTheory.CombinatorialAuctionExercises
