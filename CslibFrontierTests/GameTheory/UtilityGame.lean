/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.UtilityGame.Basic
public import CslibFrontier.GameTheory.UtilityGame.CompetitiveFacilityLocation
public import CslibFrontier.GameTheory.UtilityGame.ElasticRouting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked instances and boundary witnesses for utility games and facility location

Module-isolated client tests exercising `CslibFrontier.GameTheory.UtilityGame.Basic`,
`CslibFrontier.GameTheory.UtilityGame.CompetitiveFacilityLocation`, and
`CslibFrontier.GameTheory.UtilityGame.ElasticRouting` without unfolding unexposed definitions:

1. **Bertrand competition / co-location boundary (`bertrandTieGame`):** two providers open at the
   same shared zero-cost location (`s = fun _ => ()`), driving `secondPrice` and both providers'
   profits to `0` while keeping social welfare at `10`, and confirming that `profileWithout` drops
   only one provider (`socialWelfare (profileWithout s 0) = 10`).
2. **Competitive facility location `PoA = 2` tightness (`twoClientFL`):** concrete 2-provider,
   2-client game checked via public API (`secondPrice_eq_inf'`, `socialWelfare_eq_sum_sub_inf'`,
   `isExactPotential`, `isBasic_toUtilityGame`, pure and mixed `PoA ≤ 2`, and random best-response
   `expectedWalkValue` at `t = 1`).
3. **Non-basic monotone valid utility game (`neighborhoodGame` on `⊤`):** 2 players co-located on
   `K_2` satisfy `IsValid` and `Monotone` while refuting `IsBasic` (`utility = 1 ≠ 0` marginal
   gain).
4. **Negative monotonicity witness (`nonMonotoneBase`):** competitive facility location with opening
   cost `f(0, false) = 9` on client value `10` satisfies `IsBasic` (and `IsValid`) while refuting
   `Monotone` and refuting `PoA ≤ 2` (`V_f(![false, false]) = 1` at a pure Nash equilibrium vs.
   `V_f(![true, true]) = 10 > 2 * 1`), while still satisfying Exercise 19.17(b)'s
   `V_f(o) ≤ 2 * V_f(s) + F` (`10 ≤ 2 * 1 + 9 = 11`).
5. **Elastic atomic selfish routing (`ElasticRoutingGame.nonMonotoneWitness`, `twoEdgeRouting`):**
   downstream `module` clients decide `usesEdge` via `instDecidableUsesEdge` and evaluate
   `setLoad`, `profileLoad`, `socialValue`, `utility`, `toUtilityGame`, `toCostGame`, and
   `potential` through the public API without `import all`.
-/

public section

namespace CslibFrontierTests.GameTheory.UtilityGame

open Cslib.GameTheory
open Cslib.GameTheory.UtilityGame

/-! ### 1. Co-location / Bertrand tie boundary -/

/-- Two providers sharing an identical zero-cost facility serving one client of value `10`. -/
def bertrandTieGame : CompetitiveFacilityLocation (Fin 2) (fun _ => Unit) Unit where
  value _ := 10
  serviceCost _ _ _ := 0

/-- At co-location, `secondPrice` equals `0` (not `value = 10`), so both providers earn `0` profit
while social welfare is `10`. -/
example :
    bertrandTieGame.secondPrice () (fun _ => ()) 0 = 0 ∧
    bertrandTieGame.profit 0 (fun _ => ()) = 0 ∧
    bertrandTieGame.socialWelfare (profileSet (fun _ : Fin 2 => ())) = 10 := by
  have hsec : bertrandTieGame.secondPrice () (fun _ => ()) 0 = 0 := by
    have hne : (Finset.univ.erase (0 : Fin 2)).Nonempty := ⟨1, by decide⟩
    rw [bertrandTieGame.secondPrice_eq_inf' () _ 0 hne (fun _ _ => by norm_num [bertrandTieGame])]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp only [herase, Finset.inf'_singleton, bertrandTieGame]
  refine ⟨hsec, ?_, ?_⟩
  · rw [bertrandTieGame.profit_def, Fintype.sum_unique, bertrandTieGame.clientProfit_def, hsec]
    norm_num [bertrandTieGame]
  · rw [bertrandTieGame.socialWelfare_eq_sum_sub_inf' _
      (fun _ _ _ => by norm_num [bertrandTieGame]), Fintype.sum_unique]
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 =>
        bertrandTieGame.serviceCost () i ()) = 0 := by
      simp only [bertrandTieGame, Finset.inf'_const]
    rw [hinf]
    norm_num [bertrandTieGame]

/-- Dropping provider `0` from the co-located profile leaves provider `1` active, keeping social
welfare at `10` (demonstrating why `profileWithout` operates on `Σ i, S i`). -/
example :
    bertrandTieGame.socialWelfare (profileWithout (fun _ : Fin 2 => ()) 0) = 10 := by
  have hp := bertrandTieGame.isBasic_toUtilityGame.utility_eq_marginal 0 (fun _ => ())
  simp only [CompetitiveFacilityLocation.toUtilityGame_utility,
    CompetitiveFacilityLocation.toUtilityGame_profileValue,
    CompetitiveFacilityLocation.toUtilityGame_socialValue] at hp
  have hprof : bertrandTieGame.profit 0 (fun _ => ()) = 0 := by
    rw [bertrandTieGame.profit_def, Fintype.sum_unique, bertrandTieGame.clientProfit_def]
    have hne : (Finset.univ.erase (0 : Fin 2)).Nonempty := ⟨1, by decide⟩
    rw [bertrandTieGame.secondPrice_eq_inf' () _ 0 hne (fun _ _ => by norm_num [bertrandTieGame])]
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    simp only [herase, Finset.inf'_singleton, bertrandTieGame, sub_self, max_self]
  have hsw : bertrandTieGame.socialWelfare (profileSet (fun _ : Fin 2 => ())) = 10 := by
    rw [bertrandTieGame.socialWelfare_eq_sum_sub_inf' _
      (fun _ _ _ => by norm_num [bertrandTieGame]), Fintype.sum_unique]
    simp only [bertrandTieGame, Finset.inf'_const, sub_zero]
  linarith

/-! ### 2. Concrete 2-provider, 2-client instance attaining `PoA = 2` -/

/-- Two-provider, two-client facility location game with pure Nash equilibrium `![false, false]`
(welfare `1`) and social optimum `![true, true]` (welfare `2`). -/
def twoClientFL : CompetitiveFacilityLocation (Fin 2) (fun _ => Bool) (Fin 2) where
  value _ := 1
  serviceCost j i b :=
    match j, i, b with
    | 0, 0, false => 0
    | 0, 1, true => 0
    | 1, 0, true => 0
    | _, _, _ => 1

private theorem twoClientFL_cost_le :
    ∀ j i b, twoClientFL.serviceCost j i b ≤ twoClientFL.value j := by
  intro j i b
  fin_cases j <;> fin_cases i <;> cases b <;> norm_num [twoClientFL]

private theorem inf'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ => ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem twoClientFL_welfare (b₀ b₁ : Bool) :
    twoClientFL.socialWelfare (profileSet ![b₀, b₁]) =
      (if !b₀ || b₁ then 1 else 0) + (if b₀ then 1 else 0) := by
  rw [twoClientFL.socialWelfare_eq_sum_sub_inf' _ twoClientFL_cost_le, Fin.sum_univ_two,
    inf'_fin_two, inf'_fin_two]
  cases b₀ <;> cases b₁ <;> norm_num [twoClientFL]

theorem twoClientFL_false_isPureNash : twoClientFL.toCostGame.IsPureNash ![false, false] := by
  intro i b
  have hpot := twoClientFL.isExactPotential ![false, false] i b
  have h0 : twoClientFL.socialWelfare (profileSet ![false, false]) = 1 := by
    rw [twoClientFL_welfare]; norm_num
  have hupd :
      twoClientFL.socialWelfare (profileSet (Function.update ![false, false] i b)) ≤ 1 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> cases b
    · have heq : Function.update ![false, false] 0 false = ![false, false] := by
        ext k; fin_cases k <;> rfl
      rw [heq, h0]
    · have heq : Function.update ![false, false] 0 true = ![true, false] := by
        ext k; fin_cases k <;> rfl
      rw [heq, twoClientFL_welfare]; norm_num
    · have heq : Function.update ![false, false] 1 false = ![false, false] := by
        ext k; fin_cases k <;> rfl
      rw [heq, h0]
    · have heq : Function.update ![false, false] 1 true = ![false, true] := by
        ext k; fin_cases k <;> rfl
      rw [heq, twoClientFL_welfare]; norm_num
  linarith

/-- Check exact `PoA = 2` (`V(o) = 2 * V(s)`), exact potential, and mixed Nash `PoA ≤ 2` via point
masses. -/
example :
    twoClientFL.toCostGame.IsExactPotential (fun s => -twoClientFL.socialWelfare (profileSet s)) ∧
    twoClientFL.socialWelfare (profileSet ![true, true]) =
      2 * twoClientFL.socialWelfare (profileSet ![false, false]) ∧
    twoClientFL.socialWelfare (profileSet ![true, true]) ≤
      2 * ∑ s, productWeight (fun i : Fin 2 => Pi.single (![false, false] i) (1 : ℝ)) s *
        twoClientFL.socialWelfare (profileSet s) := by
  refine ⟨twoClientFL.isExactPotential, ?_, ?_⟩
  · rw [twoClientFL_welfare, twoClientFL_welfare]; norm_num
  · exact twoClientFL.socialWelfare_le_two_mul_expected_of_isMixedNash
      twoClientFL_false_isPureNash.isMixedNash ![true, true]

/-- Check `exists_isBestResponse`, `expectedWalkValue`, and `profileValue_le_expected_step_gain`
through the module-isolated `toUtilityGame` interface. -/
example :
    ∃ br, twoClientFL.toUtilityGame.IsBestResponse br ∧
      (twoClientFL.toUtilityGame.profileValue ![true, true] -
        2 * twoClientFL.toUtilityGame.profileValue ![false, false]) / 2 ≤
        twoClientFL.toUtilityGame.expectedWalkValue br ![false, false] 1 -
          twoClientFL.toUtilityGame.profileValue ![false, false] := by
  obtain ⟨br, hbr⟩ := twoClientFL.toUtilityGame.exists_isBestResponse
  refine ⟨br, hbr, ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    twoClientFL.isBasic_toUtilityGame.profileValue_le_expected_step_gain
      twoClientFL.monotone_toUtilityGame_socialValue hbr ![false, false] ![true, true]

/-! ### 3. Non-basic monotone valid utility game (`neighborhoodGame` on `K_2`) -/

/-- On `K_2` (`⊤ : SimpleGraph (Fin 2)`), `neighborhoodGame` is `IsValid` and `Monotone`, but NOT
`IsBasic`: when both players locate at `0`, player `0` receives wealth `1/2 + 1/2 = 1`, whereas
dropping player `0` leaves both vertices covered by player `1` (`marginal = 2 - 2 = 0`). -/
example :
    (neighborhoodGame (Fin 2) (⊤ : SimpleGraph (Fin 2))).IsValid ∧
    Monotone (neighborhoodGame (Fin 2) (⊤ : SimpleGraph (Fin 2))).socialValue ∧
    ¬ (neighborhoodGame (Fin 2) (⊤ : SimpleGraph (Fin 2))).IsBasic := by
  refine ⟨isValid_neighborhoodGame (Fin 2) ⊤, monotone_neighborhoodGame_socialValue (Fin 2) ⊤, ?_⟩
  intro hbasic
  have hmarg := hbasic.utility_eq_marginal 0 (fun _ => 0)
  have hnhd : ∀ u : Fin 2, closedNeighborhood (⊤ : SimpleGraph (Fin 2)) u = Finset.univ := by
    intro u
    ext v
    simp only [mem_closedNeighborhood, SimpleGraph.top_adj, Finset.mem_univ, iff_true]
    by_cases h : v = u
    · exact Or.inl h
    · exact Or.inr (Ne.symm h)
  have hutil : (neighborhoodGame (Fin 2) (⊤ : SimpleGraph (Fin 2))).utility 0 (fun _ => 0) = 1 := by
    rw [neighborhoodGame_utility_apply, hnhd 0, Fin.sum_univ_two, hnhd 0, hnhd 1]
    norm_num
  have hfull : (neighborhoodGame (Fin 2) (⊤ : SimpleGraph (Fin 2))).profileValue (fun _ => 0) =
      2 := by
    rw [profileValue_def, neighborhoodGame_socialValue_apply]
    have hbi : (profileSet (S := fun _ : Fin 2 => Fin 2) (fun _ => 0)).biUnion
        (fun x => closedNeighborhood (⊤ : SimpleGraph (Fin 2)) x.2) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, mem_profileSet, Finset.mem_univ, iff_true]
      exact ⟨⟨0, 0⟩, rfl, by rw [hnhd 0]; exact Finset.mem_univ v⟩
    rw [hbi]
    norm_num
  have hwithout :
      (neighborhoodGame (Fin 2) (⊤ : SimpleGraph (Fin 2))).socialValue
        (profileWithout (S := fun _ : Fin 2 => Fin 2) (fun _ => 0) 0) = 2 := by
    rw [neighborhoodGame_socialValue_apply]
    have hbi : (profileWithout (S := fun _ : Fin 2 => Fin 2) (fun _ => 0) 0).biUnion
        (fun x => closedNeighborhood (⊤ : SimpleGraph (Fin 2)) x.2) = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, mem_profileWithout, Finset.mem_univ, iff_true]
      exact ⟨⟨1, 0⟩, ⟨by decide, rfl⟩, by rw [hnhd 0]; exact Finset.mem_univ v⟩
    rw [hbi]
    norm_num
  linarith

/-! ### 4. Negative witness: non-monotone basic utility game violating `PoA ≤ 2` -/

/-- Facility location instance with opening costs (`f(0, false) = 9`) that is `IsBasic` (hence
`IsValid`) but NOT `Monotone`, and whose pure Nash equilibrium `![false, false]` has net welfare `1`
against optimal net welfare `10 > 2 * 1`. -/
def nonMonotoneBase : CompetitiveFacilityLocation (Fin 2) (fun _ => Bool) Unit where
  value _ := 10
  serviceCost _ i b :=
    match i, b with
    | 0, false => 0
    | 1, true => 0
    | _, _ => 10

def nonMonotoneFee (i : Fin 2) (b : Bool) : ℝ :=
  match i, b with
  | 0, false => 9
  | _, _ => 0

example :
    (nonMonotoneBase.withOpeningCost nonMonotoneFee).IsBasic ∧
    ¬ Monotone (nonMonotoneBase.withOpeningCost nonMonotoneFee).socialValue ∧
    (∃ s o : Fin 2 → Bool,
      (nonMonotoneBase.withOpeningCost nonMonotoneFee).toCostGame.IsPureNash s ∧
      0 < (nonMonotoneBase.withOpeningCost nonMonotoneFee).profileValue s ∧
      2 * (nonMonotoneBase.withOpeningCost nonMonotoneFee).profileValue s <
        (nonMonotoneBase.withOpeningCost nonMonotoneFee).profileValue o ∧
      (nonMonotoneBase.withOpeningCost nonMonotoneFee).profileValue o ≤
        2 * (nonMonotoneBase.withOpeningCost nonMonotoneFee).profileValue s +
          ∑ i, nonMonotoneFee i (s i)) := by
  refine ⟨nonMonotoneBase.isBasic_withOpeningCost nonMonotoneFee, ?_, ?_⟩
  · intro hmono
    have hsub : ({⟨(1 : Fin 2), true⟩} : Finset (Σ _ : Fin 2, Bool)) ⊆
        profileSet ![false, true] := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [mem_profileSet]
      rfl
    have hle' := hmono hsub
    have h1 : (nonMonotoneBase.withOpeningCost nonMonotoneFee).socialValue
        {⟨(1 : Fin 2), true⟩} = 10 := by
      rw [CompetitiveFacilityLocation.withOpeningCost_socialValue,
        nonMonotoneBase.socialWelfare_def, Fintype.sum_unique,
        nonMonotoneBase.clientSurplus_singleton, Finset.sum_singleton]
      norm_num [nonMonotoneBase, nonMonotoneFee]
    have h2 : (nonMonotoneBase.withOpeningCost nonMonotoneFee).socialValue
        (profileSet ![false, true]) = 1 := by
      rw [← profileValue_def, CompetitiveFacilityLocation.withOpeningCost_profileValue,
        nonMonotoneBase.socialWelfare_eq_sum_sub_inf' _
          (fun _ i b => by fin_cases i <;> cases b <;> norm_num [nonMonotoneBase]),
        Fintype.sum_unique, Fin.sum_univ_two, inf'_fin_two]
      norm_num [nonMonotoneBase, nonMonotoneFee]
    linarith
  · have hval : ∀ b₀ b₁ : Bool,
        (nonMonotoneBase.withOpeningCost nonMonotoneFee).profileValue ![b₀, b₁] =
          (if !b₀ || b₁ then 10 else 0) - (if !b₀ then 9 else 0) := by
      intro b₀ b₁
      rw [CompetitiveFacilityLocation.withOpeningCost_profileValue,
        nonMonotoneBase.socialWelfare_eq_sum_sub_inf' _
          (fun _ i b => by fin_cases i <;> cases b <;> norm_num [nonMonotoneBase]),
        Fintype.sum_unique, Fin.sum_univ_two, inf'_fin_two]
      cases b₀ <;> cases b₁ <;> norm_num [nonMonotoneBase, nonMonotoneFee]
    have hs_ne : (nonMonotoneBase.withOpeningCost nonMonotoneFee).toCostGame.IsPureNash
        ![false, false] := by
      intro i b
      have hpot := (nonMonotoneBase.isBasic_withOpeningCost nonMonotoneFee).isExactPotential
        ![false, false] i b
      have h0 : (nonMonotoneBase.withOpeningCost nonMonotoneFee).profileValue ![false, false] =
          1 := by
        rw [hval]; norm_num
      have hupd : (nonMonotoneBase.withOpeningCost nonMonotoneFee).profileValue
          (Function.update ![false, false] i b) ≤ 1 := by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> cases b
        · have heq : Function.update ![false, false] 0 false = ![false, false] := by
            ext k; fin_cases k <;> rfl
          rw [heq, h0]
        · have heq : Function.update ![false, false] 0 true = ![true, false] := by
            ext k; fin_cases k <;> rfl
          rw [heq, hval]; norm_num
        · have heq : Function.update ![false, false] 1 false = ![false, false] := by
            ext k; fin_cases k <;> rfl
          rw [heq, h0]
        · have heq : Function.update ![false, false] 1 true = ![false, true] := by
            ext k; fin_cases k <;> rfl
          rw [heq, hval]; norm_num
      linarith
    refine ⟨![false, false], ![true, true], hs_ne, ?_, ?_,
      nonMonotoneBase.netWelfare_le_two_mul_add_openingCost_of_isPureNash nonMonotoneFee hs_ne
        ![true, true]⟩
    · rw [hval]; norm_num
    · rw [hval, hval]; norm_num

/-! ### 5. Elastic atomic selfish routing (`ElasticRoutingGame`) module-isolated API -/

/-- Two-player, two-edge elastic routing game where `true` routes on edge `0` and `false` routes on
edge `1`. -/
def twoEdgeRouting : ElasticRoutingGame (Fin 2) (fun _ => Bool) (Fin 2) where
  resources _ b := if b then {0} else {1}
  delay _ k := (k : ℝ)
  tolerance _ := 3

/-- Downstream `module` clients can decide `G.usesEdge e x` without `import all` for both
`ElasticRoutingGame.nonMonotoneWitness` and a multi-edge game. -/
example :
    ElasticRoutingGame.nonMonotoneWitness.usesEdge () ⟨0, some ()⟩ ∧
    ¬ ElasticRoutingGame.nonMonotoneWitness.usesEdge () ⟨0, none⟩ ∧
    twoEdgeRouting.usesEdge 0 ⟨0, some true⟩ ∧
    ¬ twoEdgeRouting.usesEdge 1 ⟨0, some true⟩ ∧
    ¬ twoEdgeRouting.usesEdge 0 ⟨1, none⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Module-isolated evaluation of `setLoad`, `profileLoad`, and `socialValue` on
`ElasticRoutingGame.nonMonotoneWitness`. -/
example :
    ElasticRoutingGame.nonMonotoneWitness.setLoad ∅ () = 0 ∧
    ElasticRoutingGame.nonMonotoneWitness.setLoad {⟨0, none⟩} () = 0 ∧
    ElasticRoutingGame.nonMonotoneWitness.setLoad {⟨0, some ()⟩, ⟨1, some ()⟩} () = 2 ∧
    ElasticRoutingGame.nonMonotoneWitness.profileLoad ![some (), none] () = 1 ∧
    ElasticRoutingGame.nonMonotoneWitness.profileLoad ![some (), some ()] () = 2 ∧
    ElasticRoutingGame.nonMonotoneWitness.socialValue ∅ = 0 ∧
    ElasticRoutingGame.nonMonotoneWitness.socialValue {⟨0, some ()⟩, ⟨1, some ()⟩} = 0 := by
  let s₁ : Fin 2 → Option Unit := ![some (), none]
  let s₂ : Fin 2 → Option Unit := ![some (), some ()]
  have hs1_0 : s₁ 0 = some () := rfl
  have hs1_1 : s₁ 1 = none := rfl
  have hs2_0 : s₂ 0 = some () := rfl
  have hs2_1 : s₂ 1 = some () := rfl
  have hnot : (⟨0, some ()⟩ : Σ _ : Fin 2, Option Unit) ∉ ({⟨1, some ()⟩} : Finset _) := by
    decide
  have hne : (⟨0, some ()⟩ : Σ _ : Fin 2, Option Unit) ≠ ⟨1, some ()⟩ := by decide
  have hset2 :
      ElasticRoutingGame.nonMonotoneWitness.setLoad {⟨0, some ()⟩, ⟨1, some ()⟩} () = 2 := by
    rw [ElasticRoutingGame.nonMonotoneWitness.setLoad_insert hnot,
      ElasticRoutingGame.setLoad_singleton]
    simp only [ElasticRoutingGame.usesEdge_some, ElasticRoutingGame.nonMonotoneWitness,
      Finset.mem_singleton, eq_self, ↓reduceIte]
  have hload1 : ElasticRoutingGame.nonMonotoneWitness.profileLoad s₁ () = 1 := by
    rw [ElasticRoutingGame.profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    simp only [hs1_0, hs1_1, ElasticRoutingGame.usesEdge_some, ElasticRoutingGame.usesEdge_none,
      ElasticRoutingGame.nonMonotoneWitness, Finset.mem_singleton, eq_self, ↓reduceIte, add_zero]
  have hload2 : ElasticRoutingGame.nonMonotoneWitness.profileLoad s₂ () = 2 := by
    rw [ElasticRoutingGame.profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    simp only [hs2_0, hs2_1, ElasticRoutingGame.usesEdge_some,
      ElasticRoutingGame.nonMonotoneWitness, Finset.mem_singleton, eq_self, ↓reduceIte]
  refine ⟨ElasticRoutingGame.nonMonotoneWitness.setLoad_empty (), ?_, hset2, hload1, hload2,
    ElasticRoutingGame.nonMonotoneWitness.socialValue_empty, ?_⟩
  · rw [ElasticRoutingGame.setLoad_singleton]
    simp only [ElasticRoutingGame.usesEdge_none, ↓reduceIte]
  · rw [ElasticRoutingGame.socialValue_def, Fintype.sum_unique,
      show (default : Unit) = () from rfl, hset2, Finset.sum_pair hne]
    simp only [Option.elim_some, ElasticRoutingGame.nonMonotoneWitness]
    norm_num

/-- Module-isolated evaluation of `utility`, `toUtilityGame`, and `toCostGame` on
`ElasticRoutingGame.nonMonotoneWitness`. -/
example :
    ElasticRoutingGame.nonMonotoneWitness.utility 0 ![some (), none] = 1 ∧
    ElasticRoutingGame.nonMonotoneWitness.utility 1 ![some (), none] = 0 ∧
    ElasticRoutingGame.nonMonotoneWitness.toUtilityGame.profileValue ![some (), none] = 1 ∧
    ElasticRoutingGame.nonMonotoneWitness.toCostGame.cost 0 ![some (), none] = -1 ∧
    ElasticRoutingGame.nonMonotoneWitness.toCostGame.socialCost ![some (), none] = -1 := by
  let s₁ : Fin 2 → Option Unit := ![some (), none]
  have hs1_0 : s₁ 0 = some () := rfl
  have hs1_1 : s₁ 1 = none := rfl
  have hload1 : ElasticRoutingGame.nonMonotoneWitness.profileLoad s₁ () = 1 := by
    rw [ElasticRoutingGame.profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    simp only [hs1_0, hs1_1, ElasticRoutingGame.usesEdge_some, ElasticRoutingGame.usesEdge_none,
      ElasticRoutingGame.nonMonotoneWitness, Finset.mem_singleton, eq_self, ↓reduceIte, add_zero]
  have hres0 : ElasticRoutingGame.nonMonotoneWitness.resources 0 () = {()} := rfl
  have hu1_0 : ElasticRoutingGame.nonMonotoneWitness.utility 0 s₁ = 1 := by
    rw [ElasticRoutingGame.nonMonotoneWitness.utility_of_eq_some hs1_0, hres0,
      Finset.sum_singleton, hload1]
    norm_num [ElasticRoutingGame.nonMonotoneWitness]
  have hu1_1 : ElasticRoutingGame.nonMonotoneWitness.utility 1 s₁ = 0 :=
    ElasticRoutingGame.nonMonotoneWitness.utility_of_eq_none hs1_1
  have hprof1 : ElasticRoutingGame.nonMonotoneWitness.toUtilityGame.profileValue s₁ = 1 := by
    rw [ElasticRoutingGame.toUtilityGame_profileValue, ElasticRoutingGame.socialValue_def,
      sum_profileSet, Fin.sum_univ_two, Fintype.sum_unique,
      show (default : Unit) = () from rfl, ElasticRoutingGame.setLoad_profileSet, hload1,
      hs1_0, hs1_1, Option.elim_some, Option.elim_none]
    norm_num [ElasticRoutingGame.nonMonotoneWitness]
  refine ⟨hu1_0, hu1_1, hprof1, ?_, ?_⟩
  · rw [ElasticRoutingGame.toCostGame_cost, hu1_0]
  · rw [CostGame.socialCost, Fin.sum_univ_two, ElasticRoutingGame.toCostGame_cost,
      ElasticRoutingGame.toCostGame_cost, hu1_0, hu1_1]
    norm_num

/-- Module-isolated evaluation of `potential` and `toCostGame.IsPureNash` on
`ElasticRoutingGame.nonMonotoneWitness`. -/
example :
    ElasticRoutingGame.nonMonotoneWitness.potential ![some (), none] = -1 ∧
    ElasticRoutingGame.nonMonotoneWitness.potential ![some (), some ()] = -1 ∧
    ElasticRoutingGame.nonMonotoneWitness.toCostGame.IsPureNash ![some (), some ()] := by
  let s₁ : Fin 2 → Option Unit := ![some (), none]
  let s₂ : Fin 2 → Option Unit := ![some (), some ()]
  have hs1_0 : s₁ 0 = some () := rfl
  have hs1_1 : s₁ 1 = none := rfl
  have hs2_0 : s₂ 0 = some () := rfl
  have hs2_1 : s₂ 1 = some () := rfl
  have hload1 : ElasticRoutingGame.nonMonotoneWitness.profileLoad s₁ () = 1 := by
    rw [ElasticRoutingGame.profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    simp only [hs1_0, hs1_1, ElasticRoutingGame.usesEdge_some, ElasticRoutingGame.usesEdge_none,
      ElasticRoutingGame.nonMonotoneWitness, Finset.mem_singleton, eq_self, ↓reduceIte, add_zero]
  have hload2 : ElasticRoutingGame.nonMonotoneWitness.profileLoad s₂ () = 2 := by
    rw [ElasticRoutingGame.profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    simp only [hs2_0, hs2_1, ElasticRoutingGame.usesEdge_some,
      ElasticRoutingGame.nonMonotoneWitness, Finset.mem_singleton, eq_self, ↓reduceIte]
  have hres : ∀ i : Fin 2, ElasticRoutingGame.nonMonotoneWitness.resources i () = {()} :=
    fun _ => rfl
  have hu2_0 : ElasticRoutingGame.nonMonotoneWitness.utility 0 s₂ = 0 := by
    rw [ElasticRoutingGame.nonMonotoneWitness.utility_of_eq_some hs2_0, hres 0,
      Finset.sum_singleton, hload2]
    norm_num [ElasticRoutingGame.nonMonotoneWitness]
  have hu2_1 : ElasticRoutingGame.nonMonotoneWitness.utility 1 s₂ = 0 := by
    rw [ElasticRoutingGame.nonMonotoneWitness.utility_of_eq_some hs2_1, hres 1,
      Finset.sum_singleton, hload2]
    norm_num [ElasticRoutingGame.nonMonotoneWitness]
  have hpot1 : ElasticRoutingGame.nonMonotoneWitness.potential s₁ = -1 := by
    rw [ElasticRoutingGame.potential_def, Fintype.sum_unique,
      show (default : Unit) = () from rfl, hload1, Finset.sum_range_one, Fin.sum_univ_two,
      hs1_0, hs1_1, Option.elim_some, Option.elim_none]
    norm_num [ElasticRoutingGame.nonMonotoneWitness]
  have hpot2 : ElasticRoutingGame.nonMonotoneWitness.potential s₂ = -1 := by
    rw [ElasticRoutingGame.potential_def, Fintype.sum_unique,
      show (default : Unit) = () from rfl, hload2, show Finset.range 2 = {0, 1} from rfl,
      Finset.sum_pair (by decide), Fin.sum_univ_two, hs2_0, hs2_1, Option.elim_some,
      Option.elim_some]
    norm_num [ElasticRoutingGame.nonMonotoneWitness]
  refine ⟨hpot1, hpot2, ?_⟩
  · rw [ElasticRoutingGame.nonMonotoneWitness.toCostGame_eq, isPureNash_toCostGame_iff]
    intro i a
    cases a with
    | none =>
      simp only [ElasticRoutingGame.toUtilityGame_utility, ElasticRoutingGame.utility_of_eq_none,
        Function.update_self]
      rcases eq_or_ne i 0 with rfl | hne
      · rw [hu2_0]
      · have hi1 : i = 1 := by omega
        subst hi1
        rw [hu2_1]
    | some u =>
      rcases u with ⟨⟩
      have heq : Function.update s₂ i (some ()) = s₂ := by
        funext k
        rcases eq_or_ne k i with rfl | hki
        · rw [Function.update_self]
          fin_cases k <;> rfl
        · rw [Function.update_of_ne hki]
      rw [heq]

/-- Module-isolated evaluation, `profileLoad_update`, `IsValid`, and `IsExactPotential` checks on
`twoEdgeRouting`. -/
example :
    twoEdgeRouting.toUtilityGame.IsValid ∧
    twoEdgeRouting.profileLoad ![some true, some false] 0 = 1 ∧
    twoEdgeRouting.profileLoad ![some false, some false] 0 = 0 ∧
    twoEdgeRouting.utility 0 ![some true, some false] = 2 ∧
    twoEdgeRouting.toUtilityGame.profileValue ![some true, some false] = 4 ∧
    twoEdgeRouting.toCostGame.cost 0 ![some true, some false] = -2 ∧
    twoEdgeRouting.potential ![some true, some false] = -4 ∧
    twoEdgeRouting.toCostGame.cost 0 ![some false, some false] -
      twoEdgeRouting.toCostGame.cost 0 ![some true, some false] =
      twoEdgeRouting.potential ![some false, some false] -
        twoEdgeRouting.potential ![some true, some false] := by
  let s : Fin 2 → Option Bool := ![some true, some false]
  have hs0 : s 0 = some true := rfl
  have hs1 : s 1 = some false := rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hvalid : twoEdgeRouting.toUtilityGame.IsValid :=
    twoEdgeRouting.isValid_toUtilityGame (fun _ a _ b _ hab => Nat.cast_le.mpr hab)
      (fun _ k _ => by
        simp only [twoEdgeRouting, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        linarith)
  have hload0 : twoEdgeRouting.profileLoad s 0 = 1 := by
    rw [ElasticRoutingGame.profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    simp only [hs0, hs1, ElasticRoutingGame.usesEdge_some, twoEdgeRouting, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_singleton, eq_self, h01, add_zero]
  have hload1 : twoEdgeRouting.profileLoad s 1 = 1 := by
    rw [ElasticRoutingGame.profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
    simp only [hs0, hs1, ElasticRoutingGame.usesEdge_some, twoEdgeRouting, Bool.false_eq_true,
      ↓reduceIte, Finset.mem_singleton, eq_self, h10, zero_add]
  have hupd : Function.update s 0 (some false) = ![some false, some false] := by
    funext k
    rcases eq_or_ne k 0 with rfl | hne
    · rw [Function.update_self]; rfl
    · rw [Function.update_of_ne hne]
      have hk1 : k = 1 := by omega
      subst hk1
      rfl
  have hres0 : twoEdgeRouting.resources 0 true = {0} := rfl
  have hres0' : twoEdgeRouting.resources 0 false = {1} := rfl
  have hload0' : twoEdgeRouting.profileLoad ![some false, some false] 0 = 0 := by
    have h := twoEdgeRouting.profileLoad_update s 0 (some false) 0
    rw [hupd, hload0] at h
    simp only [hs0, ElasticRoutingGame.usesEdge_some, hres0, hres0', Finset.mem_singleton,
      eq_self, h01, ↓reduceIte] at h
    omega
  have hu0 : twoEdgeRouting.utility 0 s = 2 := by
    rw [twoEdgeRouting.utility_of_eq_some hs0, hres0, Finset.sum_singleton, hload0]
    norm_num [twoEdgeRouting]
  have hprof : twoEdgeRouting.toUtilityGame.profileValue s = 4 := by
    rw [twoEdgeRouting.toUtilityGame_profileValue, twoEdgeRouting.socialValue_def,
      sum_profileSet, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ElasticRoutingGame.setLoad_profileSet]
    rw [hload0, hload1, hs0, hs1, Option.elim_some, Option.elim_some]
    norm_num [twoEdgeRouting]
  have hcost0 : twoEdgeRouting.toCostGame.cost 0 s = -2 := by
    rw [twoEdgeRouting.toCostGame_cost, hu0]
  have hpot : twoEdgeRouting.potential s = -4 := by
    rw [twoEdgeRouting.potential_def, Fin.sum_univ_two, hload0, hload1]
    simp only [Finset.sum_range_one, Fin.sum_univ_two]
    rw [hs0, hs1, Option.elim_some, Option.elim_some]
    norm_num [twoEdgeRouting]
  have hexact := twoEdgeRouting.isExactPotential_potential s 0 (some false)
  rw [hupd] at hexact
  exact ⟨hvalid, hload0, hload0', hu0, hprof, hcost0, hpot, hexact⟩

/-- Negative check showing that a constant-delay, zero-congestion game (`delay = 2`,
`tolerance = 1`) is valid and non-monotone (via a single negative-utility trip), yet fails the
nonnegative-utility welfare-drop and nonnegative-social-welfare conditions of
`ElasticRoutingGame.exists_isValid_not_monotone`. -/
example :
    let G : ElasticRoutingGame (Fin 2) (fun _ => Unit) Unit :=
      ⟨fun _ _ => {()}, fun _ _ => 2, fun _ => 1⟩
    (∀ e k, 0 ≤ G.delay e k) ∧
    (∀ i, 0 < G.tolerance i) ∧
    G.toUtilityGame.IsValid ∧
    ¬ Monotone G.toUtilityGame.socialValue ∧
    ¬ (∀ T, 0 ≤ G.socialValue T) ∧
    ¬ (∃ s i, (∀ j, 0 ≤ G.utility j s) ∧
      G.toUtilityGame.profileValue s < G.socialValue (profileWithout s i)) := by
  let G : ElasticRoutingGame (Fin 2) (fun _ => Unit) Unit :=
    ⟨fun _ _ => {()}, fun _ _ => 2, fun _ => 1⟩
  have hvalid : G.toUtilityGame.IsValid :=
    G.isValid_toUtilityGame (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ => by norm_num [G])
  have hneg : G.socialValue {⟨0, some ()⟩} = -1 := by
    rw [G.socialValue_def, Finset.sum_singleton, Fintype.sum_unique, G.setLoad_singleton]
    simp only [Option.elim_some, ElasticRoutingGame.usesEdge_some, G, Finset.mem_singleton,
      ↓reduceIte, Nat.cast_one]
    norm_num
  have hnotmono : ¬ Monotone G.toUtilityGame.socialValue := by
    intro hmono
    have hle := hmono (Finset.empty_subset {⟨0, some ()⟩})
    rw [G.toUtilityGame_socialValue, G.toUtilityGame_socialValue, G.socialValue_empty, hneg] at hle
    linarith
  have hnotnonneg : ¬ (∀ T, 0 ≤ G.socialValue T) := by
    intro h
    have h0 := h {⟨0, some ()⟩}
    linarith
  have hnotdrop : ¬ (∃ s i, (∀ j, 0 ≤ G.utility j s) ∧
      G.toUtilityGame.profileValue s < G.socialValue (profileWithout s i)) := by
    rintro ⟨s, i, hu, hlt⟩
    have hnone : ∀ j, s j = none := by
      intro j
      cases hj : s j with
      | none => rfl
      | some u =>
        have hval := hu j
        rw [G.utility_of_eq_some hj] at hval
        simp only [G, Finset.sum_singleton] at hval
        linarith
    have hload0 : G.profileLoad s () = 0 := by
      rw [G.profileLoad_def, Finset.card_filter, Fin.sum_univ_two]
      simp only [hnone, ElasticRoutingGame.usesEdge_none, ↓reduceIte, add_zero]
    have hprof : G.toUtilityGame.profileValue s = 0 := by
      rw [G.toUtilityGame_profileValue, G.socialValue_def, sum_profileSet, Fin.sum_univ_two,
        Fintype.sum_unique, G.setLoad_profileSet, show (default : Unit) = () from rfl, hload0]
      simp only [hnone, Option.elim_none, Nat.cast_zero, zero_mul, add_zero, sub_self]
    have hwoLoad : G.setLoad (profileWithout s i) () = 0 := by
      rw [G.setLoad_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨j, a⟩ hx
      have ha : s j = a := (mem_profileWithout.mp hx).2
      rw [← ha, hnone j]
      exact id
    have hwoVal : G.socialValue (profileWithout s i) = 0 := by
      rw [G.socialValue_def, Fintype.sum_unique, show (default : Unit) = () from rfl, hwoLoad,
        sum_profileWithout]
      simp only [hnone, Option.elim_none, Finset.sum_const_zero, Nat.cast_zero, zero_mul, sub_self]
    linarith
  exact ⟨fun _ _ => by norm_num [G], fun _ => by norm_num [G], hvalid, hnotmono, hnotnonneg,
    hnotdrop⟩

end CslibFrontierTests.GameTheory.UtilityGame
