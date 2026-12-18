/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Network.InfluenceMaximization
import CslibFrontier.Algorithms.WordRAM.IMM
import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.FixedSample
import CslibFrontier.GameTheory.Network.TriggeringModel.Cascade
import CslibFrontier.GameTheory.Network.TriggeringModel.Instances
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Network Influence Models and Influence Submodularity

The first five groups exercise `CslibFrontier.GameTheory.Network.InfluenceModels`
and `CslibFrontier.GameTheory.Network.InfluenceMaximization` ([Kleinberg2007], Sections 24.3–24.4,
pp. 618–627). The sixth group covers `CslibFrontier.GameTheory.Network.ReverseReachability`
and `CslibFrontier.GameTheory.Network.ReverseInfluenceSampling`.

1. **Strict Separation of Theorem 24.6 over Theorem 24.4** ([Kleinberg2007], Section 24.4, p. 626):
   on the 3-vertex V-digraph `0 → 2 ← 1` (`veeDigraph`), the equal-weight `LinearThresholdModel`
   (`weight 0 2 = weight 1 2 = 1 / 2`) has submodular local thresholds and submodular global
   influence (`veeLinear_submodular_and_not_diminishingReturns`), yet its equivalent cascade model
   `veeLinear.toGeneralThresholdModel.toCascadeModel` strictly violates `HasDiminishingReturns`
   (`p_2(1, ∅) = 1 / 2 < 1 = p_2(1, {0})`).
2. **Critical-Mass Counterexample to Submodularity** ([Kleinberg2007], Section 24.3 case (i),
   p. 621, and Section 24.4, p. 624): when vertex `2` requires *both* neighbors `0` and `1`
   (`criticalMassTwo`), neither `criticalMassTwo.thresholdFn 2` nor `criticalMassTwo.influence`
   is submodular (`not_isSubmodular_criticalMassTwo_influence`, witnessing
   `f({0, 1}) + f(∅) = 3 > 2 = f({0}) + f({1})`).
3. **Kempe–Kleinberg–Tardos Equivalence & Schedule Invariance**: explicit verification of round-trip
   model translation and agreement across distinct valid edge-attempt schedules.
4. **Independent Cascade Live-Edge Formula & `(1 - 1/e)` Greedy Guarantee** (Theorems 24.3–24.5):
   concrete `veeIC` instance checking `influence_eq_sum_liveGraphWeight`, `isSubmodular_influence`,
   diminishing-returns submodularity, and `one_sub_exp_neg_one_mul_le_greedy_influence`.
5. **Nonprogressive Oscillation vs Time-Layered DAG (`swapDigraph`)**: 2-cycle `0 ↔ 1` where seed
   `{0}` oscillates `{0} ↦ {1} ↦ {0}` across steps `0, 1, 2`, matching progressive activation on
   `timeLayeredDigraph swapDigraph 2` slice by slice with submodular `nonprogStepInfluence`.
6. **Reverse reachability and coverage** ([BorgsBrautbarChayesLucier2016], §3, p. 6) checks
   singleton hit probabilities, repeated samples and a final zero-gain choice at `k = n`.
   The fixed-sample tests cover selection bias, a seed that fails the approximation bound
   and the success probability. Budget tests check conditional hit probabilities,
   extra slots, exhausted candidate lists and the effect of repeated samples.
7. **Triggering sets** checks dependent incoming edges and the role of self-loops.
8. **Clocked RIS** checks the decoded output law and a nontrivial approximation on two vertices.
9. **IMM** checks the stopping rule, prefix reuse, charges and the approximation guarantee
   on the word RAM with dependent incoming edges.
-/

public section

namespace CslibFrontierTests.GameTheory.NetworkInfluence

open Cslib.Algorithms.Lean.Submodular
open Cslib.GameTheory.Network

/-! ## 1. 3-vertex V-digraph `0 → 2 ← 1` and Linear Threshold separation -/

/-- Three-vertex directed graph with incoming edges `(0, 2)` and `(1, 2)` into sink `2`. -/
abbrev veeDigraph : Digraph (Fin 3) :=
  Digraph.mk' fun u v => decide ((u = 0 ∨ u = 1) ∧ v = 2)

private theorem inNeighbors_veeDigraph_zero : veeDigraph.inNeighbors 0 = ∅ := by
  ext u
  simp [veeDigraph]

private theorem inNeighbors_veeDigraph_one : veeDigraph.inNeighbors 1 = ∅ := by
  ext u
  simp [veeDigraph]

private theorem inNeighbors_veeDigraph_two : veeDigraph.inNeighbors 2 = {0, 1} := by
  ext u
  fin_cases u <;> simp [veeDigraph]

/-- Equal-weight Linear Threshold Model on `veeDigraph` with `b_{2,0} = b_{2,1} = 1 / 2`. -/
noncomputable def veeLinear : LinearThresholdModel veeDigraph where
  weight u v := if (u = 0 ∨ u = 1) ∧ v = 2 then (1 / 2 : ℝ) else 0
  weight_nonneg u v := by
    split_ifs <;> norm_num
  weight_eq_zero_of_not_adj u v hnot := by
    have h : ¬ ((u = 0 ∨ u = 1) ∧ v = 2) := by
      simpa [veeDigraph] using hnot
    simp [h]
  sum_inNeighbors_le_one v := by
    fin_cases v
    · simp [inNeighbors_veeDigraph_zero]
    · simp [inNeighbors_veeDigraph_one]
    · change (∑ u ∈ veeDigraph.inNeighbors 2,
        if (u = 0 ∨ u = 1) ∧ (2 : Fin 3) = 2 then (1 / 2 : ℝ) else 0) ≤ 1
      rw [inNeighbors_veeDigraph_two, Finset.sum_pair (by decide)]
      norm_num

/-- **Separation witness ([Kleinberg2007], Section 24.4, p. 626):** `veeLinear` has submodular
expected influence by Theorem 24.6, even though its KKT-equivalent `CascadeModel` violates
`HasDiminishingReturns` (`p_2(1, ∅) = 1 / 2 < 1 = p_2(1, {0})`). -/
theorem veeLinear_submodular_and_not_diminishingReturns :
    IsSubmodular veeLinear.toGeneralThresholdModel.influence ∧
      ¬ veeLinear.toGeneralThresholdModel.toCascadeModel.HasDiminishingReturns := by
  refine ⟨veeLinear.isSubmodular_influence, fun hdim => ?_⟩
  have hle := hdim 2 1 (Finset.empty_subset ({0} : Finset (Fin 3))) (by decide)
  have hg_empty : veeLinear.toGeneralThresholdModel.thresholdFn 2 ∅ = 0 :=
    veeLinear.toGeneralThresholdModel.thresholdFn_empty 2
  have hg_zero : veeLinear.toGeneralThresholdModel.thresholdFn 2 {0} = 1 / 2 := by
    simp [veeLinear]
  have hg_one : veeLinear.toGeneralThresholdModel.thresholdFn 2 (insert 1 ∅) = 1 / 2 := by
    simp [veeLinear]
  have hg_pair : veeLinear.toGeneralThresholdModel.thresholdFn 2 {1, 0} = 1 := by
    rw [veeLinear.toGeneralThresholdModel_thresholdFn, Finset.sum_pair (by decide)]
    norm_num [veeLinear]
  simp only [GeneralThresholdModel.toCascadeModel_prob] at hle
  rw [hg_empty, hg_zero, hg_one, hg_pair] at hle
  norm_num at hle

/-! ## 2. Critical-mass (`k = 2`) counterexample to local and global submodularity -/

/-- Critical-mass threshold model on `veeDigraph` ([Kleinberg2007], p. 621 case (i) and p. 624):
vertex `2` activates iff *both* incoming neighbors `0` and `1` are active. -/
def criticalMassTwo : GeneralThresholdModel veeDigraph where
  thresholdFn v X := if v = 2 ∧ (0 : Fin 3) ∈ X ∧ (1 : Fin 3) ∈ X then 1 else 0
  thresholdFn_empty v := by simp
  thresholdFn_le_one v X := by
    split_ifs <;> norm_num
  monotone v A B hAB := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, hAB h1.2.1, hAB h1.2.2⟩ h2
    · norm_num
    · exact le_rfl
  inNeighbors_congr v X := by
    have h0 : (0 : Fin 3) ∈ veeDigraph.inNeighbors 2 := by simp [veeDigraph]
    have h1 : (1 : Fin 3) ∈ veeDigraph.inNeighbors 2 := by simp [veeDigraph]
    by_cases hv : v = 2
    · subst hv
      simp [h0, h1]
    · simp [hv]

theorem not_isSubmodular_criticalMassTwo_local :
    ¬ IsSubmodular (criticalMassTwo.thresholdFn 2) := by
  intro hsub
  have h := hsub ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3))
  have hinter : ({0} : Finset (Fin 3)) ∩ {1} = ∅ := by decide
  have hunion : ({0} : Finset (Fin 3)) ∪ {1} = {0, 1} := by decide
  rw [hinter, hunion] at h
  norm_num [criticalMassTwo] at h

/-- **Global non-submodularity witness ([Kleinberg2007], Section 24.4, p. 624):** without local
submodularity, `criticalMassTwo.influence` satisfies
`f({0, 1}) + f(∅) = 3 > 1 + 1 = f({0}) + f({1})`. -/
theorem not_isSubmodular_criticalMassTwo_influence :
    ¬ IsSubmodular criticalMassTwo.influence := by
  have hf0 : criticalMassTwo.influence ({0} : Finset (Fin 3)) = 1 := by
    simpa using criticalMassTwo.influence_eq_card_of_forall_eq_zero (S := {0}) fun v hv => by
      fin_cases v <;> simp_all [criticalMassTwo]
  have hf1 : criticalMassTwo.influence ({1} : Finset (Fin 3)) = 1 := by
    simpa using criticalMassTwo.influence_eq_card_of_forall_eq_zero (S := {1}) fun v hv => by
      fin_cases v <;> simp_all [criticalMassTwo]
  have hf01 : criticalMassTwo.influence ({0, 1} : Finset (Fin 3)) = 3 := by
    simpa using criticalMassTwo.influence_eq_card_univ_of_forall_eq_one (S := {0, 1}) fun v hv => by
      fin_cases v <;> simp_all [criticalMassTwo]
  intro hsub
  have h := hsub ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3))
  have hinter : ({0} : Finset (Fin 3)) ∩ {1} = ∅ := by decide
  have hunion : ({0} : Finset (Fin 3)) ∪ {1} = {0, 1} := by decide
  rw [hinter, hunion, criticalMassTwo.influence_empty, hf0, hf1, hf01] at h
  norm_num at h

/-! ## 3. Two distinct valid schedules and KKT active-set equivalence -/

/-- Valid schedule trying edge `(0, 2)` first whenever available. -/
noncomputable def preferZeroNextEdge (active : Finset (Fin 3))
    (tried : Fin 3 → Finset (Fin 3)) : Option (Fin 3 × Fin 3) :=
  if (0, 2) ∈ CascadeModel.untriedEdges veeDigraph active tried then some (0, 2)
  else CascadeModel.defaultNextEdge veeDigraph active tried

/-- Valid schedule trying edge `(1, 2)` first whenever available. -/
noncomputable def preferOneNextEdge (active : Finset (Fin 3))
    (tried : Fin 3 → Finset (Fin 3)) : Option (Fin 3 × Fin 3) :=
  if (1, 2) ∈ CascadeModel.untriedEdges veeDigraph active tried then some (1, 2)
  else CascadeModel.defaultNextEdge veeDigraph active tried

theorem validNextEdge_preferZeroNextEdge :
    CascadeModel.ValidNextEdge veeDigraph preferZeroNextEdge := by
  intro active tried
  unfold preferZeroNextEdge
  by_cases h02 : (0, 2) ∈ CascadeModel.untriedEdges veeDigraph active tried
  · simp only [h02, ↓reduceIte]
    exact ⟨fun _ => ⟨(0, 2), h02, rfl⟩, fun hemp => absurd (hemp ▸ h02) (Finset.notMem_empty _)⟩
  · simp only [h02, ↓reduceIte]
    exact CascadeModel.validNextEdge_defaultNextEdge active tried

theorem validNextEdge_preferOneNextEdge :
    CascadeModel.ValidNextEdge veeDigraph preferOneNextEdge := by
  intro active tried
  unfold preferOneNextEdge
  by_cases h12 : (1, 2) ∈ CascadeModel.untriedEdges veeDigraph active tried
  · simp only [h12, ↓reduceIte]
    exact ⟨fun _ => ⟨(1, 2), h12, rfl⟩, fun hemp => absurd (hemp ▸ h12) (Finset.notMem_empty _)⟩
  · simp only [h12, ↓reduceIte]
    exact CascadeModel.validNextEdge_defaultNextEdge active tried

/-- `preferZeroNextEdge` and `preferOneNextEdge` select distinct edges from initial state `{0, 1}`,
yet induce identical final active-set probabilities matching
`veeLinear.toGeneralThresholdModel.activeSetProb`. -/
theorem veeLinear_schedule_invariance (A : Finset (Fin 3)) :
    preferZeroNextEdge ({0, 1} : Finset (Fin 3)) (fun _ => ∅) ≠
      preferOneNextEdge ({0, 1} : Finset (Fin 3)) (fun _ => ∅) ∧
    veeLinear.toGeneralThresholdModel.toCascadeModel.activeSetProb
        preferZeroNextEdge {0, 1} A =
      veeLinear.toGeneralThresholdModel.toCascadeModel.activeSetProb
        preferOneNextEdge {0, 1} A ∧
    veeLinear.toGeneralThresholdModel.toCascadeModel.activeSetProb
        preferZeroNextEdge {0, 1} A =
      veeLinear.toGeneralThresholdModel.activeSetProb {0, 1} A := by
  have h02 : (0, 2) ∈ CascadeModel.untriedEdges veeDigraph {0, 1} (fun _ => ∅) := by
    simp [veeDigraph]
  have h12 : (1, 2) ∈ CascadeModel.untriedEdges veeDigraph {0, 1} (fun _ => ∅) := by
    simp [veeDigraph]
  refine ⟨by simp [preferZeroNextEdge, preferOneNextEdge, h02, h12], ?_, ?_⟩
  · exact veeLinear.toGeneralThresholdModel.toCascadeModel.activeSetProb_congr_schedule
      validNextEdge_preferZeroNextEdge validNextEdge_preferOneNextEdge {0, 1} A
  · exact veeLinear.toGeneralThresholdModel.activeSetProb_toCascadeModel
      validNextEdge_preferZeroNextEdge {0, 1} A

/-- Saturation boundary (`g_v(X) = 1`, `1 - g_v(X) = 0`) witness: entering saturation on `veeLinear`
has conditional probability `prob 2 1 {0} = 1`, while at `X = {0, 1}` both
`veeLinear.toGeneralThresholdModel` and `criticalMassTwo` satisfy `thresholdFn 2 {0, 1} = 1`,
hitting the `0 / 0 = 0` division-by-zero boundary in `toCascadeModel.prob` with zero survival
probability and exact round-trip recovery via `toGeneralThresholdModel_toCascadeModel`. -/
theorem saturation_boundary_toCascadeModel (u : Fin 3) :
    veeLinear.toGeneralThresholdModel.toCascadeModel.prob 2 1 {0} = 1 ∧
    veeLinear.toGeneralThresholdModel.thresholdFn 2 {0, 1} = 1 ∧
    veeLinear.toGeneralThresholdModel.toCascadeModel.prob 2 u {0, 1} = 0 ∧
    veeLinear.toGeneralThresholdModel.toCascadeModel.survivalProb 2 {0, 1} = 0 ∧
    veeLinear.toGeneralThresholdModel.toCascadeModel.toGeneralThresholdModel =
      veeLinear.toGeneralThresholdModel ∧
    criticalMassTwo.thresholdFn 2 {0, 1} = 1 ∧
    criticalMassTwo.toCascadeModel.prob 2 u {0, 1} = 0 ∧
    criticalMassTwo.toCascadeModel.toGeneralThresholdModel = criticalMassTwo := by
  have hg_zero : veeLinear.toGeneralThresholdModel.thresholdFn 2 {0} = 1 / 2 := by
    simp [veeLinear]
  have hg_10 : veeLinear.toGeneralThresholdModel.thresholdFn 2 {1, 0} = 1 := by
    rw [veeLinear.toGeneralThresholdModel_thresholdFn, Finset.sum_pair (by decide)]
    norm_num [veeLinear]
  have hg_01 : veeLinear.toGeneralThresholdModel.thresholdFn 2 {0, 1} = 1 := by
    rw [veeLinear.toGeneralThresholdModel_thresholdFn, Finset.sum_pair (by decide)]
    norm_num [veeLinear]
  have hprob_enter : veeLinear.toGeneralThresholdModel.toCascadeModel.prob 2 1 {0} = 1 := by
    rw [GeneralThresholdModel.toCascadeModel_prob, hg_zero, hg_10]
    norm_num
  have hprob_sat_vee : veeLinear.toGeneralThresholdModel.toCascadeModel.prob 2 u {0, 1} = 0 := by
    rw [GeneralThresholdModel.toCascadeModel_prob, hg_01, sub_self, div_zero]
  have hsurv_sat_vee :
      veeLinear.toGeneralThresholdModel.toCascadeModel.survivalProb 2 {0, 1} = 0 := by
    have h := congrArg (fun M => M.thresholdFn 2 ({0, 1} : Finset (Fin 3)))
      veeLinear.toGeneralThresholdModel.toGeneralThresholdModel_toCascadeModel
    simp only [CascadeModel.toGeneralThresholdModel_thresholdFn, hg_01] at h
    linarith
  have hg_cm : criticalMassTwo.thresholdFn 2 {0, 1} = 1 := by
    simp [criticalMassTwo]
  have hprob_sat_cm : criticalMassTwo.toCascadeModel.prob 2 u {0, 1} = 0 := by
    rw [GeneralThresholdModel.toCascadeModel_prob, hg_cm, sub_self, div_zero]
  exact ⟨hprob_enter, hg_01, hprob_sat_vee, hsurv_sat_vee,
    veeLinear.toGeneralThresholdModel.toGeneralThresholdModel_toCascadeModel,
    hg_cm, hprob_sat_cm, criticalMassTwo.toGeneralThresholdModel_toCascadeModel⟩

/-! ## 4. Independent Cascade live-edge decomposition and `(1 - 1/e)` greedy bound -/

/-- Independent Cascade Model on `veeDigraph` with `p_{0,2} = 1 / 2` and `p_{1,2} = 1 / 3`. -/
noncomputable def veeIC : IndependentCascadeModel veeDigraph where
  edgeProb u v :=
    if u = 0 ∧ v = 2 then (1 / 2 : ℝ)
    else if u = 1 ∧ v = 2 then (1 / 3 : ℝ)
    else 0
  edgeProb_nonneg u v := by
    split_ifs <;> norm_num
  edgeProb_le_one u v := by
    split_ifs <;> norm_num
  edgeProb_eq_zero_of_not_adj u v hnot := by
    have h0 : ¬ (u = 0 ∧ v = 2) := fun ⟨hu, hv⟩ => by simp [veeDigraph, hu, hv] at hnot
    have h1 : ¬ (u = 1 ∧ v = 2) := fun ⟨hu, hv⟩ => by simp [veeDigraph, hu, hv] at hnot
    simp [h0, h1]

theorem veeIC_submodular_and_greedy :
    IsSubmodular veeIC.influence ∧
    IsSubmodular veeIC.toCascadeModel.influence ∧
    veeIC.influence {0, 1} =
      (∑ H : Digraph (Fin 3),
        liveGraphWeight veeIC H * ((liveReachable H ({0, 1} : Finset (Fin 3))).card : ℝ)) ∧
    (1 - Real.exp (-1)) * veeIC.influence ({0, 1} : Finset (Fin 3)) ≤
      veeIC.influence (submodularGreedy veeIC.influence ([0, 1, 2] : List (Fin 3)) 2) := by
  refine ⟨veeIC.isSubmodular_influence,
    veeIC.toCascadeModel.isSubmodular_influence_of_diminishingReturns
      veeIC.hasDiminishingReturns_toCascadeModel,
    veeIC.influence_eq_sum_liveGraphWeight {0, 1},
    veeIC.one_sub_exp_neg_one_mul_le_greedy_influence ([0, 1, 2] : List (Fin 3)) 2
      (OPT := ({0, 1} : Finset (Fin 3))) (by decide) (by decide)⟩

/-! ## 5. Nonprogressive 2-cycle oscillation and time-layered DAG correspondence -/

/-- Directed 2-cycle `0 ↔ 1`. -/
abbrev swapDigraph : Digraph (Fin 2) :=
  Digraph.mk' fun u v => decide (u ≠ v)

/-- Copy-other-vertex threshold model on `swapDigraph`: `g_0(X) = 1` iff `1 ∈ X`, and `g_1(X) = 1`
iff `0 ∈ X`. -/
def swapThreshold : GeneralThresholdModel swapDigraph where
  thresholdFn v X := if (1 - v) ∈ X then 1 else 0
  thresholdFn_empty v := by simp
  thresholdFn_le_one v X := by
    split_ifs <;> norm_num
  monotone v A B hAB := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hAB h1) h2
    · norm_num
    · exact le_rfl
  inNeighbors_congr v X := by
    have hmem : (1 - v) ∈ swapDigraph.inNeighbors v := by
      fin_cases v <;> simp [swapDigraph]
    simp [hmem]

theorem isSubmodular_swapThreshold (v : Fin 2) : IsSubmodular (swapThreshold.thresholdFn v) := by
  intro A B
  dsimp only [swapThreshold]
  by_cases hA : (1 - v) ∈ A <;> by_cases hB : (1 - v) ∈ B <;> simp [hA, hB]

/-- Starting from `{0}` under constant threshold `θ = 1 / 2`, the synchronous nonprogressive
process on `swapDigraph` oscillates `{0} ↦ {1} ↦ {0}` across steps `0, 1, 2` (vertex `0` switches
back to inactive at step `1`), while matching `swapThreshold.toTimeLayered 2` at every layer and
satisfying submodularity of `nonprogStepInfluence`. -/
theorem swapThreshold_oscillation_and_layered :
    let θ : Fin 2 × Fin 3 → ℝ := fun _ => (1 / 2 : ℝ)
    swapThreshold.nonprogActive θ ({0} : Finset (Fin 2)) 0 = {0} ∧
    swapThreshold.nonprogActive θ ({0} : Finset (Fin 2)) 1 = {1} ∧
    swapThreshold.nonprogActive θ ({0} : Finset (Fin 2)) 2 = {0} ∧
    (∀ (v : Fin 2) (t : Fin 3),
      (v, t) ∈ (swapThreshold.toTimeLayered 2).thresholdFinal θ
          (seedLayer0 2 ({0} : Finset (Fin 2))) ↔
        v ∈ swapThreshold.nonprogActive θ ({0} : Finset (Fin 2)) t) ∧
    IsSubmodular (swapThreshold.nonprogStepInfluence 2 2) := by
  intro θ
  have hθ0 : ∀ v : Fin 2, 0 < θ (v, 0) := fun _ => by norm_num [θ]
  have hstep1 : swapThreshold.nonprogActive θ ({0} : Finset (Fin 2)) 1 = {1} := by
    ext v
    have hm := swapThreshold.mem_nonprogActive_succ θ ({0} : Finset (Fin 2)) (k := 0) (by omega) v
    change v ∈ swapThreshold.nonprogActive θ {0} 1 ↔
      θ (v, 1) ≤ swapThreshold.thresholdFn v (swapThreshold.nonprogActive θ {0} 0) at hm
    rw [hm, swapThreshold.nonprogActive_zero]
    fin_cases v <;> norm_num [θ, swapThreshold]
  have hstep2 : swapThreshold.nonprogActive θ ({0} : Finset (Fin 2)) 2 = {0} := by
    ext v
    have hm := swapThreshold.mem_nonprogActive_succ θ ({0} : Finset (Fin 2)) (k := 1) (by omega) v
    change v ∈ swapThreshold.nonprogActive θ {0} 2 ↔
      θ (v, 2) ≤ swapThreshold.thresholdFn v (swapThreshold.nonprogActive θ {0} 1) at hm
    rw [hm, hstep1]
    fin_cases v <;> norm_num [θ, swapThreshold]
  exact ⟨swapThreshold.nonprogActive_zero θ ({0} : Finset (Fin 2)), hstep1, hstep2,
    swapThreshold.mem_thresholdFinal_toTimeLayered_iff hθ0 ({0} : Finset (Fin 2)),
    swapThreshold.isSubmodular_nonprogStepInfluence isSubmodular_swapThreshold 2 2⟩

/-! ## 6. Reverse reachability on a single arc and coverage with repeated samples -/

private abbrev oneEdge : Digraph Bool :=
  Digraph.mk' fun u v => !u && v

private noncomputable def oneEdgeIC (p : Set.Icc (0 : ℝ) 1) :
    IndependentCascadeModel oneEdge where
  edgeProb u v := if !u && v then p else 0
  edgeProb_nonneg _ _ := by split <;> simp [p.property.1]
  edgeProb_le_one _ _ := by split <;> simp [p.property.2]
  edgeProb_eq_zero_of_not_adj u v h := ite_eq_right_iff.mpr fun huv => (h huv).elim

-- For a two-vertex graph with the single arc a → b, only the empty graph
-- and the original graph can have positive live-graph weight.
private theorem singleArc_hit {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : Digraph V} (ic : IndependentCascadeModel G)
    (a b : V) (hne : a ≠ b) (all : ∀ v, v = a ∨ v = b)
    (edge : ∀ u v, G.Adj u v ↔ u = a ∧ v = b) (s : V) :
    Fintype.card V * (ic.rrLaw.toOuterMeasure {R | ({s} ∩ R).Nonempty}).toReal =
      if s = b then 1 else 1 + ic.edgeProb a b := by
  classical
  have hbot : liveReachable ⊥ {s} = {s} := by
    ext u
    simp only [mem_liveReachable, Finset.mem_singleton, exists_eq_left]
    exact Relation.reflTransGen_iff_eq fun _ => id
  have hedge : liveReachable G {s} = if s = b then {b} else {a, b} := by
    have : IsTrans V G.Adj := ⟨by simp only [edge]; grind⟩
    ext u
    simp only [mem_liveReachable, Finset.mem_singleton, exists_eq_left,
      Relation.reflTransGen_eq_reflGen, Relation.reflGen_iff, edge]
    rcases all s with rfl | rfl <;> simp [hne, hne.symm]
  have weight (H : Digraph V) (hh : H ≤ G) :
      liveGraphWeight ic H = if H.Adj a b then ic.edgeProb a b else 1 - ic.edgeProb a b := by
    unfold liveGraphWeight
    rw [Finset.prod_eq_single (a, b)]
    · rintro ⟨u,v⟩ _ h
      have no : ¬ G.Adj u v := fun e => h (Prod.ext ((edge u v).mp e).1 ((edge u v).mp e).2)
      simp [show ¬ H.Adj u v from fun e => no (hh e), ic.edgeProb_eq_zero_of_not_adj u v no]
    · simp
  have hab := (edge a b).mpr ⟨rfl, rfl⟩
  rw [← ic.influence_eq_card_mul_rr_hit, IndependentCascadeModel.influence_eq_sum_liveGraphWeight,
    ← Finset.sum_subset (Finset.subset_univ ({G, ⊥} : Finset (Digraph V))) ?_]
  · have hg : G ≠ ⊥ := fun e => by simp [e] at hab
    rw [Finset.sum_pair hg, hbot, hedge, weight G le_rfl, weight ⊥ bot_le]
    split_ifs <;> simp_all
    ring
  · intro H _ hH
    rw [liveGraphWeight_eq_zero_of_not_le, zero_mul]
    intro hle
    apply hH
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases he : H.Adj a b
    · left
      refine le_antisymm hle fun u v huv => ?_
      obtain ⟨rfl, rfl⟩ := (edge u v).mp huv
      exact he
    · right
      refine eq_bot_iff.mpr fun u v huv => ?_
      obtain ⟨rfl, rfl⟩ := (edge u v).mp (hle huv)
      exact he huv

private theorem oneEdge_rr_hit (p : Set.Icc (0 : ℝ) 1) (s : Bool) :
    ((oneEdgeIC p).rrLaw.toOuterMeasure {R | ({s} ∩ R).Nonempty}).toReal =
      (if s then 1 else 1 + (p : ℝ)) / 2 := by
  have h := singleArc_hit (oneEdgeIC p) false true (by decide) (by decide)
    (by intro u v; simp [oneEdge]) s
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm, h]
  rfl

-- With no live edge, each singleton has influence one. Selecting the root
-- on a single draw gives empirical influence two for either possible root.
example (u : Bool) :
    let ic := oneEdgeIC ⟨0, by norm_num⟩
    let f := rrCoverage (fun _ : Fin 1 => ({u} : Finset Bool))
    let S := submodularGreedy f [false, true] 1
    2 * f S = 2 ∧ ic.influence S = 1 := by
  intro ic f S
  have hs : S = {u} := by
    have hu : [false, true].eraseDups = [false, true] := by decide
    cases u <;> simp +decide [S, f, submodularGreedy, submodularGreedyLoop,
      submodularGreedyStep, scanCandidates, rrCoverage_eq_card_filter, hu, not_lt.mpr zero_le_one]
  rw [hs, IndependentCascadeModel.influence_eq_card_mul_rr_hit]
  dsimp only [ic]
  rw [oneEdge_rr_hit, Fintype.card_bool]
  norm_num [f, rrCoverage_eq_card_filter]

-- When false → true always succeeds, the target alone fails the approximation
-- guarantee for k = 1 and ε = 1/10 against the feasible singleton source.
private theorem target_fails :
    let ic := oneEdgeIC ⟨1, by norm_num⟩
    ic.influence {true} < (1 - Real.exp (-1) - 1 / 10) * ic.influence {false} := by
  intro ic
  have hi (s : Bool) : ic.influence {s} = if s then 1 else 2 := by
    rw [IndependentCascadeModel.influence_eq_card_mul_rr_hit]
    dsimp only [ic]
    rw [oneEdge_rr_hit, Fintype.card_bool]
    cases s <;> norm_num
  rw [hi, hi]
  norm_num
  linarith [Real.exp_neg_one_lt_d9]

private theorem source_of_approx :
    let ic := oneEdgeIC ⟨1, by norm_num⟩
    {S : Finset Bool | S.card = 1 ∧ ∀ A : Finset Bool, A.card ≤ 1 →
      (1 - Real.exp (-1) - 1 / 10) * ic.influence A ≤ ic.influence S} ⊆ {{false}} := by
  intro ic S hS
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS.1
  cases v
  · rfl
  · exact (target_fails.not_ge (hS.2 {false} (by decide))).elim

-- Even with the target first in the tie order, enough online samples select
-- the source with probability at least 3/5. The sample size bound rounds 4000 log 15 up to 10833.
-- The source row may be empty or include the absent reverse edge true → false.
example (extra : Bool) {J : ℕ} (hJ : 10833 ≤ J) :
    let ic := oneEdgeIC ⟨1, by norm_num⟩
    let incoming (v : Bool) := if v then [false] else if extra then [true] else []
    3 / 5 ≤ ((Cslib.OracleComp.evalWith ic.rrHandler
      (fixedSampleGreedy incoming J 1 [true, false])).toOuterMeasure {{false}}).toReal := by
  intro ic incoming
  have h := ic.fixedSampleGreedy_approx incoming
    (by cases extra <;> decide) (by cases extra <;> decide)
    (xs := [true, false]) (by decide) (k := 1) (by decide) (by decide) (J := J)
    (ε := 1 / 10) (β := 2 / 5) (by norm_num) (by norm_num) (by
      have hc : (Finset.univ.filter fun S : Finset Bool => S.card ≤ 1).card = 3 := by decide
      rw [hc, Fintype.card_bool]
      norm_num
      rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      have hj : (10833 : ℝ) ≤ J := by exact_mod_cast hJ
      linarith [Real.log_three_lt_d9, Real.log_five_lt_d9])
  rw [show (3 : ℝ) / 5 = 1 - 2 / 5 by norm_num]
  exact h.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ source_of_approx)

-- A second candidate in the target row is a nonedge. It increases the charge even
-- though the search law stays the same. With ε = 1/10, round 614400 log 2 up.
example {B : ℕ} (hB : 425870 ≤ B) :
    let ic := oneEdgeIC ⟨1, by norm_num⟩
    let incoming (v : Bool) := if v then [false, true] else []
    3 / 5 ≤ ((Cslib.OracleComp.evalWith ic.rrHandler
      (reverseInfluenceSampling incoming B 1 [true, false])).toOuterMeasure {{false}}).toReal := by
  intro ic incoming
  have h := ic.reverseInfluenceSampling_approx incoming (by decide) (by decide)
    (xs := [true, false]) (by decide) (k := 1) (by decide) (B := B)
    (ε := 1 / 10) (by norm_num) (by
      rw [show rrCost incoming Finset.univ = 3 by decide, Fintype.card_bool]
      norm_num
      have hr : (425870 : ℝ) ≤ B := by exact_mod_cast hB
      linarith [Real.log_two_lt_d9])
  exact h.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ source_of_approx)

-- Both zero seeds and log 1 allow a zero budget. The order still determines a full
-- selection on the singleton graph even though the sampler draws nothing.
example {G : Digraph Unit} [DecidableRel G.Adj] (ic : IndependentCascadeModel G) :
    3 / 5 ≤ ((Cslib.OracleComp.evalWith ic.rrHandler
      (reverseInfluenceSampling (fun _ => [()]) 0 1 [()])).toOuterMeasure
        {Finset.univ}).toReal := by
  have h := ic.reverseInfluenceSampling_approx (fun _ => [()])
    (by intro v w _; simp) (by simp) (xs := [()]) (by decide) (k := 1) (by decide)
    (ε := 1 / 2) (by norm_num) (B := 0) (by simp)
  refine h.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_)
  intro S hS
  exact S.eq_univ_of_card (by simpa using hS.1)

example :
    let ic := oneEdgeIC ⟨1, by norm_num⟩
    let incoming (v : Bool) := if v then [false] else []
    3 / 5 ≤ ((Cslib.OracleComp.evalWith ic.rrHandler
      (reverseInfluenceSampling incoming 0 0 [true, false])).toOuterMeasure {∅}).toReal := by
  intro ic incoming
  have h := ic.reverseInfluenceSampling_approx incoming (by decide) (by decide)
    (xs := [true, false]) (by decide) (k := 0) (by decide)
    (ε := 1) (by norm_num) (B := 0) (by simp)
  exact h.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _
    (fun _ hS => Finset.card_eq_zero.mp hS.1))

-- Two identical draws occupy two slots. Changing the unused third draw has no effect.
example :
    let cost := rrCost (fun _ : Bool => [])
    let tape (v : Bool) : Fin 3 → Finset Bool := ![{false}, {false}, {v}]
    rrPrefix cost 2 (tape true) = {0, 1} ∧
      rrSeeds cost 2 1 [true, false] (tape true) = rrSeeds cost 2 1 [true, false] (tape false) := by
  intro cost tape
  exact ⟨by decide, rrSeeds_eq_of_eqOn_prefix (by decide) _ _⟩

-- With the same candidate order, false wins 2 to 1 on three draws and true wins
-- the tie on the two distinct draws. Repeating a candidate adds no extra seed.
example :
    let cost := rrCost (fun _ : Bool => [])
    let tape : Fin 3 → Finset Bool := ![{false}, {false}, {true}]
    let pair : Fin 2 → Finset Bool := ![{false}, {true}]
    rrSeeds cost 3 1 [true, false] tape = {false} ∧
      rrSeeds cost 2 1 [true, false] pair = {true} ∧
      (rrSeeds cost 3 2 [true, true] tape).card = 1 := by
  intro cost tape pair
  have hu : [true, false].eraseDups = [true, false] := by decide
  have h : rrPrefix cost 3 tape = Finset.univ := by decide
  have h' : rrPrefix cost 2 pair = Finset.univ := by decide
  refine ⟨?_, ?_, by rw [card_rrSeeds]; decide⟩ <;>
    simp +decide [rrSeeds, h, h', submodularGreedy, submodularGreedyLoop, submodularGreedyStep,
      scanCandidates, rrCoverage_subtype, hu, tape, pair]

-- With costs 1, 2, 2, budgets 2 and 3 retain the same two draws by overshoot
-- and exact exhaustion respectively.
example :
    let incoming (v : Bool) := if v then [false] else []
    let tape : Fin 3 → Finset Bool := ![{false}, {false, true}, {false, true}]
    let kept := rrPrefix (rrCost incoming)
    kept 0 tape = ∅ ∧ kept 2 tape = {0, 1} ∧ kept 3 tape = {0, 1} := by
  decide

-- On the actual two-draw product law, stopping at the first draw reveals a target hit.
open MeasureTheory in
example :
    let _ : MeasurableSpace (Finset Bool) := ⊤
    let _ : MeasurableSingletonClass (Finset Bool) := ⟨fun _ => trivial⟩
    let ic := oneEdgeIC ⟨1, by norm_num⟩
    let incoming (v : Bool) := if v then [false] else []
    let P := Measure.pi (fun _ : Fin 2 => ic.rrLaw.toMeasure)
    let hit := {ω : Fin 2 → Finset Bool | true ∈ ω 0}
    let stop := {ω : Fin 2 → Finset Bool | (rrPrefix (rrCost incoming) 2 ω).card = 1}
    P.real hit = 1 / 2 ∧ P.real stop = 1 / 2 ∧ (ProbabilityTheory.cond P stop).real hit = 1 := by
  intro inst hinst ic incoming P hit stop
  have prob (v : Bool) : P.real {ω | v ∈ ω 0} = (if v then 1 else 2) / 2 := by
    let E := {Z : Finset Bool | ({v} ∩ Z).Nonempty}
    have h := (measurePreserving_eval (fun _ : Fin 2 => ic.rrLaw.toMeasure) 0).measure_preimage
      (Set.toFinite E).measurableSet.nullMeasurableSet
    have hE := ic.rrLaw.toMeasure_apply_eq_toOuterMeasure_apply (Set.toFinite E).measurableSet
    have hprob := congrArg ENNReal.toReal (h.trans hE)
    simp only [E, ic, oneEdge_rr_hit] at hprob
    norm_num [P, measureReal_def, Set.preimage, Finset.Nonempty, ic] at hprob ⊢
    exact hprob
  have source : ∀ᵐ ω ∂P, false ∈ ω 0 := by
    rw [ae_iff_prob_eq_one (measurable_of_countable _)]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp
    rw [← measureReal_def, prob]
    norm_num
  have same : stop =ᵐ[P] hit := by
    filter_upwards [source] with ω hω
    exact (show ∀ w : Fin 2 → Finset Bool, false ∈ w 0 →
      ((rrPrefix (rrCost incoming) 2 w).card = 1 ↔ true ∈ w 0) by decide) ω hω
  have half : P.real hit = 1 / 2 := prob true
  refine ⟨half, (measureReal_congr same).trans half, ?_⟩
  have hn : P stop ≠ 0 := by
    rw [measure_congr same]
    intro he
    norm_num [measureReal_def, he] at half
  have hs : stop =ᵐ[ProbabilityTheory.cond P stop] hit :=
    (ProbabilityTheory.cond_absolutelyContinuous (μ := P) (s := stop)).ae_le same
  rw [measureReal_def, ← measure_congr hs,
    ProbabilityTheory.cond_apply_self hn (measure_ne_top _ _), ENNReal.toReal_one]

-- Vertex 0 appears last in the candidate list. It covers three indices, leaving
-- only the last sample uncovered, so 1 gains nothing and 2 covers the fourth index.
private def rrSamples : Fin 4 → Finset (Fin 3) := ![{0, 1}, {0}, {0}, {2}]

-- At k = n, greedy must still pick vertex 1 after all four indices have been covered.
example :
    let f := rrCoverage rrSamples
    let xs : List (Fin 3) := [1, 2, 0]
    submodularGreedy f xs 1 = {0} ∧ f {0} = 3 ∧
      marginalGain f {0} 1 = 0 ∧ marginalGain f {0} 2 = 1 ∧
      submodularGreedy f xs 2 = {0, 2} ∧ f (submodularGreedy f xs 2) = 4 ∧
      marginalGain f {0, 2} 1 = 0 ∧ submodularGreedy f xs 3 = Finset.univ := by
  intro f xs
  have hu : xs.eraseDups = [1, 2, 0] := by decide
  obtain ⟨h₁, h₂, h₃⟩ : submodularGreedy f xs 1 = {0} ∧ submodularGreedy f xs 2 = {0, 2} ∧
      submodularGreedy f xs 3 = Finset.univ := by
    simp +decide [f, submodularGreedy, submodularGreedyLoop, submodularGreedyStep,
      scanCandidates, rrCoverage_eq_card_filter, hu]
  rw [h₁, h₂, h₃]
  simp only [f, rrCoverage_eq_card_filter, marginalGain_rrCoverage]
  norm_cast

/-! ## 7. Triggering sets -/

section Triggering

open Cslib.Probability Finset

-- IC can miss both seeds. The LT weights exhaust the available mass.
private example :
    ((veeIC.toTriggeringModel.trigger 2).toOuterMeasure
      {r | Disjoint ({0, 1} : Finset (Fin 3)) r.val}).toReal = 1 / 3 ∧
    ((veeLinear.toTriggeringModel.trigger 2).toOuterMeasure
      {r | Disjoint ({0, 1} : Finset (Fin 3)) r.val}).toReal = 0 := by
  rw [veeIC.prob_disjoint_trigger, veeLinear.prob_disjoint_trigger]
  norm_num [veeIC, veeLinear]

-- Both incoming edges are live together or absent together, each with probability 1/2.
private noncomputable def paired : TriggeringModel veeDigraph where
  trigger v := (PMF.uniformOfFintype Bool).map fun b =>
    if h : v = 2 ∧ b = true then
      ⟨{0, 1}, by intro u hu; simpa [veeDigraph, h.1] using hu⟩
    else ⟨∅, by simp⟩

private example : paired.activeSetProb {0, 1} {0, 1} = 1 / 2 := by
  let B : Finset (Fin 3) := {0, 1}
  let H := TriggeringModel.graph (G := veeDigraph)
  have he : H ⁻¹' {g | liveReachable g B = B} =
      (fun x => x 2) ⁻¹' {r : TriggeringModel.Reply veeDigraph 2 | r.val = ∅} := by
    ext x
    change liveReachable (H x) B = B ↔ (x 2).val = ∅
    constructor
    · intro h
      refine eq_empty_of_forall_notMem fun u hu => ?_
      have hB : u ∈ B := by simpa [B, veeDigraph] using (x 2).property u hu
      have hv : (2 : Fin 3) ∈ liveReachable (H x) B :=
        mem_liveReachable.mpr ⟨u, hB, .single hu⟩
      rw [h] at hv
      exact (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3))) hv
    · intro hx
      refine liveReachable_eq_self_of_closed fun u _ v huv => ?_
      have hv : v = 2 := by
        exact (of_decide_eq_true (show decide ((u = 0 ∨ u = 1) ∧ v = 2) = true from
          (x v).property u huv)).2
      subst v
      change u ∈ (x 2).val at huv
      simp [hx] at huv
  rw [TriggeringModel.activeSetProb, TriggeringModel.liveGraphLaw, PMF.toOuterMeasure_map_apply]
  change ((PMF.pi paired.trigger).toOuterMeasure (H ⁻¹' {g | liveReachable g B = B})).toReal = _
  rw [he, ← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval, paired, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_bool]
  norm_num [Set.indicator, PMF.uniformOfFintype_apply]

-- Self-loops can change local avoidance probabilities without changing any final set.
private abbrev loops : Digraph Unit := Digraph.mk' fun _ _ => true

private noncomputable def never : IndependentCascadeModel loops where
  edgeProb _ _ := 0
  edgeProb_nonneg _ _ := le_rfl
  edgeProb_le_one _ _ := zero_le_one
  edgeProb_eq_zero_of_not_adj _ _ _ := rfl

private noncomputable def selfTrigger : TriggeringModel loops where
  trigger v := PMF.pure ⟨{v}, by simp [loops]⟩

private example :
    (∀ S A, selfTrigger.activeSetProb S A =
      never.toCascadeModel.activeSetProb (CascadeModel.defaultNextEdge loops) S A) ∧
    ((selfTrigger.trigger ()).toOuterMeasure {r | Disjoint ({()} : Finset Unit) r.val}).toReal ≠
      never.toCascadeModel.survivalProb () {()} := by
  constructor
  · intro S A
    apply selfTrigger.activeSetProb_eq_of_survival _ _ CascadeModel.validNextEdge_defaultNextEdge
    intro v X hv _
    have he : X = ∅ := Finset.eq_empty_of_forall_notMem fun u hu =>
      hv (Subsingleton.elim u v ▸ hu)
    rw [he, CascadeModel.survivalProb_empty]
    rw [selfTrigger, PMF.toOuterMeasure_pure_apply]
    simp
  · rw [show ({()} : Finset Unit) = insert () ∅ from rfl,
      never.toCascadeModel.survivalProb_insert () (notMem_empty _), CascadeModel.survivalProb_empty]
    rw [selfTrigger, PMF.toOuterMeasure_pure_apply]
    simp [never]

end Triggering

/-! ## 8. Clocked reverse influence sampling on a single arc -/

open Cslib.Algorithms.WordRAM Cslib.WordRAM Cslib.Probability MeasureTheory

private abbrev arc (a b : Fin 2) := Digraph.mk' fun u v => decide (u = a ∧ v = b)

private noncomputable def arcIC (a b : Fin 2) (p : Set.Icc (0 : ℝ) 1) :
    IndependentCascadeModel (arc a b) where
  edgeProb u v := if u = a ∧ v = b then p else 0
  edgeProb_nonneg _ _ := by split <;> simp [p.property.1]
  edgeProb_le_one _ _ := by split <;> simp [p.property.2]
  edgeProb_eq_zero_of_not_adj u v h := ite_eq_right (by simpa [arc] using h)

-- A single retained sample selects 0 exactly when it contains 0, including a tie.
private theorem firstSeed (cost : Finset (Fin 2) → ℕ) (ω : Fin 1 → Finset (Fin 2))
    (hne : (ω 0).Nonempty) :
    rrSeeds cost 1 1 (List.finRange 2) ω = if 0 ∈ ω 0 then {0} else {1} := by
  have hp : rrPrefix cost 1 ω = {0} := by
    ext i
    fin_cases i
    simp [rrPrefix]
  have hc (S : Finset (Fin 2)) :
      rrCoverage (fun i : ↥(rrPrefix cost 1 ω) => ω i) S =
        if (S ∩ ω 0).Nonempty then 1 else 0 := by
    rw [rrCoverage_subtype, hp, Finset.sum_singleton]
  have h : 0 ∈ ω 0 ∨ 1 ∈ ω 0 := by
    obtain ⟨v, hv⟩ := hne
    fin_cases v <;> simp_all
  rw [rrSeeds, show List.finRange 2 = [0, 1] by decide]
  by_cases h0 : 0 ∈ ω 0 <;> by_cases h1 : 1 ∈ ω 0 <;>
    norm_num [submodularGreedy, submodularGreedyLoop, submodularGreedyStep, scanCandidates,
      show ([0, 1] : List (Fin 2)).eraseDups = [0, 1] by decide, hc, Finset.Nonempty,
      h0, h1]
  tauto

-- With 0 → 1 of bias 1/2, root 0 and a successful trial from root 1 both select 0.
example :
    let ic := arcIC 0 1 ⟨1 / 2, by norm_num⟩
    let rows : Fin 2 → List (Fin 2) := ![[], [0]]
    let out := (risRun ic rows 1 1 8 606).map (Bernoulli.Simulates.readOutput (risSeeds 2))
    (out.toOuterMeasure {some {0}}).toReal = 3 / 4 ∧
      (out.toOuterMeasure {some {1}}).toReal = 1 / 4 := by
  intro ic rows out
  let : MeasurableSpace (Finset (Fin 2)) := ⊤
  let : MeasurableSingletonClass (Finset (Fin 2)) := ⟨fun _ => trivial⟩
  have law := (risRun_law ic (incoming := rows) (B := 1) (k := 1) (ticks := 606)
    (w := 8) (by decide) (by decide) (by decide)).2
  rw [ic.evalWith_reverseInfluenceSampling rows (by decide) (by decide)] at law
  let P := Measure.pi (fun _ : Fin 1 => ic.rrLaw.toMeasure)
  let hit := {ω : Fin 1 → Finset (Fin 2) | 0 ∈ ω 0}
  have prob : P.real hit = 3 / 4 := by
    let E := {Z : Finset (Fin 2) | ({0} ∩ Z).Nonempty}
    have h := (measurePreserving_eval (fun _ : Fin 1 => ic.rrLaw.toMeasure) 0).measure_preimage
      (Set.toFinite E).measurableSet.nullMeasurableSet
    have hw := ic.rrLaw.toMeasure_apply_eq_toOuterMeasure_apply (Set.toFinite E).measurableSet
    have eq := congrArg ENNReal.toReal (h.trans hw)
    have hh := singleArc_hit ic 0 1 (by decide) (by decide) (by decide) 0
    norm_num [P, hit, measureReal_def, E, Set.preimage, Finset.Nonempty, ic, arcIC] at eq hh ⊢
    linarith
  have ha : ∀ᵐ ω ∂P, (ω 0).Nonempty :=
    (measurePreserving_eval _ 0).quasiMeasurePreserving.ae ic.ae_rrLaw_nonempty
  have event (v : Fin 2) : (out.toOuterMeasure {some {v}}).toReal =
      P.real {ω | (if 0 ∈ ω 0 then (0 : Fin 2) else 1) = v} := by
    unfold out
    rw [law, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
      ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet,
      PMF.toMeasure_pi]
    apply measureReal_congr
    filter_upwards [ha] with ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Option.some.injEq,
      firstSeed _ ω hω]
    split <;> simp
  rw [event, event]
  have hc : P.real hitᶜ = 1 / 4 := by
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ, prob]
    norm_num
  rw [show hitᶜ = {ω | 0 ∉ ω 0} by ext; simp [hit]] at hc
  simpa [hit] using And.intro prob hc

-- The reverse arc makes the sink win ties. Its influence is too small for ε = 1/10.
example :
    let ic := arcIC 1 0 ⟨1, by norm_num⟩
    let rows : Fin 2 → List (Fin 2) := ![[1], []]
    let B := ⌈819200 * Real.log 2⌉₊
    (∀ t, ∀ c ∈ (risRun ic rows 1 B 27 t).support, c.Bounded 27) ∧
    3 / 5 ≤ ((risRun ic rows 1 B 27 (416 * B)).toOuterMeasure
      {c | ∃ e y, c = .halted e y ∧ risSeeds 2 e y = {1}}).toReal := by
  intro ic rows B
  have h := reverseInfluenceSampling_spec ic (incoming := rows) (k := 1) (ε := 1 / 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  have hm : risEdgeCount (arc 1 0) = 2 := by
    have h0 : (arc 1 0).inNeighbors 0 = {1} := by ext; simp [arc]
    have h1 : (arc 1 0).inNeighbors 1 = ∅ := by ext; simp [arc]
    simp [risEdgeCount, Fin.sum_univ_two, ← Digraph.card_inNeighbors, h0, h1]
  have hb : Fits 27 (128 * B) := by
    have bound : B ≤ 819200 := Nat.ceil_le.mpr (by
      norm_num; linarith [Real.log_two_lt_d9])
    unfold Fits
    omega
  have he : 4096 * ((risEdgeCount (arc 1 0) : ℝ) * 1 * 100 *
      Real.log 2) = 819200 * Real.log 2 := by rw [hm]; norm_num; ring
  dsimp only at h
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at h
  rw [he] at h
  refine ⟨fun t c hc => Bernoulli.eval_bounded_init (h.2.2 27 hb).1 hc, ?_⟩
  refine (h.2.2 27 hb).2.2.2.trans (PMF.toOuterMeasure_toReal_mono _ ?_)
  rintro c ⟨e, y, rfl, hs, hgood⟩
  refine ⟨e, y, rfl, ?_⟩
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hs
  rw [hv] at hgood ⊢
  fin_cases v
  · have hi (v : Fin 2) : ic.influence {v} = if v = 0 then 1 else 2 := by
      rw [ic.influence_eq_card_mul_rr_hit, singleArc_hit ic 1 0 (by decide) (by decide)
        (by decide)]
      norm_num [ic, arcIC]
    have hh := hgood {1} (by decide)
    norm_num [hi] at hh
    linarith [Real.exp_neg_one_lt_d9]
  · rfl

/-! ## 9. IMM under the triggering model -/

section

open IMM Finset

-- Five copies of {0} pass the first test at equality. The two extra draws favor 1,
-- so discarding the pilot would change the winner. With unit weights the bill is
-- 5 + 2 * 7 for records and 2 * 8 for candidate slots.
private example :
    let P : Schedule := ⟨1, 2, 3⟩
    let xs : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
    let ω : Fin 25 → Finset (Fin 8) := fun i => if i.val < 5 then {0} else {1}
    P.run (fun _ => 1) xs 1 ω = ⟨{0}, 7, 1, 35⟩ := by
  intro P xs ω
  have hp : P.probe 1 = 5 := by norm_num [Schedule.probe, P]
  have hu : xs.eraseDups = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hg (t : ℕ) (ht : t ≤ 25) (h : t = 5 ∨ t = 7) :
      submodularGreedy (rrCoverage (Fin.take t ht ω)) xs 1 = {0} := by
    rw [submodularGreedy, hu, submodularGreedyLoop, submodularGreedyLoop]
    let f := rrCoverage (Fin.take t ht ω)
    change insert (scanCandidates f ∅ 0 (f {0}) [1, 2, 3, 4, 5, 6, 7]).1 ∅ = {0}
    rw [scanCandidates_eq_of_forall_le]
    · rfl
    · intro v _
      unfold f
      rw [rrCoverage_eq_card_filter, rrCoverage_eq_card_filter, Nat.cast_le]
      rcases h with rfl | rfl <;> decide +revert
  have hh (t : ℕ) (ht : t ≤ 25) (h : t = 5) : rrCoverage (Fin.take t ht ω) {0} = 5 := by
    subst t
    rw [rrCoverage_eq_card_filter]
    norm_cast
  have he : P.estimate xs 1 ω 1 = 1 / 2 := by
    rw [Schedule.estimate, dite_eq_left (by omega : P.probe 1 ≤ 25)]
    dsimp only
    rw [hg _ _ (.inl hp), hh _ _ hp, hp]
    norm_num [P]
  have hs : P.stop xs 1 ω = 1 := by
    have hl := P.stop_le_of_pass xs 1 ω (le_refl 1) (by rw [he, pow_one])
    exact le_antisymm hl (P.stop_pass xs 1 ω (hl.trans_lt (by decide))).1
  have ht : P.length xs 1 ω = 7 := by
    rw [Schedule.length, Schedule.lower, hs]
    norm_num [he, Schedule.required, hp, P]
  have hseed : P.seeds xs 1 ω = {0} := hg _ _ (.inr (by rw [ht]; decide))
  rw [Schedule.run_eq]
  simp only [hseed, Schedule.charges, Schedule.volume, Schedule.work, ht, hs,
    show min 7 25 = 7 by decide, sum_range_succ, sum_range_zero, hp]
  norm_num [scans, Schedule.probe, Fin.card_filter_val_lt]

-- An exhausted tape cannot supply the first required record.
private example (P : Schedule) (ω : Fin 0 → Finset (Fin 2)) :
    (P.run (fun _ => 1) [0, 1] 1 ω).samples = 0 := by
  simp [Schedule.run_eq]

-- Vertex 1 always takes 0. Vertex 2 takes both predecessors or neither. Vertex 3 is isolated.
private abbrev forkGraph : Digraph (Fin 4) :=
  Digraph.mk' fun u v => decide ((u = 0 ∧ v = 1) ∨ ((u = 0 ∨ u = 1) ∧ v = 2))

private noncomputable def forkModel : TriggeringModel forkGraph where
  trigger v :=
    if h : v = 1 then PMF.pure ⟨{0}, by simp [forkGraph, h]⟩
    else (PMF.uniformOfFintype Bool).map fun b =>
      if h : v = 2 ∧ b = true then
        ⟨{0, 1}, by simp [forkGraph, h.1]⟩
      else ⟨∅, by simp⟩

-- Seed 0 reaches at least two vertices. Neither sink reaches another vertex, so
-- a successful run with ε = 1/10 must choose one of the two nonsinks.
-- With four vertices the program also completes exactly one probe.
private example :
    let rows := fun v => (forkGraph.inNeighbors v).toList
    let P := schedule 4 1 (1 / 10) 1
    let w := (immWordLimit rows 1 P).size
    ∀ T ≥ immClock rows 1 P,
      let run := Bernoulli.eval (immBias forkModel rows) w immCode T
        (State.init (immInput rows 1 P))
      3 / 4 ≤ (run.toOuterMeasure (immEvent 4 fun S _ probes =>
        probes = 1 ∧ (S = {0} ∨ S = {1}))).toReal := by
  intro rows P w T hT run
  have hw : Fits w (immWordBound rows 1 P) :=
    lt_of_le_of_lt (immWordBound_le rows 1 P) (Nat.lt_size_self _)
  have law := (immRun_spec forkModel (k := 1) (ε := 1 / 10) (ℓ := 1) (by decide)
    (by decide) (by decide) (by norm_num) (by norm_num) zero_le_one w hw).2.2 T hT
  unfold run
  rw [law.1]
  have h := forkModel.imm_approx_and_expected_work (xs := List.finRange 4)
    (k := 1) (ε := 1 / 10) (ℓ := 1) (List.toFinset_finRange _) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) zero_le_one
  have spread (S : Finset (Fin 4)) : forkModel.influence S =
      ∑ H, (forkModel.liveGraphLaw H).toReal * (liveReachable H S).card := by
    rw [forkModel.influence_eq_card_mul_rr_hit, TriggeringModel.rrLaw,
      ← expect_card_liveReachable_eq_card_mul_rr_hit, PMF.expect]
  have h0 : 2 ≤ forkModel.influence {0} := by
    rw [spread]
    refine PMF.le_sum_toReal_mul_of_support _ fun H hH => ?_
    rw [TriggeringModel.liveGraphLaw, PMF.support_map] at hH
    obtain ⟨rows, hr, rfl⟩ := hH
    have h1 := (PMF.mem_support_pi_iff _ _).mp hr 1
    simp only [forkModel, dite_true, PMF.mem_support_pure_iff] at h1
    have hedge : (TriggeringModel.graph rows).Adj 0 1 := by
      change 0 ∈ (rows 1).val
      rw [h1]
      simp
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆ liveReachable (TriggeringModel.graph rows) {0} :=
      insert_subset (subset_liveReachable _ _ (mem_singleton_self _))
        (singleton_subset_iff.mpr (mem_liveReachable.mpr ⟨0, mem_singleton_self _, .single hedge⟩))
    exact_mod_cast (show 2 ≤ ({0, 1} : Finset (Fin 4)).card by decide).trans (card_le_card hsub)
  refine le_trans (by norm_num : (3 : ℝ) / 4 ≤ 1 - 1 / (Fintype.card (Fin 4) : ℝ) ^ (1 : ℝ))
    (h.2.1.trans ?_)
  rw [← PMF.toOuterMeasure_apply_inter_support]
  refine PMF.toOuterMeasure_toReal_mono _ ?_
  rintro out ⟨hgood, hout⟩
  refine ⟨?_, ?_⟩
  · rw [forkModel.imm_eq_map_run, Fintype.card_fin, PMF.support_map] at hout
    obtain ⟨ω, -, rfl⟩ := hout
    rw [Schedule.run_eq]
    have upper := P.stop_le (List.finRange 4) 1 ω
    have one : rounds (Fintype.card (Fin 4)) = 1 := by decide
    refine le_antisymm (upper.trans_eq one) (le_of_not_gt fun hlt => ?_)
    exact (P.stop_pass (List.finRange 4) 1 ω (hlt.trans_eq one.symm)).1.not_ge
      (Nat.lt_one_iff.mp hlt).le
  obtain ⟨v, hv⟩ := card_eq_one.mp (h.1 out hout).1
  by_cases hsrc : v = 0 ∨ v = 1
  · simpa [hv] using hsrc
  have hs : forkModel.influence {v} ≤ 1 := by
    rw [spread]
    refine PMF.sum_toReal_mul_le_of_support _ fun H hH => ?_
    rw [TriggeringModel.liveGraphLaw, PMF.support_map] at hH
    obtain ⟨rows, _, rfl⟩ := hH
    have hc : liveReachable (TriggeringModel.graph rows) {v} = {v} := by
      refine liveReachable_eq_self_of_closed fun u hu w huw => ?_
      obtain rfl := mem_singleton.mp hu
      have ha := (rows w).property u huw
      simp [forkGraph, not_or.mp hsrc] at ha
    simp [hc]
  have hh := hgood {0} (by decide)
  rw [hv] at hh
  exfalso
  have hr : 1 / 2 < 1 - Real.exp (-1) - 1 / 10 := by linarith [Real.exp_neg_one_lt_d9]
  linarith only [hs, hh, mul_lt_mul_of_pos_right hr (by linarith : 0 < forkModel.influence {0}), h0]

end

end CslibFrontierTests.GameTheory.NetworkInfluence
