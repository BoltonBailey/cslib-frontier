/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.NetworkFormation.PairwiseStable
public import CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation.Defs
public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing
public import CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Tree
import CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Hypothesis-Tightness Counterexamples: Social Choice, Network Formation, and Markets (Wave 4)

Kernel-checked necessity counterexamples showing that dropping individual structural hypotheses of
flagship algorithmic game theory theorems (while keeping all remaining hypotheses intact) makes the
conclusions strictly false:

1. **Ordinal single-peaked social choice on metric graphs
   (`CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Tree`):**
   * `isGroupStrategyProof_of_isStrategyProof_of_surjective`: drop `hf_sp`
     (`treeSP_isGroupStrategyProof_drop_strategyProof`), drop `hf_onto`
     (`treeSP_isGroupStrategyProof_drop_surjective`).
   * `Rule.isParetoOptimal_iff_no_branch_all_peaks`: drop `W.graph.IsTree`
     (`treeSP_isParetoOptimal_iff_no_branch_drop_isTree`).
   * `Rule.isParetoOptimal_iff_isStrongParetoOptimal`: drop `W.graph.IsTree`
     (`treeSP_isParetoOptimal_iff_isStrongPO_drop_isTree`).
   (Note: `CslibFrontierTests/GameTheory/SinglePeaked.lean` covers the 1D interval Lemma 10.1
   separation and constant/dictatorship rules on `unitStar`, but does not test
   `isGroupStrategyProof_of_isStrategyProof_of_surjective` or non-tree metric graphs.)
2. **Bilateral network formation & pairwise stability
   (`CslibFrontier.GameTheory.NetworkFormation.PairwiseStable`):**
   * `IsPairwiseStable.socialCost_le_three_mul_diam_mul`: drop `IsPairwiseStable`
     (`pairwiseStable_socialCost_drop_stable`), drop `G'.Connected`
     (`pairwiseStable_socialCost_drop_connected_target`).
   * `IsPairwiseStable.socialECost_le_six_mul_sqrt_add_three_mul`: drop `G.Connected`
     (`pairwiseStable_socialECost_poa_drop_connected`).
   * `IsPairwiseStable.diam_le_sqrt_four_mul_add_one`: drop `IsPairwiseStable`
     (`pairwiseStable_diam_drop_stable`).
3. **Power-elasticity market-clearing mechanisms
   (`CslibFrontier.GameTheory.ResourceAllocation.MarketClearing`):**
   * `IsSmoothMarketClearing.existsUnique_clearingPrice_fintype` (instantiated at
     `powerElasticityMechanism 1`): drop `0 < C`
     (`marketClearing_existsUnique_drop_capacity_pos`), drop `∀ i, 0 ≤ θ i`
     (`marketClearing_existsUnique_drop_nonneg`), drop `∃ i, θ i ≠ 0`
     (`marketClearing_existsUnique_drop_exists_ne_zero`).
   * `IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le`: drop
     `IsMarketNashEquilibrium` (`marketClearing_welfare_drop_nash`), drop `IsAdmissibleUtility`
     (`marketClearing_welfare_drop_admissible`), drop `0 ≤ G.utility i 0`
     (`marketClearing_welfare_drop_utility_nonneg`), drop `G.IsFeasibleAllocation x`
     (`marketClearing_welfare_drop_feasible`).
   (Failure of `IsRegularMarketClearing` at `c = 1 / 2 < 1` is already witnessed in
   `CslibFrontierTests/GameTheory/KellyMarketClearing.lean`.)
4. **Shapley–Shubik Boolean prediction markets
   (`CslibFrontier.GameTheory.PredictionMarket.BooleanAggregation`):**
   * `eq_condExpect_and_agentBid_of_roundPrice_const`: drop `S ⊆ priorSupport P`
     (`predMarket_aggregates_drop_support`), drop `hconst`
     (`predMarket_aggregates_drop_const`).
   * `convergence_in_n_rounds_of_isWeightedThreshold`: drop `0 < P x`
     (`predMarket_convergence_drop_pos_prior`), drop `n ≤ r`
     (`predMarket_convergence_drop_rounds`).
   (Non-threshold `xor` failure is already witnessed in
   `CslibFrontierTests/GameTheory/BooleanAggregation.lean`.)
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open SimpleGraph SimpleGraph.MetricGraph Cslib.ForMathlib.SimpleGraph.MetricGraph
open Cslib.GameTheory
open Cslib.GameTheory.BilateralLocalConnection
open Cslib.GameTheory.LocalConnection
open Cslib.GameTheory.PredictionMarket
open Cslib.GameTheory.SocialChoice.SinglePeaked
open Cslib.GameTheory.SocialChoice.SinglePeaked.Tree
open scoped ENNReal unitInterval

/-! ### 1. Ordinal Single-Peaked Social Choice on Metric Graphs (`SinglePeaked.Tree`) -/

private noncomputable def unitEdgeW : WeightedGraph (Fin 2) where
  graph := ⊤
  connected := connected_top
  weight _ := 1
  weight_pos _ _ _ := one_pos

private theorem unitEdgeW_isTree : unitEdgeW.graph.IsTree := by
  refine ⟨connected_top, fun v c hc => ?_⟩
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hsub : c.support.tail.length ≤ Fintype.card (Fin 2) := hnd.length_le_card
  have htl : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]
    omega
  rw [Fintype.card_fin] at hsub
  omega

private def unitEdgeDart : unitEdgeW.graph.Dart :=
  ⟨(0, 1), show (0 : Fin 2) ≠ 1 by decide⟩

private noncomputable def unitEdgeMid : MetricGraph unitEdgeW :=
  edgePoint unitEdgeDart ⟨1 / 2, by norm_num, by norm_num⟩

private theorem unitEdge_dist_v0_v1 :
    dist (vertex (0 : Fin 2) : MetricGraph unitEdgeW) (vertex (1 : Fin 2)) = 1 := by
  rw [dist_vertex, vertexDist_adj unitEdgeW_isTree (show (0 : Fin 2) ≠ 1 by decide)]
  change (ENNReal.ofReal 1).toReal = 1
  simp only [ENNReal.ofReal_one, ENNReal.toReal_one]

private theorem unitEdge_dist_v0_mid :
    dist (vertex (0 : Fin 2) : MetricGraph unitEdgeW) unitEdgeMid = 1 / 2 := by
  dsimp only [unitEdgeMid]
  rw [dist_vertex_edgePoint]
  change min ((unitEdgeW.graph.vertexDist unitEdgeW.weight 0 0).toReal + (1 / 2 : ℝ) * 1)
    ((unitEdgeW.graph.vertexDist unitEdgeW.weight 0 1).toReal + (1 - (1 / 2 : ℝ)) * 1) = 1 / 2
  rw [← dist_vertex, ← dist_vertex, _root_.dist_self, unitEdge_dist_v0_v1]
  norm_num

private theorem unitEdge_dist_v1_mid :
    dist (vertex (1 : Fin 2) : MetricGraph unitEdgeW) unitEdgeMid = 1 / 2 := by
  dsimp only [unitEdgeMid]
  rw [dist_vertex_edgePoint]
  change min ((unitEdgeW.graph.vertexDist unitEdgeW.weight 1 0).toReal + (1 / 2 : ℝ) * 1)
    ((unitEdgeW.graph.vertexDist unitEdgeW.weight 1 1).toReal + (1 - (1 / 2 : ℝ)) * 1) = 1 / 2
  rw [← dist_vertex, ← dist_vertex, _root_.dist_self,
    _root_.dist_comm (vertex (1 : Fin 2)) (vertex (0 : Fin 2)), unitEdge_dist_v0_v1]
  norm_num

/-- Necessity of `hf_sp : f.IsStrategyProof` in
`isGroupStrategyProof_of_isStrategyProof_of_surjective`:
on the unit-segment tree `unitEdgeW`, the 2-agent rule returning the common peak on unanimous
profiles and `vertex 0` otherwise is surjective, yet fails both strategy-proofness and group
strategy-proofness. -/
theorem treeSP_isGroupStrategyProof_drop_strategyProof :
    ∃ (W : WeightedGraph (Fin 2)) (f : Tree.Rule W (Fin 2)),
      W.graph.IsTree ∧
      Function.Surjective f ∧
      ¬ f.IsStrategyProof ∧
      ¬ f.IsGroupStrategyProof := by
  classical
  let f : Tree.Rule unitEdgeW (Fin 2) := fun P =>
    if (P 0).peak = (P 1).peak then (P 0).peak else vertex (0 : Fin 2)
  have honto : Function.Surjective f := fun x =>
    ⟨fun _ => Preference.symmetric x, by
      dsimp only [f]
      rw [Preference.symmetric_peak]
      exact ite_eq_left rfl⟩
  have hnotGSP : ¬ f.IsGroupStrategyProof := by
    intro hgsp
    let P : Tree.Profile unitEdgeW (Fin 2) :=
      ![Preference.symmetric unitEdgeMid, Preference.symmetric (vertex (1 : Fin 2))]
    let Q : Tree.Profile unitEdgeW (Fin 2) :=
      fun _ => Preference.symmetric unitEdgeMid
    have hne_pk : (P 0).peak ≠ (P 1).peak := by
      intro heq
      have hmid : unitEdgeMid = vertex (1 : Fin 2) := by
        simpa only [P, Matrix.cons_val_zero, Matrix.cons_val_one,
          Preference.symmetric_peak] using heq
      have hd := unitEdge_dist_v1_mid
      rw [hmid, _root_.dist_self] at hd
      norm_num at hd
    have hfP : f P = vertex (0 : Fin 2) := by
      dsimp only [f]
      exact ite_eq_right hne_pk
    have hfQ : f Q = unitEdgeMid := by
      dsimp only [f]
      rw [Preference.symmetric_peak]
      exact ite_eq_left rfl
    have hpref0 : (P 0).Prefers (f Q) (f P) := by
      rw [hfQ, hfP]
      change (Preference.symmetric unitEdgeMid).Prefers unitEdgeMid (vertex (0 : Fin 2))
      rw [Preference.symmetric_prefers_iff, _root_.dist_self, unitEdge_dist_v0_mid]
      norm_num
    have hpref1 : (P 1).Prefers (f Q) (f P) := by
      rw [hfQ, hfP]
      change (Preference.symmetric (vertex (1 : Fin 2))).Prefers unitEdgeMid (vertex (0 : Fin 2))
      rw [Preference.symmetric_prefers_iff, _root_.dist_comm unitEdgeMid,
        _root_.dist_comm (vertex (0 : Fin 2)), unitEdge_dist_v1_mid,
        _root_.dist_comm (vertex (1 : Fin 2)), unitEdge_dist_v0_v1]
      norm_num
    refine hgsp P Q (Finset.univ : Finset (Fin 2))
      (fun _ hi => absurd (Finset.mem_univ _) hi) ⟨fun i _ => ?_, (0 : Fin 2),
      Finset.mem_univ (0 : Fin 2), hpref0⟩
    fin_cases i
    · exact (P 0).atLeast_of_prefers hpref0
    · exact (P 1).atLeast_of_prefers hpref1
  exact ⟨unitEdgeW, f, unitEdgeW_isTree, honto, fun hsp =>
    hnotGSP (isGroupStrategyProof_of_isStrategyProof_of_surjective unitEdgeW_isTree hsp honto),
    hnotGSP⟩

/-- Unanimity rule over `{vertex 0, vertex 1}` on `unitEdgeW`: selects `vertex 1` iff both agents
strictly prefer it over `vertex 0`. -/
private noncomputable def twoOptRule : Tree.Rule unitEdgeW (Fin 2) := fun P =>
  open scoped Classical in
  if (P 0).Prefers (vertex (1 : Fin 2)) (vertex (0 : Fin 2)) ∧
      (P 1).Prefers (vertex (1 : Fin 2)) (vertex (0 : Fin 2)) then
    vertex (1 : Fin 2)
  else vertex (0 : Fin 2)

private theorem twoOptRule_isStrategyProof : twoOptRule.IsStrategyProof := by
  classical
  intro P Q i hPQ
  dsimp only [twoOptRule]
  split_ifs with hP hQ hQ
  · exact (P i).refl _
  · fin_cases i
    · exact (P 0).atLeast_of_prefers hP.1
    · exact (P 1).atLeast_of_prefers hP.2
  · fin_cases i
    · exact Classical.not_not.mp fun h0 => hP ⟨h0, hPQ 1 (by decide) ▸ hQ.2⟩
    · exact Classical.not_not.mp fun h1 => hP ⟨hPQ 0 (by decide) ▸ hQ.1, h1⟩
  · exact (P i).refl _

/-- Necessity of `hf_onto : Function.Surjective f` in
`isGroupStrategyProof_of_isStrategyProof_of_surjective`: on the unit-segment tree `unitEdgeW`,
the 2-option rule choosing `vertex 1` iff both agents strictly prefer `vertex 1` over `vertex 0` is
strategy-proof, yet fails strong group strategy-proofness when agent `0` is indifferent at the
midpoint and agent `1` has peak `vertex 1`. -/
theorem treeSP_isGroupStrategyProof_drop_surjective :
    ∃ (W : WeightedGraph (Fin 2)) (f : Tree.Rule W (Fin 2)),
      W.graph.IsTree ∧
      f.IsStrategyProof ∧
      ¬ Function.Surjective f ∧
      ¬ f.IsGroupStrategyProof := by
  classical
  let v0 : MetricGraph unitEdgeW := vertex (0 : Fin 2)
  let v1 : MetricGraph unitEdgeW := vertex (1 : Fin 2)
  have hnotOnto : ¬ Function.Surjective twoOptRule := fun hs => by
    obtain ⟨P, hP⟩ := hs unitEdgeMid
    dsimp only [twoOptRule] at hP
    split_ifs at hP
    · have hd := unitEdge_dist_v1_mid
      rw [← hP, _root_.dist_self] at hd
      norm_num at hd
    · have hd := unitEdge_dist_v0_mid
      rw [← hP, _root_.dist_self] at hd
      norm_num at hd
  have hnotGSP : ¬ twoOptRule.IsGroupStrategyProof := fun hgsp => by
    let P : Tree.Profile unitEdgeW (Fin 2) :=
      ![Preference.symmetric unitEdgeMid, Preference.symmetric v1]
    let Q : Tree.Profile unitEdgeW (Fin 2) := fun _ => Preference.symmetric v1
    have h0_not : ¬ (P 0).Prefers v1 v0 := by
      rw [show P 0 = Preference.symmetric unitEdgeMid from rfl,
        Preference.symmetric_prefers_iff, unitEdge_dist_v0_mid, unitEdge_dist_v1_mid]
      exact lt_irrefl _
    have h0_le : (P 0).AtLeast v1 v0 := by
      rw [show P 0 = Preference.symmetric unitEdgeMid from rfl,
        Preference.symmetric_atLeast_iff, unitEdge_dist_v0_mid, unitEdge_dist_v1_mid]
    have h1_pref : (P 1).Prefers v1 v0 := by
      rw [show P 1 = Preference.symmetric v1 from rfl,
        Preference.symmetric_prefers_iff, _root_.dist_self, unitEdge_dist_v0_v1]
      exact zero_lt_one
    have hfP : twoOptRule P = v0 := ite_eq_right (fun h => h0_not h.1)
    have hfQ : twoOptRule Q = v1 := ite_eq_left ⟨h1_pref, h1_pref⟩
    refine hgsp P Q (Finset.univ : Finset (Fin 2)) (fun _ hi => absurd (Finset.mem_univ _) hi)
      ⟨fun i _ => ?_, (1 : Fin 2), Finset.mem_univ (1 : Fin 2), hfQ ▸ hfP ▸ h1_pref⟩
    rw [hfQ, hfP]
    fin_cases i
    · exact h0_le
    · exact (P 1).atLeast_of_prefers h1_pref
  exact ⟨unitEdgeW, twoOptRule, unitEdgeW_isTree, twoOptRule_isStrategyProof, hnotOnto, hnotGSP⟩

private noncomputable def unitTriW : WeightedGraph (Fin 3) where
  graph := ⊤
  connected := connected_top
  weight _ := 1
  weight_pos _ _ _ := one_pos

private theorem unitTriW_not_isTree : ¬ unitTriW.graph.IsTree := by
  intro hT
  let c : unitTriW.graph.Walk (0 : Fin 3) 0 :=
    Walk.cons (show (0 : Fin 3) ≠ 1 by decide)
      (Walk.cons (show (1 : Fin 3) ≠ 2 by decide)
        (Walk.cons (show (2 : Fin 3) ≠ 0 by decide) .nil))
  have htr : c.IsTrail := by
    rw [Walk.isTrail_def]
    decide
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    exact ⟨htr, by decide, by decide⟩
  exact hT.isAcyclic c hc

private theorem unitTri_dist_vertices {u v : Fin 3} (huv : u ≠ v) :
    dist (vertex u : MetricGraph unitTriW) (vertex v) = 1 := by
  rw [dist_vertex]
  have hle : vertexDist unitTriW.graph unitTriW.weight u v ≤ ENNReal.ofReal 1 := by
    have hadj : unitTriW.graph.Adj u v := huv
    exact vertexDist_adj_le (w := unitTriW.weight) hadj
  have hge : ENNReal.ofReal 1 ≤ vertexDist unitTriW.graph unitTriW.weight u v := by
    rw [le_vertexDist_iff]
    intro p
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj q =>
      rw [walkLength_cons]
      have hq : 0 ≤ walkLength unitTriW.weight q :=
        walkLength_nonneg (w := unitTriW.weight) (fun _ _ _ => zero_le_one) q
      have hw : unitTriW.weight s(u, w) = 1 := rfl
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [le_antisymm hle hge, ENNReal.ofReal_one, ENNReal.toReal_one]

private def unitTriDart01 : unitTriW.graph.Dart := ⟨(0, 1), show (0 : Fin 3) ≠ 1 by decide⟩

private noncomputable def unitTriMid01 : MetricGraph unitTriW :=
  edgePoint unitTriDart01 ⟨1 / 2, by norm_num, by norm_num⟩

private theorem unitTri_dist_end_mid01 {v : Fin 3} (hv : v = 0 ∨ v = 1) :
    dist (vertex v : MetricGraph unitTriW) unitTriMid01 = 1 / 2 := by
  dsimp only [unitTriMid01]
  rw [dist_vertex_edgePoint]
  rcases hv with rfl | rfl <;>
  · change min ((unitTriW.graph.vertexDist unitTriW.weight _ 0).toReal + (1 / 2 : ℝ) * 1)
      ((unitTriW.graph.vertexDist unitTriW.weight _ 1).toReal + (1 - (1 / 2 : ℝ)) * 1) = 1 / 2
    rw [← dist_vertex, ← dist_vertex, _root_.dist_self, unitTri_dist_vertices (by decide)]
    norm_num

private theorem unitTri_dist_v2_mid01 :
    dist (vertex (2 : Fin 3) : MetricGraph unitTriW) unitTriMid01 = 3 / 2 := by
  dsimp only [unitTriMid01]
  rw [dist_vertex_edgePoint]
  change min ((unitTriW.graph.vertexDist unitTriW.weight 2 0).toReal + (1 / 2 : ℝ) * 1)
    ((unitTriW.graph.vertexDist unitTriW.weight 2 1).toReal + (1 - (1 / 2 : ℝ)) * 1) = 3 / 2
  rw [← dist_vertex, ← dist_vertex, unitTri_dist_vertices (by decide),
    unitTri_dist_vertices (by decide)]
  norm_num

/-- Necessity of `hT : W.graph.IsTree` in `Rule.isParetoOptimal_iff_no_branch_all_peaks`: on the
unit triangle `unitTriW`, a Pareto-optimal rule outputting `mid(0, 1)` when agents have symmetric
peaks `vertex 0` and `vertex 1` puts both peaks in `branch (mid(0, 1)) (vertex 2)`. -/
theorem treeSP_isParetoOptimal_iff_no_branch_drop_isTree :
    ∃ (W : WeightedGraph (Fin 3)) (f : Tree.Rule W (Fin 2)),
      ¬ W.graph.IsTree ∧
      f.IsParetoOptimal ∧
      ∃ (P : Tree.Profile W (Fin 2)) (q : MetricGraph W),
        q ≠ f P ∧ ∀ i, (P i).peak ∈ branch (f P) q := by
  classical
  let P₀ : Tree.Profile unitTriW (Fin 2) :=
    ![Preference.symmetric (vertex (0 : Fin 3)), Preference.symmetric (vertex (1 : Fin 3))]
  let f : Tree.Rule unitTriW (Fin 2) := fun P =>
    if P = P₀ then unitTriMid01 else (P 0).peak
  have hPO : f.IsParetoOptimal := by
    intro P x hpref
    by_cases hP : P = P₀
    · subst hP
      have hfx : f P₀ = unitTriMid01 := ite_eq_left rfl
      have hlt (k : Fin 2) : dist x (vertex k.castSucc : MetricGraph unitTriW) < 1 / 2 := by
        have hpk := hpref k
        rw [hfx] at hpk
        have hd : dist x (vertex k.castSucc : MetricGraph unitTriW) <
            dist unitTriMid01 (vertex k.castSucc) := by
          fin_cases k <;> exact (Preference.symmetric_prefers_iff _ _ _).mp hpk
        rwa [_root_.dist_comm unitTriMid01,
          unitTri_dist_end_mid01 (by fin_cases k <;> decide)] at hd
      have htri := dist_triangle (vertex (0 : Fin 3) : MetricGraph unitTriW) x (vertex (1 : Fin 3))
      rw [unitTri_dist_vertices (by decide), _root_.dist_comm (vertex (0 : Fin 3)) x] at htri
      have h0 : dist x (vertex (0 : Fin 3) : MetricGraph unitTriW) < 1 / 2 := hlt 0
      have h1 : dist x (vertex (1 : Fin 3) : MetricGraph unitTriW) < 1 / 2 := hlt 1
      linarith
    · have hfx : f P = (P 0).peak := ite_eq_right hP
      have h0 := hpref 0
      rw [hfx] at h0
      exact h0 ((P 0).atLeast_peak x)
  refine ⟨unitTriW, f, unitTriW_not_isTree, hPO, P₀, vertex (2 : Fin 3), ?_, ?_⟩
  · intro heq
    have hd := unitTri_dist_v2_mid01
    rw [heq] at hd
    dsimp only [f] at hd
    rw [ite_eq_left rfl, _root_.dist_self] at hd
    norm_num at hd
  · intro i hmem
    have hf0 : f P₀ = unitTriMid01 := ite_eq_left rfl
    rw [hf0, mem_interval_iff] at hmem
    have hpk : (P₀ i).peak = vertex i.castSucc := by
      fin_cases i <;> exact Preference.symmetric_peak _
    change dist (vertex (2 : Fin 3) : MetricGraph unitTriW) unitTriMid01 +
      dist unitTriMid01 (P₀ i).peak = dist (vertex (2 : Fin 3)) (P₀ i).peak at hmem
    rw [hpk, unitTri_dist_v2_mid01, _root_.dist_comm unitTriMid01,
      unitTri_dist_end_mid01 (by fin_cases i <;> decide),
      unitTri_dist_vertices (by fin_cases i <;> decide)] at hmem
    norm_num at hmem

/-- Necessity of `hT : W.graph.IsTree` in `Rule.isParetoOptimal_iff_isStrongParetoOptimal`: on the
unit triangle `unitTriW`, for 3 agents with symmetric peaks `vertex 2`, `mid(0, 1)`, and
`vertex 1`, the outcome `vertex 0` is weakly Pareto-optimal yet strongly Pareto-dominated by
`vertex 1`. -/
theorem treeSP_isParetoOptimal_iff_isStrongPO_drop_isTree :
    ∃ (W : WeightedGraph (Fin 3)) (f : Tree.Rule W (Fin 3)),
      ¬ W.graph.IsTree ∧
      f.IsParetoOptimal ∧
      ¬ f.IsStrongParetoOptimal := by
  classical
  let P₀ : Tree.Profile unitTriW (Fin 3) :=
    ![Preference.symmetric (vertex (2 : Fin 3)),
      Preference.symmetric unitTriMid01,
      Preference.symmetric (vertex (1 : Fin 3))]
  let f : Tree.Rule unitTriW (Fin 3) := fun P =>
    if P = P₀ then vertex (0 : Fin 3) else (P 0).peak
  have hPO : f.IsParetoOptimal := by
    intro P x hpref
    by_cases hP : P = P₀
    · subst hP
      have hfx : f P₀ = vertex (0 : Fin 3) := ite_eq_left rfl
      have h0 : dist x (vertex (2 : Fin 3)) <
          dist (vertex (0 : Fin 3) : MetricGraph unitTriW) (vertex (2 : Fin 3)) := by
        have hp0 := hpref 0
        rw [hfx] at hp0
        exact (Preference.symmetric_prefers_iff _ _ _).mp hp0
      have h1 : dist x unitTriMid01 < dist (vertex (0 : Fin 3)) unitTriMid01 := by
        have hp1 := hpref 1
        rw [hfx] at hp1
        exact (Preference.symmetric_prefers_iff _ _ _).mp hp1
      rw [unitTri_dist_vertices (by decide)] at h0
      rw [unitTri_dist_end_mid01 (Or.inl rfl)] at h1
      have htri := dist_triangle (vertex (2 : Fin 3) : MetricGraph unitTriW) x unitTriMid01
      rw [unitTri_dist_v2_mid01, _root_.dist_comm (vertex (2 : Fin 3)) x] at htri
      linarith
    · have hfx : f P = (P 0).peak := ite_eq_right hP
      have h0 := hpref 0
      rw [hfx] at h0
      exact h0 ((P 0).atLeast_peak x)
  have hnotSPO : ¬ f.IsStrongParetoOptimal := by
    intro hSPO
    have hf0 : f P₀ = vertex (0 : Fin 3) := ite_eq_left rfl
    refine hSPO P₀ (vertex (1 : Fin 3)) ⟨fun i => ?_, (2 : Fin 3), ?_⟩
    · rw [hf0]
      fin_cases i
      · exact (Preference.symmetric_atLeast_iff _ _ _).mpr <| by
          rw [unitTri_dist_vertices (by decide), unitTri_dist_vertices (by decide)]
      · exact (Preference.symmetric_atLeast_iff _ _ _).mpr <| by
          rw [unitTri_dist_end_mid01 (Or.inr rfl), unitTri_dist_end_mid01 (Or.inl rfl)]
      · exact (Preference.symmetric_atLeast_iff _ _ _).mpr <| by
          rw [_root_.dist_self, unitTri_dist_vertices (by decide)]
          exact zero_le_one
    · rw [hf0]
      exact (Preference.symmetric_prefers_iff _ _ _).mpr <| by
        rw [_root_.dist_self, unitTri_dist_vertices (by decide)]
        exact zero_lt_one
  exact ⟨unitTriW, f, unitTriW_not_isTree, hPO, hnotSPO⟩

/-! ### 2. Bilateral Network Formation & Pairwise Stability (`PairwiseStable`) -/

/-- Necessity of `hs : IsPairwiseStable α G` in `IsPairwiseStable.socialCost_le_three_mul_diam_mul`:
on `Fin 7` with `α = 100`, the connected complete graph `⊤` (`diam = 1`, social cost `4242`)
exceeds `3 * 1 * 1272 = 3816` relative to `starGraph 0` and is not pairwise stable. -/
theorem pairwiseStable_socialCost_drop_stable :
    ∃ (α : ℝ) (G G' : SimpleGraph (Fin 7)),
      0 ≤ α ∧ G.Connected ∧ G'.Connected ∧
      ¬ IsPairwiseStable α G ∧
      ¬ (BilateralLocalConnection.socialCost α G ≤
        3 * (G.diam : ℝ) * BilateralLocalConnection.socialCost α G') := by
  have hdiam : (⊤ : SimpleGraph (Fin 7)).diam = 1 := by
    have hle : (⊤ : SimpleGraph (Fin 7)).ediam ≤ 1 := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      by_cases huv : u = v
      · subst huv
        simp only [SimpleGraph.edist_self, zero_le]
      · have hadj : (⊤ : SimpleGraph (Fin 7)).Adj u v := huv
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
    have hge : (1 : ENat) ≤ (⊤ : SimpleGraph (Fin 7)).ediam := by
      have hadj : (⊤ : SimpleGraph (Fin 7)).Adj (0 : Fin 7) 1 := by decide
      rw [← SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      exact SimpleGraph.edist_le_ediam
    have heq : (⊤ : SimpleGraph (Fin 7)).ediam = 1 := le_antisymm hle hge
    simp only [SimpleGraph.diam, heq, ENat.toNat_one]
  have hsc_top :
      BilateralLocalConnection.socialCost (100 : ℝ) (⊤ : SimpleGraph (Fin 7)) = 4242 := by
    rw [socialCost_eq_networkCost, networkCost_top, Fintype.card_fin,
      show Nat.choose 7 2 = 21 by decide]
    norm_num
  have hsc_star : BilateralLocalConnection.socialCost (100 : ℝ) (starGraph (0 : Fin 7)) = 1272 := by
    rw [socialCost_eq_networkCost, networkCost_starGraph, Fintype.card_fin]
    norm_num
  have hfail : ¬ (BilateralLocalConnection.socialCost (100 : ℝ) (⊤ : SimpleGraph (Fin 7)) ≤
      3 * (((⊤ : SimpleGraph (Fin 7)).diam : ℕ) : ℝ) *
        BilateralLocalConnection.socialCost (100 : ℝ) (starGraph (0 : Fin 7))) := by
    rw [hdiam, hsc_top, hsc_star]
    norm_num
  exact ⟨100, ⊤, starGraph 0, by norm_num, connected_top, connected_starGraph 0,
    fun hs => hfail (hs.socialCost_le_three_mul_diam_mul (by norm_num) connected_top
      (connected_starGraph 0)), hfail⟩

/-- Necessity of `hc' : G'.Connected` in `IsPairwiseStable.socialCost_le_three_mul_diam_mul`:
for `G = ⊤` on `Fin 2` (`α = 1`, connected and pairwise stable), comparing against disconnected
`G' = ⊥` yields `socialCost 1 ⊥ = 0 < 4 = socialCost 1 ⊤`. -/
theorem pairwiseStable_socialCost_drop_connected_target :
    ∃ (α : ℝ) (G G' : SimpleGraph (Fin 2)),
      0 ≤ α ∧ G.Connected ∧ IsPairwiseStable α G ∧
      ¬ G'.Connected ∧
      ¬ (BilateralLocalConnection.socialCost α G ≤
        3 * (G.diam : ℝ) * BilateralLocalConnection.socialCost α G') := by
  have hbot_not : ¬ (⊥ : SimpleGraph (Fin 2)).Connected := fun hc => by
    obtain ⟨w⟩ := hc (0 : Fin 2) 1
    cases w with
    | cons hadj _ => exact hadj
  have hsc_bot : BilateralLocalConnection.socialCost (1 : ℝ) (⊥ : SimpleGraph (Fin 2)) = 0 := by
    have hdeg : ∀ u : Fin 2, ((⊥ : SimpleGraph (Fin 2)).neighborSet u).ncard = 0 := fun u => by
      have hempty : (⊥ : SimpleGraph (Fin 2)).neighborSet u = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr
        fun _ h => h
      rw [hempty, Set.ncard_empty]
    have hdist : ∀ u v : Fin 2, (⊥ : SimpleGraph (Fin 2)).dist u v = 0 := fun u v => by
      by_cases huv : u = v
      · subst huv
        exact SimpleGraph.dist_self
      · refine SimpleGraph.dist_eq_zero_of_not_reachable fun hr => ?_
        obtain ⟨w⟩ := hr
        cases w with
        | nil => exact huv rfl
        | cons hadj _ => exact hadj
    simp only [BilateralLocalConnection.socialCost_def, BilateralLocalConnection.playerCost_def,
      hdeg, hdist, Nat.cast_zero, mul_zero, zero_add, Finset.sum_const_zero]
  have hsc_top : BilateralLocalConnection.socialCost (1 : ℝ) (⊤ : SimpleGraph (Fin 2)) = 4 := by
    rw [socialCost_eq_networkCost, networkCost_top, Fintype.card_fin,
      show Nat.choose 2 2 = 1 by decide]
    norm_num
  refine ⟨1, ⊤, ⊥, zero_le_one, connected_top, isPairwiseStable_top zero_le_one le_rfl,
    hbot_not, ?_⟩
  rw [hsc_top, hsc_bot, mul_zero]
  norm_num

/-- Necessity of `hc : G.Connected` in `IsPairwiseStable.socialECost_le_six_mul_sqrt_add_three_mul`:
on `Fin 3`, the empty graph `⊥` is vacuously pairwise stable (`isPairwiseStable_bot_of_three_le`)
yet has infinite extended social cost `⊤`, exceeding
`ENNReal.ofReal (6√1 + 3) * socialECost 1 ⊤`. -/
theorem pairwiseStable_socialECost_poa_drop_connected :
    ∃ (α : ℝ) (G G' : SimpleGraph (Fin 3)),
      0 ≤ α ∧ IsPairwiseStable α G ∧ ¬ G.Connected ∧
      ¬ (BilateralLocalConnection.socialECost α G ≤
        ENNReal.ofReal (6 * Real.sqrt α + 3) * BilateralLocalConnection.socialECost α G') := by
  have hbot_not : ¬ (⊥ : SimpleGraph (Fin 3)).Connected := fun hc => by
    obtain ⟨w⟩ := hc (0 : Fin 3) 1
    cases w with
    | cons hadj _ => exact hadj
  refine ⟨1, ⊥, ⊤, zero_le_one, isPairwiseStable_bot_of_three_le 1 (by decide), hbot_not, ?_⟩
  rw [socialECost_eq_networkECost 1 (⊥ : SimpleGraph (Fin 3)),
    networkECost_eq_top_iff.mpr hbot_not,
    socialECost_eq_networkECost 1 (⊤ : SimpleGraph (Fin 3)),
    networkECost_eq_ofReal_of_connected (by norm_num) connected_top]
  exact not_le_of_gt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))

/-- Necessity of `hs : IsPairwiseStable α G` in `IsPairwiseStable.diam_le_sqrt_four_mul_add_one`:
at `α = 0`, `pathGraph 4` is connected with diameter `3 > √(4 * 0 + 1) = 1`. -/
theorem pairwiseStable_diam_drop_stable :
    ∃ (α : ℝ) (G : SimpleGraph (Fin 4)),
      0 ≤ α ∧ G.Connected ∧ ¬ IsPairwiseStable α G ∧
      ¬ ((G.diam : ℝ) ≤ Real.sqrt (4 * α + 1)) := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hwalk_lb : ∀ {u v : Fin 4} (p : (pathGraph 4).Walk u v), v.val ≤ u.val + p.length := by
    intro u v p
    induction p with
    | nil => exact Nat.le_refl _
    | @cons a b c hab _ ih =>
      rw [pathGraph_adj] at hab
      rw [Walk.length_cons]
      omega
  have hed_ge : (3 : ENat) ≤ (pathGraph 4).edist (0 : Fin 4) 3 := by
    rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
    rintro _ ⟨p, rfl⟩
    have hp : (3 : ℕ) ≤ p.length := by
      have h : (3 : ℕ) ≤ 0 + p.length := hwalk_lb p
      omega
    dsimp only
    exact_mod_cast hp
  have hdiam_ne : (pathGraph 4).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  have hge3 : 3 ≤ (pathGraph 4).diam := by
    have hle : (3 : ENat) ≤ (pathGraph 4).ediam := hed_ge.trans SimpleGraph.edist_le_ediam
    exact ENat.toNat_le_toNat hle hdiam_ne
  have hfail : ¬ (((pathGraph 4).diam : ℝ) ≤ Real.sqrt (4 * (0 : ℝ) + 1)) := by
    have h3 : (3 : ℝ) ≤ ((pathGraph 4).diam : ℝ) := by exact_mod_cast hge3
    rw [mul_zero, zero_add, Real.sqrt_one]
    linarith
  exact ⟨0, pathGraph 4, le_rfl, hconn,
    fun hs => hfail (hs.diam_le_sqrt_four_mul_add_one le_rfl hconn), hfail⟩

/-! ### 3. Power-Elasticity Market-Clearing Mechanisms (`MarketClearing`) -/

/-- Necessity of `hC : 0 < C` in `IsSmoothMarketClearing.existsUnique_clearingPrice_fintype` (for
`powerElasticityMechanism 1`): with `C = -1` and `θ = ![1, 1]`, no positive clearing price
exists. -/
theorem marketClearing_existsUnique_drop_capacity_pos :
    ∃ (D : ℝ → ℝ → ℝ) (C : ℝ) (θ : Fin 2 → ℝ),
      IsSmoothMarketClearing D ∧ 2 ≤ Fintype.card (Fin 2) ∧ (∀ i, 0 ≤ θ i) ∧ (∃ i, θ i ≠ 0) ∧
      ¬ (0 < C) ∧
      ¬ (∃! p, 0 < p ∧ ∑ i, D p (θ i) = C) := by
  refine ⟨powerElasticityMechanism 1, -1, ![1, 1],
    isSmoothMarketClearing_powerElasticity zero_lt_one, by decide,
    fun i => by fin_cases i <;> norm_num, ⟨0, by norm_num⟩, by norm_num, ?_⟩
  rintro ⟨p, ⟨hp, hsum⟩, _⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    powerElasticityMechanism_apply, one_mul, div_one, Real.rpow_neg_one] at hsum
  have hpos : 0 < p⁻¹ + p⁻¹ := add_pos (inv_pos.mpr hp) (inv_pos.mpr hp)
  linarith

/-- Necessity of `hθ : ∀ i, 0 ≤ θ i` in `IsSmoothMarketClearing.existsUnique_clearingPrice_fintype`
(for `powerElasticityMechanism 1`): with `C = 1` and `θ = ![1, -2]` (`∑ θ = -1`), no positive
clearing price exists. -/
theorem marketClearing_existsUnique_drop_nonneg :
    ∃ (D : ℝ → ℝ → ℝ) (C : ℝ) (θ : Fin 2 → ℝ),
      IsSmoothMarketClearing D ∧ 2 ≤ Fintype.card (Fin 2) ∧ 0 < C ∧ (∃ i, θ i ≠ 0) ∧
      ¬ (∀ i, 0 ≤ θ i) ∧
      ¬ (∃! p, 0 < p ∧ ∑ i, D p (θ i) = C) := by
  refine ⟨powerElasticityMechanism 1, 1, ![1, -2],
    isSmoothMarketClearing_powerElasticity zero_lt_one, by decide, zero_lt_one,
    ⟨0, by norm_num⟩, ?_, ?_⟩
  · intro h
    have h1 := h 1
    norm_num at h1
  · rintro ⟨p, ⟨hp, hsum⟩, _⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      powerElasticityMechanism_apply, div_one, Real.rpow_neg_one] at hsum
    have hpos : 0 < p⁻¹ := inv_pos.mpr hp
    linarith

/-- Necessity of `hne : ∃ i, θ i ≠ 0` in
`IsSmoothMarketClearing.existsUnique_clearingPrice_fintype`: with `C = 1` and `θ = ![0, 0]`, total
demand is `0 ≠ 1` at every positive price `p`. -/
theorem marketClearing_existsUnique_drop_exists_ne_zero :
    ∃ (D : ℝ → ℝ → ℝ) (C : ℝ) (θ : Fin 2 → ℝ),
      IsSmoothMarketClearing D ∧ 2 ≤ Fintype.card (Fin 2) ∧ 0 < C ∧ (∀ i, 0 ≤ θ i) ∧
      ¬ (∃ i, θ i ≠ 0) ∧
      ¬ (∃! p, 0 < p ∧ ∑ i, D p (θ i) = C) := by
  refine ⟨powerElasticityMechanism 1, 1, ![0, 0],
    isSmoothMarketClearing_powerElasticity zero_lt_one, by decide, zero_lt_one,
    fun i => by fin_cases i <;> norm_num, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> norm_num at hi
  · rintro ⟨p, ⟨_, hsum⟩, _⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      powerElasticityMechanism_apply, zero_mul, add_zero] at hsum
    norm_num at hsum

private theorem elasticityEfficiencyBound_two_gt_half :
    (1 / 2 : ℝ) < elasticityEfficiencyBound 2 := by
  rw [elasticityEfficiencyBound_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < (Real.sqrt 2 + 1) ^ 2 := by positivity
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Necessity of `hne : IsMarketNashEquilibrium` in
`IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le`: at `c = 2`, a non-equilibrium
profile `![1, 0]` allocates all capacity to the low-value user (`welfare = 1`), far below
`G(2) * 10 > 5`. -/
theorem marketClearing_welfare_drop_nash :
    ∃ (c : ℝ) (G : KellyGame (Fin 2)) (θ x : Fin 2 → ℝ),
      1 ≤ c ∧ 2 ≤ Fintype.card (Fin 2) ∧ 0 < G.capacity ∧
      (∀ i, IsAdmissibleUtility (G.utility i)) ∧
      (∀ i, 0 ≤ G.utility i 0) ∧
      G.IsFeasibleAllocation x ∧
      ¬ IsMarketNashEquilibrium (powerElasticityMechanism c) G θ ∧
      ¬ (elasticityEfficiencyBound c * G.welfare x ≤
        G.welfare (marketAllocation (powerElasticityMechanism c) G.capacity θ)) := by
  let G : KellyGame (Fin 2) := ⟨1, ![fun y => 1 * y, fun y => 10 * y]⟩
  let θ : Fin 2 → ℝ := ![1, 0]
  let x : Fin 2 → ℝ := ![0, 1]
  have hU : ∀ i : Fin 2, IsAdmissibleUtility (G.utility i) := fun i => by
    fin_cases i
    · exact KellyGame.isAdmissibleUtility_linear zero_lt_one
    · exact KellyGame.isAdmissibleUtility_linear (by norm_num)
  have hU0 : ∀ i : Fin 2, 0 ≤ G.utility i 0 := fun i => by
    fin_cases i <;> simp [G]
  have hx : G.IsFeasibleAllocation x :=
    ⟨fun i => by fin_cases i <;> norm_num [x], by simp [G, x, Fin.sum_univ_two]⟩
  have hcp : clearingPrice (powerElasticityMechanism 2) 1 θ = 1 := by
    rw [clearingPrice_powerElasticity (by norm_num) (by decide) zero_lt_one
      (fun i => by fin_cases i <;> norm_num [θ]) ⟨0, by norm_num [θ]⟩]
    simp [θ, Fin.sum_univ_two]
  have hfail : ¬ (elasticityEfficiencyBound 2 * G.welfare x ≤
      G.welfare (marketAllocation (powerElasticityMechanism 2) G.capacity θ)) := by
    have hwx : G.welfare x = 10 := by
      simp [KellyGame.welfare, G, x, Fin.sum_univ_two]
    have hwd : G.welfare (marketAllocation (powerElasticityMechanism 2) G.capacity θ) = 1 := by
      simp [KellyGame.welfare, marketAllocation_apply, G, hcp, θ, Fin.sum_univ_two]
    rw [hwx, hwd]
    linarith [elasticityEfficiencyBound_two_gt_half]
  exact ⟨2, G, θ, x, by norm_num, by decide, zero_lt_one, hU, hU0, hx,
    fun hne => hfail (hne.elasticityEfficiencyBound_mul_welfare_le (by norm_num) (by decide)
      zero_lt_one hU hU0 hx), hfail⟩

private theorem kelly_linear_br_le {t : ℝ} (ht : 0 ≤ t) :
    t / (t + 1 / 4) - t ≤ (1 / 4 : ℝ) / (1 / 2) - 1 / 4 := by
  have hden : 0 < t + 1 / 4 := by linarith
  have hdiff : ((1 / 4 : ℝ) / (1 / 2) - 1 / 4) - (t / (t + 1 / 4) - t) =
      (t - 1 / 4) ^ 2 / (t + 1 / 4) := by
    field_simp [hden.ne']
    ring
  have hnn : 0 ≤ (t - 1 / 4) ^ 2 / (t + 1 / 4) := div_nonneg (sq_nonneg _) hden.le
  linarith

private theorem kelly_quad_br_le {t : ℝ} (ht : 0 ≤ t) :
    2 * (t / (t + 1 / 2)) ^ 2 - t ≤ 2 * ((0 : ℝ) / (1 / 2)) ^ 2 - 0 := by
  have hden : 0 < t + 1 / 2 := by linarith
  have hdiff : (2 * ((0 : ℝ) / (1 / 2)) ^ 2 - 0) - (2 * (t / (t + 1 / 2)) ^ 2 - t) =
      t * (t - 1 / 2) ^ 2 / (t + 1 / 2) ^ 2 := by
    field_simp [hden.ne']
    ring
  have hnn : 0 ≤ t * (t - 1 / 2) ^ 2 / (t + 1 / 2) ^ 2 :=
    div_nonneg (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _)
  linarith

private theorem kelly_unitCap_payoff_eq (G : KellyGame (Fin 3)) (hC : G.capacity = 1)
    (ψ : Fin 3 → ℝ) (hψ0 : ∀ j, 0 ≤ ψ j) (hψne : ∃ j, ψ j ≠ 0) (i : Fin 3) :
    marketAllocation (powerElasticityMechanism 1) 1 ψ i = ψ i / ∑ j, ψ j ∧
      marketPayoff (powerElasticityMechanism 1) G ψ i = G.utility i (ψ i / ∑ j, ψ j) - ψ i := by
  have hsum_pos : 0 < ∑ j, ψ j :=
    let ⟨j, hj⟩ := hψne
    Finset.sum_pos' (fun k _ => hψ0 k) ⟨j, Finset.mem_univ j, (hψ0 j).lt_of_ne' hj⟩
  have hcp : clearingPrice (powerElasticityMechanism 1) 1 ψ = ∑ j, ψ j := by
    rw [clearingPrice_powerElasticity zero_lt_one (by decide) zero_lt_one hψ0 hψne, div_one,
      Real.rpow_one]
  have ha : marketAllocation (powerElasticityMechanism 1) 1 ψ i = ψ i / ∑ j, ψ j := by
    rw [marketAllocation_apply, hcp, powerElasticityMechanism_apply, show (-1 : ℝ) / 1 = -1 by ring,
      Real.rpow_neg_one, div_eq_mul_inv]
  refine ⟨ha, ?_⟩
  rw [marketPayoff_apply, hC, ha, hcp, mul_div_cancel₀ _ hsum_pos.ne']

private def kellyConvexGame : KellyGame (Fin 3) :=
  ⟨1, ![fun y => y, fun y => y, fun y => 2 * y ^ 2]⟩

private theorem kellyConvexGame_nash :
    IsMarketNashEquilibrium (powerElasticityMechanism 1) kellyConvexGame ![1 / 4, 1 / 4, 0] := by
  let θ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 0]
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => by fin_cases j <;> norm_num [θ]
  have hθne : ∃ j, θ j ≠ 0 := ⟨0, by norm_num [θ]⟩
  have hsum_0 : ∑ j : Fin 3, θ j = 1 / 2 := by
    simp only [Fin.sum_univ_three, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨hθ0, hθne, fun i t ht hnz => ?_⟩
  have hupd0 : ∀ j, 0 ≤ Function.update θ i t j := fun j => by
    by_cases hji : j = i
    · subst hji
      simpa only [Function.update_self] using ht
    · rw [Function.update_of_ne hji]
      exact hθ0 j
  rw [(kelly_unitCap_payoff_eq kellyConvexGame rfl _ hupd0 hnz i).2,
    (kelly_unitCap_payoff_eq kellyConvexGame rfl _ hθ0 hθne i).2, Function.update_self, hsum_0]
  fin_cases i
  · have hsum_u : ∑ j : Fin 3, Function.update θ (0 : Fin 3) t j = t + 1 / 4 := by
      simp only [Fin.sum_univ_three, θ, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0), Matrix.cons_val_one, Matrix.cons_val]
      ring
    change t / (∑ j : Fin 3, Function.update θ (0 : Fin 3) t j) - t ≤ (1 / 4) / (1 / 2) - 1 / 4
    rw [hsum_u]
    exact kelly_linear_br_le ht
  · have hsum_u : ∑ j : Fin 3, Function.update θ (1 : Fin 3) t j = t + 1 / 4 := by
      simp only [Fin.sum_univ_three, θ, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), Matrix.cons_val_zero, Matrix.cons_val]
      ring
    change t / (∑ j : Fin 3, Function.update θ (1 : Fin 3) t j) - t ≤ (1 / 4) / (1 / 2) - 1 / 4
    rw [hsum_u]
    exact kelly_linear_br_le ht
  · have hsum_u : ∑ j : Fin 3, Function.update θ (2 : Fin 3) t j = t + 1 / 2 := by
      simp only [Fin.sum_univ_three, θ, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    change 2 * (t / (∑ j : Fin 3, Function.update θ (2 : Fin 3) t j)) ^ 2 - t ≤
      2 * (0 / (1 / 2)) ^ 2 - 0
    rw [hsum_u]
    exact kelly_quad_br_le ht

/-- Necessity of `hU : ∀ i, IsAdmissibleUtility (G.utility i)` in
`IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le`: on `Fin 3` at `c = 1`, giving
player `2` convex utility `2 * x ^ 2` admits the Nash equilibrium `![1 / 4, 1 / 4, 0]` (welfare
`1`), strictly below `G(1) * 2 = 3 / 2` achieved at `![0, 0, 1]`. -/
theorem marketClearing_welfare_drop_admissible :
    ∃ (c : ℝ) (G : KellyGame (Fin 3)) (θ x : Fin 3 → ℝ),
      1 ≤ c ∧ 2 ≤ Fintype.card (Fin 3) ∧ 0 < G.capacity ∧
      IsMarketNashEquilibrium (powerElasticityMechanism c) G θ ∧
      (∀ i, 0 ≤ G.utility i 0) ∧
      G.IsFeasibleAllocation x ∧
      ¬ (∀ i, IsAdmissibleUtility (G.utility i)) ∧
      ¬ (elasticityEfficiencyBound c * G.welfare x ≤
        G.welfare (marketAllocation (powerElasticityMechanism c) G.capacity θ)) := by
  let θ : Fin 3 → ℝ := ![1 / 4, 1 / 4, 0]
  let x : Fin 3 → ℝ := ![0, 0, 1]
  have hθ0 : ∀ j, 0 ≤ θ j := fun j => by fin_cases j <;> norm_num [θ]
  have hθne : ∃ j, θ j ≠ 0 := ⟨0, by norm_num [θ]⟩
  have hsum_0 : ∑ j : Fin 3, θ j = 1 / 2 := by
    simp only [Fin.sum_univ_three, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hU0 : ∀ i : Fin 3, 0 ≤ kellyConvexGame.utility i 0 := fun i => by
    fin_cases i <;> norm_num [kellyConvexGame]
  have hx : kellyConvexGame.IsFeasibleAllocation x :=
    ⟨fun i => by fin_cases i <;> norm_num [x], by simp [kellyConvexGame, x, Fin.sum_univ_three]⟩
  have hfail : ¬ (elasticityEfficiencyBound 1 * kellyConvexGame.welfare x ≤
      kellyConvexGame.welfare
        (marketAllocation (powerElasticityMechanism 1) kellyConvexGame.capacity θ)) := by
    have hwx : kellyConvexGame.welfare x = 2 := by
      simp [KellyGame.welfare, kellyConvexGame, x, Fin.sum_univ_three]
    have hwd : kellyConvexGame.welfare
        (marketAllocation (powerElasticityMechanism 1) kellyConvexGame.capacity θ) = 1 := by
      have hC : kellyConvexGame.capacity = 1 := rfl
      simp only [KellyGame.welfare, Fin.sum_univ_three, hC]
      rw [(kelly_unitCap_payoff_eq kellyConvexGame rfl θ hθ0 hθne 0).1,
        (kelly_unitCap_payoff_eq kellyConvexGame rfl θ hθ0 hθne 1).1,
        (kelly_unitCap_payoff_eq kellyConvexGame rfl θ hθ0 hθne 2).1, hsum_0]
      norm_num [kellyConvexGame, θ]
    rw [elasticityEfficiencyBound_one, hwx, hwd]
    norm_num
  exact ⟨1, kellyConvexGame, θ, x, le_rfl, by decide, zero_lt_one, kellyConvexGame_nash, hU0, hx,
    fun hU => hfail (kellyConvexGame_nash.elasticityEfficiencyBound_mul_welfare_le le_rfl
      (by decide) zero_lt_one hU hU0 hx), hfail⟩

private theorem powerElasticity2_unitCap_nash (G : KellyGame (Fin 2)) (hC : G.capacity = 1)
    (hU : ∀ i : Fin 2, IsAdmissibleUtility (G.utility i)) :
    ∃ θ : Fin 2 → ℝ,
      IsMarketNashEquilibrium (powerElasticityMechanism 2) G θ ∧
      marketAllocation (powerElasticityMechanism 2) G.capacity θ = G.allocation θ ∧
      ∑ i, G.allocation θ i = 1 := by
  have hreg := isRegularMarketClearing_powerElasticity (by norm_num : (1 : ℝ) ≤ 2)
  have hCpos : 0 < G.capacity := hC ▸ zero_lt_one
  obtain ⟨θ, hne, _⟩ :=
    hreg.existsUnique_isMarketNashEquilibrium (G := G) (by decide) hCpos hU
  have halloc :=
    hreg.marketAllocation_eq_kellyAllocation (by decide) hCpos hne.nonneg hne.exists_ne_zero
  have hsum_pos : 0 < ∑ i, θ i :=
    let ⟨i, hi⟩ := hne.exists_ne_zero
    Finset.sum_pos' (fun j _ => hne.nonneg j) ⟨i, Finset.mem_univ i, (hne.nonneg i).lt_of_ne' hi⟩
  exact ⟨θ, hne, halloc, hC ▸ G.sum_allocation_eq_capacity hsum_pos.ne'⟩

/-- Necessity of `hU0 : ∀ i, 0 ≤ G.utility i 0` in
`IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le`: at `c = 2`, shifting linear
utilities to `x - 1` makes aggregate welfare `-1` on every budget-exhausting allocation, violating
`G(2) * (-1) ≤ -1`. -/
theorem marketClearing_welfare_drop_utility_nonneg :
    ∃ (c : ℝ) (G : KellyGame (Fin 2)) (θ x : Fin 2 → ℝ),
      1 ≤ c ∧ 2 ≤ Fintype.card (Fin 2) ∧ 0 < G.capacity ∧
      IsMarketNashEquilibrium (powerElasticityMechanism c) G θ ∧
      (∀ i, IsAdmissibleUtility (G.utility i)) ∧
      G.IsFeasibleAllocation x ∧
      ¬ (∀ i, 0 ≤ G.utility i 0) ∧
      ¬ (elasticityEfficiencyBound c * G.welfare x ≤
        G.welfare (marketAllocation (powerElasticityMechanism c) G.capacity θ)) := by
  let G : KellyGame (Fin 2) := ⟨1, fun _ y => y - 1⟩
  let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hU : ∀ i : Fin 2, IsAdmissibleUtility (G.utility i) := fun _ =>
    ⟨⟨convex_Ici 0, fun a _ b _ s t _ _ hst => by
        simp only [G, smul_eq_mul]
        nlinarith⟩,
      fun _ _ _ _ hab => by
        dsimp only [G]
        linarith,
      DifferentiableOn.sub differentiableOn_id (differentiableOn_const 1)⟩
  obtain ⟨θ, hne, halloc_eq, hsum_d⟩ := powerElasticity2_unitCap_nash G rfl hU
  have hx : G.IsFeasibleAllocation x := by
    refine ⟨fun i => by fin_cases i <;> norm_num [x], ?_⟩
    simp only [G, x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hwd : G.welfare (marketAllocation (powerElasticityMechanism 2) G.capacity θ) = -1 := by
    rw [halloc_eq, KellyGame.welfare]
    simp only [G, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    change (∑ i, G.allocation θ i) - 2 = -1
    linarith
  have hwx : G.welfare x = -1 := by
    simp only [KellyGame.welfare, G, x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hG_lt : elasticityEfficiencyBound 2 < 1 :=
    (elasticityEfficiencyBound_le_three_fourths (by norm_num)).trans_lt (by norm_num)
  refine ⟨2, G, θ, x, by norm_num, by decide, zero_lt_one, hne, hU, hx, ?_, ?_⟩
  · intro h
    have h0 := h 0
    norm_num [G] at h0
  · rw [hwx, hwd]
    linarith

/-- Necessity of `hx : G.IsFeasibleAllocation x` in
`IsMarketNashEquilibrium.elasticityEfficiencyBound_mul_welfare_le`: at `c = 2` on `C = 1` with
identity utilities, the unique Nash allocation has welfare `1`, strictly below `G(2) * 20 > 10`
for the infeasible allocation `![10, 10]`. -/
theorem marketClearing_welfare_drop_feasible :
    ∃ (c : ℝ) (G : KellyGame (Fin 2)) (θ x : Fin 2 → ℝ),
      1 ≤ c ∧ 2 ≤ Fintype.card (Fin 2) ∧ 0 < G.capacity ∧
      IsMarketNashEquilibrium (powerElasticityMechanism c) G θ ∧
      (∀ i, IsAdmissibleUtility (G.utility i)) ∧
      (∀ i, 0 ≤ G.utility i 0) ∧
      ¬ G.IsFeasibleAllocation x ∧
      ¬ (elasticityEfficiencyBound c * G.welfare x ≤
        G.welfare (marketAllocation (powerElasticityMechanism c) G.capacity θ)) := by
  let G : KellyGame (Fin 2) := ⟨1, fun _ y => 1 * y⟩
  let x : Fin 2 → ℝ := ![10, 10]
  have hU : ∀ i : Fin 2, IsAdmissibleUtility (G.utility i) :=
    fun _ => KellyGame.isAdmissibleUtility_linear zero_lt_one
  obtain ⟨θ, hne, halloc_eq, hsum_d⟩ := powerElasticity2_unitCap_nash G rfl hU
  have hwd : G.welfare (marketAllocation (powerElasticityMechanism 2) G.capacity θ) = 1 := by
    rw [halloc_eq, KellyGame.welfare]
    simpa only [G, one_mul] using hsum_d
  have hwx : G.welfare x = 20 := by
    simp only [KellyGame.welfare, G, x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨2, G, θ, x, by norm_num, by decide, zero_lt_one, hne, hU,
    fun _ => by simp [G], ?_, ?_⟩
  · intro h
    have hle := h.2
    simp only [G, x, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    norm_num at hle
  · rw [hwx, hwd]
    linarith [elasticityEfficiencyBound_two_gt_half]

/-! ### 4. Shapley–Shubik Boolean Prediction Markets (`BooleanAggregation`) -/

private theorem sum_fin2_bool (g : (Fin 2 → Bool) → ℝ) :
    ∑ z : Fin 2 → Bool, g z =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  have heq : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : z 0 <;> cases h1 : z 1
    · left
      funext i
      fin_cases i <;> simp [h0, h1]
    · right
      left
      funext i
      fin_cases i <;> simp [h0, h1]
    · right
      right
      left
      funext i
      fin_cases i <;> simp [h0, h1]
    · right
      right
      right
      funext i
      fin_cases i <;> simp [h0, h1]
  rw [heq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private def signedPrior2 (z : Fin 2 → Bool) : ℝ :=
  match z 0, z 1 with
  | false, false => 2
  | false, true => 1
  | true, false => -1
  | true, true => -2

/-- Necessity of `hS : S ⊆ priorSupport P` in `eq_condExpect_and_agentBid_of_roundPrice_const`:
under the signed prior `P = (2, 1, -1, -2)` on `Fin 2 → Bool` with `f = xor` and `S = univ`,
every agent-knowledge conditioning denominator is nonzero (`3, -3, 1, -1`) and `roundPrice` is
identically `-1 / 3` on `S`, yet `agentBid 0 = 1 / 3 ≠ -1 / 3`. -/
theorem predMarket_aggregates_drop_support :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
      (S : Finset (Fin n → Bool)) (p : ℝ),
      0 < n ∧ S.Nonempty ∧
      (∀ y ∈ S, roundPrice f P S y = p) ∧
      ¬ (S ⊆ priorSupport P) ∧
      ¬ (condExpect f P S = p ∧ ∀ i : Fin n, ∀ y ∈ S, agentBid f P S i y = p) := by
  let f : (Fin 2 → Bool) → Bool := fun y => xor (y 0) (y 1)
  have hbid0 : ∀ y : Fin 2 → Bool, agentBid f signedPrior2 Finset.univ 0 y = 1 / 3 := by
    intro y
    rw [agentBid_apply, condExpect_apply, agentKnowledge, Finset.sum_filter, Finset.sum_filter,
      sum_fin2_bool, sum_fin2_bool]
    cases hy0 : y 0 <;> norm_num [f, signedPrior2, hy0]
  have hbid1 : ∀ y : Fin 2 → Bool, agentBid f signedPrior2 Finset.univ 1 y = -1 := by
    intro y
    rw [agentBid_apply, condExpect_apply, agentKnowledge, Finset.sum_filter, Finset.sum_filter,
      sum_fin2_bool, sum_fin2_bool]
    cases hy1 : y 1 <;> norm_num [f, signedPrior2, hy1]
  refine ⟨2, f, signedPrior2, Finset.univ, -1 / 3, by decide, Finset.univ_nonempty, ?_, ?_, ?_⟩
  · intro y _
    rw [roundPrice_apply, Fin.sum_univ_two, hbid0 y, hbid1 y]
    norm_num
  · intro hsub
    have hmem := mem_priorSupport.mp (hsub (Finset.mem_univ ![true, false]))
    norm_num [signedPrior2] at hmem
  · intro h
    have hb := h.2 0 ![false, false] (Finset.mem_univ _)
    rw [hbid0 ![false, false]] at hb
    norm_num at hb

/-- Necessity of `hconst` in `eq_condExpect_and_agentBid_of_roundPrice_const`: for `f y = y 0`
under the uniform prior on `Fin 1 → Bool` and `p = 0`, `roundPrice` is non-constant (`0` vs `1`)
and `condExpect = 1 / 2 ≠ 0`. -/
theorem predMarket_aggregates_drop_const :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
      (S : Finset (Fin n → Bool)) (p : ℝ),
      0 < n ∧ S ⊆ priorSupport P ∧ S.Nonempty ∧
      ¬ (∀ y ∈ S, roundPrice f P S y = p) ∧
      ¬ (condExpect f P S = p ∧ ∀ i : Fin n, ∀ y ∈ S, agentBid f P S i y = p) := by
  let f : (Fin 1 → Bool) → Bool := fun y => y 0
  let P : (Fin 1 → Bool) → ℝ := fun _ => 1 / 2
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : z 0
    · left
      funext i
      fin_cases i
      exact h0
    · right
      funext i
      fin_cases i
      exact h0
  have hce : condExpect f P Finset.univ = 1 / 2 := by
    rw [condExpect_apply, huniv, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num [f, P]
  have hnot_eq : ¬ (condExpect f P Finset.univ = 0 ∧
      ∀ i : Fin 1, ∀ y ∈ (Finset.univ : Finset (Fin 1 → Bool)),
        agentBid f P Finset.univ i y = 0) := by
    intro h
    rw [hce] at h
    norm_num at h
  have hsub : (Finset.univ : Finset (Fin 1 → Bool)) ⊆ priorSupport P :=
    fun y _ => mem_priorSupport.mpr (by norm_num [P])
  exact ⟨1, f, P, Finset.univ, 0, Nat.zero_lt_one, hsub, Finset.univ_nonempty,
    fun hconst => hnot_eq
      (eq_condExpect_and_agentBid_of_roundPrice_const Nat.zero_lt_one hsub Finset.univ_nonempty
        hconst),
    hnot_eq⟩

/-- Necessity of `hx : 0 < P x` in `convergence_in_n_rounds_of_isWeightedThreshold`: for the
constant-`true` weighted threshold function on `Fin 1`, evaluating at a zero-mass state `![true]`
empties `agentKnowledge`, giving `roundPrice = 0 ≠ 1`. -/
theorem predMarket_convergence_drop_pos_prior :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
      (x : Fin n → Bool) (r : ℕ),
      0 < n ∧ IsWeightedThreshold f ∧ n ≤ r ∧
      ¬ (0 < P x) ∧
      ¬ (commonKnowledge f P x r = eqSet f P x ∧
        roundPrice f P (commonKnowledge f P x r) x = (if f x then 1 else 0) ∧
        condExpect f P (commonKnowledge f P x r) = (if f x then 1 else 0)) := by
  let f : (Fin 1 → Bool) → Bool := fun _ => true
  let P : (Fin 1 → Bool) → ℝ := fun y => if y 0 then 0 else 1
  have hwt : IsWeightedThreshold f := isWeightedThreshold_iff.mpr ⟨1, fun _ => 0, fun _ => by
    simp [f]⟩
  refine ⟨1, f, P, ![true], 1, Nat.zero_lt_one, hwt, le_rfl, by norm_num [P], ?_⟩
  rintro ⟨_, hrp, _⟩
  have hempty : agentKnowledge (commonKnowledge f P ![true] 1) 0 ![true] = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have hmem := mem_agentKnowledge.mp hz
    have hpos := mem_priorSupport.mp (commonKnowledge_subset_priorSupport f P ![true] 1 hmem.1)
    have hz0 : z 0 = true := hmem.2
    simp only [P, hz0, ↓reduceIte, lt_self_iff_false] at hpos
  rw [roundPrice_apply, Fin.sum_univ_one, agentBid_apply, hempty, condExpect_apply] at hrp
  norm_num [f] at hrp

/-- Necessity of `hr : n ≤ r` in `convergence_in_n_rounds_of_isWeightedThreshold`: for the 2-agent
OR threshold market under the uniform prior at `![false, true]`, round `r = 0` has clearing price
`3 / 4 ≠ 1`. -/
theorem predMarket_convergence_drop_rounds :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
      (x : Fin n → Bool) (r : ℕ),
      0 < n ∧ IsWeightedThreshold f ∧ 0 < P x ∧
      ¬ (n ≤ r) ∧
      ¬ (commonKnowledge f P x r = eqSet f P x ∧
        roundPrice f P (commonKnowledge f P x r) x = (if f x then 1 else 0) ∧
        condExpect f P (commonKnowledge f P x r) = (if f x then 1 else 0)) := by
  let f : (Fin 2 → Bool) → Bool := fun y => y 0 || y 1
  let P : (Fin 2 → Bool) → ℝ := fun _ => 1 / 4
  have hwt : IsWeightedThreshold f := isWeightedThreshold_iff.mpr ⟨0, fun _ => 1, fun y => by
    simp only [f, Fin.sum_univ_two, zero_add, one_mul]
    cases y 0 <;> cases y 1 <;> norm_num⟩
  refine ⟨2, f, P, ![false, true], 0, by decide, hwt, by norm_num [P], by decide, ?_⟩
  rintro ⟨_, hrp, _⟩
  rw [commonKnowledge_zero] at hrp
  have hor := orMarket_bids_and_eqPrice.2.2.1
  change roundPrice f P (priorSupport P) ![false, true] = 3 / 4 at hor
  rw [hor] at hrp
  norm_num [f] at hrp

end CslibFrontierTests.HypothesisTightness
