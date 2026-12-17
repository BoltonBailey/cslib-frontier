/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import CslibFrontier.GameTheory.Network.InfluenceMaximization
public import CslibFrontier.Probability.PMF.Simplex
public import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.UniformBridge

/-!
# Reverse reachability and greedy coverage

A seed set hits a reverse reachable (RR) set exactly when it reaches the root in
the forward live-edge graph. Averaging over a uniform root gives expected influence
up to a factor of the number of vertices. Counting hits on a fixed family of RR sets
gives the coverage objective of `BuildSeedSet` in [BorgsBrautbarChayesLucier2016].

## Main definitions

* `IndependentCascadeModel.rrLaw` is the law of one RR set, independent of the seeds.
* `rrCoverage` counts covered sample indices, retaining multiplicities.
* `rrResidualDegree` counts uncovered samples incident to a vertex.

## Main results

* `IndependentCascadeModel.influence_eq_card_mul_rr_hit` proves Observation 3.2.
* `submodularGreedy_rrCoverage_succ` shows that greedy maximizes residual degree
  among the remaining candidates in the input list.
* `one_sub_pow_mul_le_greedy_rrCoverage` retains the exact finite-budget factor.
* `one_sub_exp_neg_one_mul_le_greedy_rrCoverage` compares against subsets of the list.
* `submodularGreedy_rrCoverage_spec` gives the size and deterministic coverage
  guarantee for the selected seeds.

## References

* [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §§2–3, pp. 4–6.
-/

public section

namespace Cslib.GameTheory.Network

open Cslib.Algorithms.Lean.Submodular Cslib.Probability Finset

variable {V : Type*} [DecidableEq V]

section ReverseReachability

variable [Fintype V]

/-- The root is reached from the seeds iff its reverse reachable set meets the seeds.
Reflexive reachability includes the root itself. -/
theorem mem_liveReachable_iff_inter_reverse_nonempty {H : Digraph V} {S : Finset V} {u : V} :
    u ∈ liveReachable H S ↔ (S ∩ liveReachableFrom H.reverse u).Nonempty := by
  rw [mem_liveReachable]
  simp only [Finset.Nonempty, mem_inter, mem_liveReachableFrom]
  exact exists_congr fun s => and_congr_right fun _ =>
    (Relation.reflTransGen_swap (r := H.Adj) (a := u) (b := s)).symm

/-- The expected reachable count for any random graph is the vertex count times
the chance of hitting a reverse reachable set from an independent uniform root. -/
theorem expect_card_liveReachable_eq_card_mul_rr_hit [Nonempty V]
    (μ : PMF (Digraph V)) (S : Finset V) :
    PMF.expect μ (fun H => ((liveReachable H S).card : ℝ)) =
      Fintype.card V * ((μ.bind fun H =>
        (PMF.uniformOfFintype V).map (liveReachableFrom H.reverse)).toOuterMeasure
          {R | (S ∩ R).Nonempty}).toReal := by
  rw [PMF.expect, PMF.toOuterMeasure_bind_toReal, mul_sum]
  refine sum_congr rfl fun H _ => ?_
  rw [PMF.toOuterMeasure_map_apply, mul_left_comm, Set.preimage_ofPred_eq,
    ← PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype]
  simp only [← mem_liveReachable_iff_inter_reverse_nonempty, filter_mem_eq_inter, univ_inter]

namespace IndependentCascadeModel

variable [Nonempty V] {G : Digraph V} (IC : IndependentCascadeModel G)

/-- The law of the vertices reaching an independent uniform root in a random live-edge graph.
The graph has the product Bernoulli weights of [BorgsBrautbarChayesLucier2016], §2. -/
@[expose] noncomputable def rrLaw : PMF (Finset V) :=
  (PMF.ofRealWeights ⟨liveGraphWeight_nonneg IC, IC.sum_liveGraphWeight⟩).bind fun H =>
    (PMF.uniformOfFintype V).map (liveReachableFrom H.reverse)

/-- **Observation 3.2** of [BorgsBrautbarChayesLucier2016] (arXiv:1212.0884v5, §3, p. 6).
For every fixed seed set, expected independent cascade influence equals the number of
vertices times the hit probability under the same RR law. The live-edge expectation
formula identifies the paper's expected forward reachability count with `IC.influence`. -/
theorem influence_eq_card_mul_rr_hit [DecidableRel G.Adj] (S : Finset V) :
    IC.influence S =
      Fintype.card V * (IC.rrLaw.toOuterMeasure {R | (S ∩ R).Nonempty}).toReal := by
  rw [IC.influence_eq_sum_liveGraphWeight, IndependentCascadeModel.rrLaw,
    ← expect_card_liveReachable_eq_card_mul_rr_hit]
  simp only [PMF.expect, PMF.ofRealWeights_toReal]

end IndependentCascadeModel

end ReverseReachability

/-! ## Deterministic coverage on indexed samples -/

variable {ι : Type*} [Fintype ι] (samples : ι → Finset V)

/-- The degree of `v` after deleting all samples hit by `S` in `BuildSeedSet`. -/
@[expose] def rrResidualDegree (S : Finset V) (v : V) : ℕ :=
  #{i | v ∈ samples i ∧ Disjoint S (samples i)}

open scoped Classical in
/-- Unit-weight coverage on sample indices. Taking `ι = Fin J` models a sequence of
`J` samples. Only the implementation needs to decide equality of indices. -/
noncomputable def rrCoverage : Finset V → ℝ :=
  weightedCoverage (fun v => univ.filter fun i => v ∈ samples i) (fun _ => 1)

/-- Every hit counts once per index, even when several samples are equal. -/
theorem rrCoverage_eq_card_filter (S : Finset V) :
    rrCoverage samples S = (#{i | (S ∩ samples i).Nonempty} : ℝ) := by
  classical
  unfold rrCoverage
  simp only [weightedCoverage, sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  congr 1
  ext i
  simp [Finset.Nonempty]

/-- Deleting the samples already hit by the seeds leaves exactly the new hits of `v`. -/
theorem marginalGain_rrCoverage (S : Finset V) (v : V) :
    marginalGain (rrCoverage samples) S v = rrResidualDegree samples S v := by
  classical
  let A (v : V) := univ.filter fun i => v ∈ samples i
  have h : A v \ S.biUnion A = univ.filter (fun i => v ∈ samples i ∧ Disjoint S (samples i)) := by
    ext i
    simp [A, disjoint_left]
  rw [marginalGain, sub_eq_iff_eq_add, rrResidualDegree, ← h]
  unfold rrCoverage
  simpa [weightedCoverage, A] using
    congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card (A v) (S.biUnion A)).symm

/-- Greedy selects a vertex of maximum residual degree among the remaining candidates in `xs`,
even when all degrees are zero. When `xs` contains every vertex, this is a valid
`BuildSeedSet` choice ([BorgsBrautbarChayesLucier2016], Algorithm 1, p. 6). -/
theorem submodularGreedy_rrCoverage_succ (xs : List V) {k : ℕ} (hk : k < xs.toFinset.card) :
    let S := submodularGreedy (rrCoverage samples) xs k
    ∃ v ∈ xs, v ∉ S ∧ submodularGreedy (rrCoverage samples) xs (k + 1) = insert v S ∧
      ∀ w ∈ xs, w ∉ S → rrResidualDegree samples S w ≤ rrResidualDegree samples S v := by
  intro S
  rw [submodularGreedy_succ]
  rcases submodularGreedyStep_eq_or (rrCoverage samples) xs.eraseDups S with
    ⟨hall, -⟩ | ⟨v, hv, hvS, heq⟩
  · obtain ⟨w, hw, hwS⟩ := exists_mem_notMem_of_card_lt_card
      ((card_submodularGreedy_le (rrCoverage samples) xs k).trans_lt hk)
    exact (hwS (hall w (List.mem_eraseDups.mpr (List.mem_toFinset.mp hw)))).elim
  refine ⟨v, List.mem_eraseDups.mp hv, hvS, heq, fun w hw hwS => ?_⟩
  rw [← Nat.cast_le (α := ℝ), ← marginalGain_rrCoverage, ← marginalGain_rrCoverage]
  rw [marginalGain, marginalGain, sub_le_sub_iff_right, ← heq]
  exact submodularGreedyStep_max _ _ _ (List.mem_eraseDups.mpr hw) hwS

private theorem rrCoverage_properties :
    IsSubmodular (rrCoverage samples) ∧ Monotone (rrCoverage samples) ∧
      0 ≤ rrCoverage samples ∅ := by
  classical
  exact ⟨isSubmodular_weightedCoverage _ fun _ => zero_le_one,
    monotone_weightedCoverage _ fun _ => zero_le_one, (weightedCoverage_empty _ _).ge⟩

/-- Finite-budget coverage bound on an arbitrary indexed family. The comparison set
need only lie in the candidate list, and may be smaller than the budget. -/
theorem one_sub_pow_mul_le_greedy_rrCoverage {xs : List V} {k : ℕ}
    {T : Finset V} (hT : T ⊆ xs.toFinset) (hTk : T.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * rrCoverage samples T ≤
      rrCoverage samples (submodularGreedy (rrCoverage samples) xs k) := by
  obtain ⟨hsub, hmono, hzero⟩ := rrCoverage_properties samples
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hzero
  exact one_sub_pow_mul_le_submodularGreedy hsub hmono hzero hk hT hTk

/-- The uniform coverage factor against any feasible set in the candidate list.
This includes zero budget and lists that omit vertices. -/
theorem one_sub_exp_neg_one_mul_le_greedy_rrCoverage {xs : List V} {k : ℕ}
    {T : Finset V} (hT : T ⊆ xs.toFinset) (hTk : T.card ≤ k) :
    (1 - Real.exp (-1)) * rrCoverage samples T ≤
      rrCoverage samples (submodularGreedy (rrCoverage samples) xs k) := by
  obtain ⟨hsub, hmono, hzero⟩ := rrCoverage_properties samples
  exact one_sub_exp_neg_one_mul_le_submodularGreedy hsub hmono hzero xs k hT hTk

/-- Deterministic coverage guarantee for the `BuildSeedSet` step of Algorithm 1
in [BorgsBrautbarChayesLucier2016], p. 6. With all vertices available, the greedy
set has size `k` and covers at least `1 - 1/e` times as many sample indices as any
feasible competitor. This comparison concerns the supplied samples alone. -/
theorem submodularGreedy_rrCoverage_spec [Fintype V] {xs : List V} (hxs : xs.toFinset = univ)
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    let S := submodularGreedy (rrCoverage samples) xs k
    S.card = k ∧ ∀ T : Finset V, T.card ≤ k →
      (1 - Real.exp (-1)) * rrCoverage samples T ≤ rrCoverage samples S := by
  refine ⟨?_, fun T hT => ?_⟩
  · rw [card_submodularGreedy_eq_min, hxs, card_univ, min_eq_left hk]
  · exact one_sub_exp_neg_one_mul_le_greedy_rrCoverage samples (hxs ▸ subset_univ T) hT

end Cslib.GameTheory.Network
