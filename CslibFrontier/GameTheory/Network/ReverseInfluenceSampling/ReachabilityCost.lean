/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.Trials
import CslibFrontier.Tactic.SuppCases

/-!
# Edge inspections in reverse reachability sampling

A visited vertex contributes the length of its padded incoming row. A row can include
nonedges, so its length need not be the padded indegree. The expectation bound adapts
the singleton argument of [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3,
Claim 3.3, p. 7, to this representation.

## Main definitions

* `rrCost` sums the padded row lengths over a visited set.

## Main results

* `length_transcript_rrVisit` equates the number of queries with the increase in cost.
* `rrCost_eq_sum_inDegree` recovers padded indegrees for exact rows.
* `rrCost_univ_le_card_add_sum_inDegree` bounds all padded rows by the graph size.
* `integral_rrCost_eq_sum` expresses the mean as a sum over vertices for any sample law.
* `IndependentCascadeModel.integral_rrCost_bounds` bounds the mean cost using any seed set
  whose influence dominates all singletons.
-/

public section

namespace Cslib.GameTheory.Network

open Finset MeasureTheory

variable {V : Type*} (incoming : V → List V)

/-- For a visited set `Z`, sum the padded incoming row lengths `d_v` over its vertices.
On an RR sample this is the inspection count `W(R)`. On `univ` it is the total `m_slot`. -/
@[expose] def rrCost (Z : Finset V) : ℕ := ∑ v ∈ Z, (rrRow incoming v).length

theorem card_le_rrCost (Z : Finset V) : Z.card ≤ rrCost incoming Z := by
  have h (v : V) : 1 ≤ (rrRow incoming v).length := by
    unfold rrRow
    cases incoming v <;> simp
  simpa [rrCost] using sum_le_sum (s := Z) fun v _ => h v

open Cslib.OracleComp Cslib.Algorithms.Lean in
/-- Each newly marked vertex contributes exactly its row length to the query log.
This holds for every supported run, even when the answers are stateful. In particular,
starting with empty marks and log, the final log length is the charge used by RIS. -/
theorem length_transcript_rrVisit {V σ : Type} [DecidableEq V] (incoming : V → List V)
    (oracle : V × V → StateT σ PMF Bool) (depth : ℕ) (u : V) (s : DFS.State V)
    {a b : σ} {l r : Transcript (fun _ : V × V => Bool)} {t : DFS.State V}
    (h : (t, b, r) ∈ ((interpret (withTranscript oracle) (rrVisit incoming depth u s)).run
      (a, l)).support) :
    r.length + rrCost incoming s.visited = l.length + rrCost incoming t.visited := by
  induction depth generalizing u s a b l r t with
  | zero =>
    supp_cases h [rrVisit, run_interpret_pure]
    rfl
  | succ depth ih =>
    by_cases hu : u ∈ s.visited
    · supp_cases h [rrVisit, hu, run_interpret_pure]
      rfl
    have row (xs : List V) (p q : DFS.State V) (x y : σ)
        (i j : Transcript (fun _ : V × V => Bool))
        (hr : (q, y, j) ∈ ((interpret (withTranscript oracle)
          (xs.foldlM (rrScanStep (rrVisit incoming depth) u) p)).run (x, i)).support) :
        j.length + rrCost incoming p.visited =
          i.length + rrCost incoming q.visited + xs.length := by
      induction xs generalizing p x i with
      | nil =>
        supp_cases hr [List.foldlM_nil, run_interpret_pure]
        rfl
      | cons v xs rest =>
        supp_cases hr [List.foldlM_cons, rrScanStep, run_interpret_bind, run_interpret_query] with
          ⟨⟨mid, z, seen⟩, ⟨⟨ans, w, log⟩, hfirst, hvisit⟩, htail⟩
        supp_cases hfirst [withTranscript] with ⟨⟨reply, next⟩, -, rfl, rfl, rfl⟩
        have hv := ih _ _ hvisit
        have ht := rest mid z seen htail
        simp only [List.length_cons] at hv ⊢
        omega
    supp_cases h [rrVisit, hu, run_interpret_bind, run_interpret_pure] with
      ⟨⟨mid, z, seen⟩, hrow, rfl, heq⟩
    cases heq
    have hr := row _ _ _ _ _ _ _ hrow
    simp only [rrCost, sum_insert hu] at hr ⊢
    omega

variable [Fintype V]

theorem rrCost_le_univ (Z : Finset V) : rrCost incoming Z ≤ rrCost incoming univ :=
  sum_le_sum_of_subset (subset_univ Z)

/-- For exact, duplicate-free rows the cost depends only on the graph and visited set. -/
theorem rrCost_eq_sum_inDegree {G : Digraph V} [DecidableRel G.Adj]
    (hadj : ∀ v w, w ∈ incoming v ↔ G.Adj w v) (hn : ∀ v, (incoming v).Nodup)
    (Z : Finset V) : rrCost incoming Z = ∑ v ∈ Z, max 1 (G.inDegree v) := by
  classical
  refine sum_congr rfl fun v _ => ?_
  have hv : (incoming v).toFinset = G.inNeighbors v := by
    ext w
    simp [hadj]
  rw [← Digraph.card_inNeighbors, ← hv, List.toFinset_card_of_nodup (hn v), rrRow]
  cases incoming v <;> simp

/-- Across all exact rows, padding adds at most one slot per vertex. -/
theorem rrCost_univ_le_card_add_sum_inDegree {G : Digraph V} [DecidableRel G.Adj]
    (hadj : ∀ v w, w ∈ incoming v ↔ G.Adj w v) (hn : ∀ v, (incoming v).Nodup) :
    rrCost incoming univ ≤ Fintype.card V + ∑ v, G.inDegree v := by
  rw [rrCost_eq_sum_inDegree incoming hadj hn]
  calc
    _ ≤ ∑ v, (1 + G.inDegree v) :=
      sum_le_sum fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    _ = _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]

/-- Each visited row contributes its padded length with the probability of hitting its
singleton. This holds for any law on vertex sets, including dependent row entries. -/
theorem integral_rrCost_eq_sum [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] (μ : PMF (Finset V)) :
    (∫ Z, (rrCost incoming Z : ℝ) ∂μ.toMeasure) =
      ∑ v, ((rrRow incoming v).length : ℝ) *
        (μ.toOuterMeasure {R | (({v} : Finset V) ∩ R).Nonempty}).toReal := by
  let A (v : V) := {R : Finset V | (({v} : Finset V) ∩ R).Nonempty}
  have hsum (Z : Finset V) : (rrCost incoming Z : ℝ) =
      ∑ v, (A v).indicator (fun _ => ((rrRow incoming v).length : ℝ)) Z := by
    simp [A, Set.indicator, Finset.Nonempty, rrCost]
  rw [show (fun Z => (rrCost incoming Z : ℝ)) = _ from funext hsum,
    integral_finsetSum _ fun _ _ => Integrable.of_finite]
  refine sum_congr rfl fun v _ => ?_
  have hm := (Set.toFinite (A v)).measurableSet
  rw [integral_indicator_const _ hm, smul_eq_mul, measureReal_def,
    μ.toMeasure_apply_eq_toOuterMeasure_apply hm, mul_comm]

namespace IndependentCascadeModel

variable [DecidableEq V] [Nonempty V]
  [MeasurableSpace (Finset V)] [MeasurableSingletonClass (Finset V)]
  {G : Digraph V} (IC : IndependentCascadeModel G)

/-- A sampled set contains its root, even when no edge is live. -/
theorem ae_rrLaw_nonempty : ∀ᵐ Z ∂IC.rrLaw.toMeasure, Z.Nonempty := by
  rw [ae_iff_prob_eq_one (measurable_of_countable _),
    PMF.toMeasure_apply_eq_one_iff _ (Set.to_countable _).measurableSet, rrLaw]
  intro Z hZ
  supp_cases hZ with ⟨H, _, u, rfl⟩
  exact ⟨u, mem_liveReachableFrom.mpr .refl⟩

variable [DecidableRel G.Adj]

/-- A row contributes its length exactly when its vertex belongs to the RR sample.
The singleton hit identity gives the mean inspection count without a seed budget. -/
theorem integral_rrCost_eq_sum :
    (∫ Z, (rrCost incoming Z : ℝ) ∂IC.rrLaw.toMeasure) =
      ∑ v, ((rrRow incoming v).length : ℝ) * (IC.influence {v} / Fintype.card V) := by
  rw [Network.integral_rrCost_eq_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [IC.influence_eq_card_mul_rr_hit, mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The mean inspection count `AVG` is at least one and at most `m_slot` times the
hit probability of any `T` whose influence dominates all singletons. In particular,
this applies to an optimum over sets of at most `k` seeds when `k ≥ 1`. -/
theorem integral_rrCost_bounds {T : Finset V}
    (hmax : ∀ v, IC.influence {v} ≤ IC.influence T) :
    1 ≤ (∫ Z, (rrCost incoming Z : ℝ) ∂IC.rrLaw.toMeasure) ∧
      (∫ Z, (rrCost incoming Z : ℝ) ∂IC.rrLaw.toMeasure) ≤
        rrCost incoming univ * (IC.influence T / Fintype.card V) := by
  constructor
  · have h : ∀ᵐ Z ∂IC.rrLaw.toMeasure, (1 : ℝ) ≤ rrCost incoming Z := by
      filter_upwards [IC.ae_rrLaw_nonempty] with Z hZ
      exact_mod_cast Nat.succ_le_of_lt ((card_pos.mpr hZ).trans_le (card_le_rrCost incoming Z))
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) Integrable.of_finite h
  · rw [IC.integral_rrCost_eq_sum, rrCost, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun v _ => ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hmax v) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)

end IndependentCascadeModel

end Cslib.GameTheory.Network
