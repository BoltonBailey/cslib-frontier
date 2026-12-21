/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Iteration
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import CslibFrontier.Languages.Probabilistic.Expect
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.UniformOrder
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.SuppCases

/-!
# Luby's randomized maximal independent set algorithm

Luby's algorithm [Luby1986] finds a maximal independent set of a graph in phases; Alon, Babai and
Itai [AlonBabaiItai1986] gave a closely related randomized parallel algorithm at the same time.
This module formalizes the random-priority variant of Métivier, Robson, Saheb-Djahromi and Zemmari
[MetivierRobsonSahebDjahromiZemmari2011], in the form of Algorithm 7.12 ("Fast MIS 2") of
[Wattenhofer2016]. In each phase:

1. every live vertex draws a random priority;
2. every live vertex whose priority is below those of all its live neighbours joins the set;
3. the joined vertices and their neighbours stop being live.

The algorithm is a `ProbComp` program. `phase` draws a uniform ranking of the vertices (a uniform
random permutation, `ProbComp.uniform (Ranking V)`) and takes the deterministic `step`. `run k`
iterates `phase` `k` times from `init`, where nothing is chosen and every vertex is live
(`OracleComp.iterate`), and `lubyMIS k` answers the chosen set. All probability statements are
about the law `ProbComp.eval`.

## Source conventions

* **Priorities.** The source draws an independent real `r(v) ∈ [0, 1]` for every vertex. Here
  every phase draws one uniform ranking `σ : V ≃ Fin (card V)` and compares ranks. Restricted to
  the live vertices, a uniform ranking orders them uniformly at random, which is the law of the
  order of independent continuous priorities (ties have probability zero there). This
  equivalence is not formalized; the analysis below is carried out for the ranking directly.
* **Model.** This is a centralized simulation of the synchronous phases. It formalizes the
  state transition of a phase, not a LOCAL message-passing algorithm: messages, the rounds inside
  a phase and per-vertex views are not modelled.
* **Running time.** The source proves that one phase removes at least half the live edges in
  expectation ([Wattenhofer2016], Lemma 7.14), derives an expected bound of
  `3 log_{4/3} m + 1` phases (Theorem 7.15) and an `O(log n)` bound with high probability by a
  Chernoff argument (Corollary 7.18). Here the edge-removal lemma is formalized, and the high
  probability bound is proved instead by iterating it and applying Markov's inequality to the
  number of live edges: `O(log n)` phases with explicit constants, failure at most `n ^ (-c)` after
  `(c + 2) ⌈log₂ n⌉ + 1` phases. The expected number of phases (Theorem 7.15) is not formalized.
* **Luby's original algorithm**, in the form of Algorithm 7.6 ("Fast MIS") of [Wattenhofer2016]
  (each vertex marks itself with probability `1 / (2 d(v))` and joins unless a marked neighbour
  has higher degree), its pairwise-independent analysis and its derandomization are not
  formalized.

## Main definitions

* `Cslib.Algorithms.Lean.LubyMIS.State`: the chosen vertices and the live vertices.
* `Cslib.Algorithms.Lean.LubyMIS.liveGraph`, `liveEdges`: the graph on the live vertices and its
  number of edges.
* `Cslib.Algorithms.Lean.LubyMIS.Ranking`: rankings of the vertices.
* `Cslib.Algorithms.Lean.LubyMIS.joiners`, `step`: the vertices that join under a ranking, and the
  resulting state.
* `Cslib.Algorithms.Lean.LubyMIS.phase`, `run`, `lubyMIS`: one phase, `k` phases, and the chosen
  set after `k` phases.
* `Cslib.Algorithms.Lean.LubyMIS.Invariant`: the invariant of the chosen and live sets.

## Main results

* `isIndepSet_of_mem_support_lubyMIS`: after any number of phases, every possible output is an
  independent set.
* `Invariant.maximal_iff`, `maximal_of_mem_support_lubyMIS`: the chosen set is maximal exactly
  when no vertex is live, which holds for every outcome after `k ≥ card V` phases.
* `two_mul_expect_liveEdges_phase_le`: one phase keeps at most half the live edges in expectation
  ([Wattenhofer2016], Lemma 7.14), from the counting form `two_mul_sum_liveEdges_step_le`.
* `two_pow_mul_expect_liveEdges_run_le`: after `k` phases, at most `|E| / 2 ^ k` live edges
  remain in expectation.
* `two_pow_mul_toOuterMeasure_live_nonempty_le`: after `k + 1` phases, the algorithm is still
  running with probability at most `|E| / 2 ^ k`.
* `toOuterMeasure_not_maximal_lubyMIS_le`, `one_sub_le_toOuterMeasure_maximal_lubyMIS`: if
  `|E| ≤ 2 ^ m`, then after `m + t + 1` phases the output is a maximal independent set with
  probability at least `1 - 2 ^ (-t)`; `_clog` and `_card` instantiate `m` with `⌈log₂ |E|⌉` and
  `2 ⌈log₂ n⌉`.
* `toOuterMeasure_not_maximal_lubyMIS_le_inv_pow`: on nonempty graphs, after `(c + 2) ⌈log₂ n⌉ + 1`
  phases, the output fails to be maximal with probability at most `n ^ (-c)`.

## References

* [Luby1986]
* [AlonBabaiItai1986]
* [MetivierRobsonSahebDjahromiZemmari2011]
* [Wattenhofer2016], Chapter 7, Section 7.3
-/

public section

namespace Cslib.Algorithms.Lean.LubyMIS

open Finset
open scoped ENNReal

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The state of Luby's algorithm: the vertices chosen so far and the live vertices. -/
structure State (V : Type) where
  /-- The vertices chosen so far. -/
  chosen : Finset V
  /-- The live vertices: neither chosen nor adjacent to a chosen vertex. -/
  live : Finset V

/-- The live graph: the edges of `G` between live vertices, on the whole vertex type. It is
`(G.induce L).spanningCoe` (`liveGraph_eq_spanningCoe_induce`), stated directly so that its
adjacency is decidable and unfolds by `Iff.rfl`. -/
@[expose] def liveGraph (L : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ L ∧ v ∈ L
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem liveGraph_adj {L : Finset V} {u v : V} :
    (liveGraph G L).Adj u v ↔ G.Adj u v ∧ u ∈ L ∧ v ∈ L := Iff.rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The live graph is the induced subgraph on the live vertices, viewed on all of `V`. -/
theorem liveGraph_eq_spanningCoe_induce (L : Finset V) :
    liveGraph G L = (G.induce (L : Set V)).spanningCoe := by
  ext u v
  simp [SimpleGraph.map_adj, SimpleGraph.comap_adj, and_assoc, and_comm, and_left_comm]

instance (L : Finset V) : DecidableRel (liveGraph G L).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ u ∈ L ∧ v ∈ L))

/-- The number of live edges: edges of `G` with both endpoints live. -/
@[expose] def liveEdges (s : State V) : ℕ := (liveGraph G s.live).edgeFinset.card

/-- A ranking: a bijection of the vertices with `{0, …, n - 1}`. A uniform ranking is a uniform
random permutation of the vertices. -/
abbrev Ranking (V : Type) [Fintype V] := V ≃ Fin (Fintype.card V)

instance : Nonempty (Ranking V) := ⟨Fintype.equivFin V⟩

/-- The live vertices that rank below all their live neighbours. -/
@[expose] def joiners (s : State V) (σ : Ranking V) : Finset V :=
  {v ∈ s.live | ∀ w ∈ s.live, G.Adj v w → σ v < σ w}

/-- One phase with ranking `σ`: the joiners are chosen, and they and their neighbours stop being
live. -/
@[expose] def step (s : State V) (σ : Ranking V) : State V where
  chosen := s.chosen ∪ joiners G s σ
  live := {v ∈ s.live | v ∉ joiners G s σ ∧ ∀ u ∈ joiners G s σ, ¬ G.Adj u v}

/-- One phase of Luby's algorithm: draw a uniform ranking and take the step. -/
noncomputable def phase (s : State V) : ProbComp (State V) := do
  let σ ← ProbComp.uniform (Ranking V)
  return step G s σ

/-- The initial state: nothing chosen, every vertex live. -/
@[expose] def init : State V := ⟨∅, univ⟩

/-- `k` phases of Luby's algorithm from the initial state. -/
noncomputable def run (k : ℕ) : ProbComp (State V) :=
  OracleComp.iterate k (phase G) init

/-- The set chosen by `k` phases of Luby's algorithm. -/
noncomputable def lubyMIS (k : ℕ) : ProbComp (Finset V) :=
  State.chosen <$> run G k

/-- The law of `lubyMIS`: pushing `run G k` forward along `State.chosen`. -/
theorem eval_lubyMIS (k : ℕ) :
    ProbComp.eval (lubyMIS G k) = (ProbComp.eval (run G k)).map State.chosen :=
  ProbComp.eval_map _ _

theorem run_zero : run G 0 = pure (init : State V) := by
  simp only [run, OracleComp.iterate_zero]

theorem run_succ (k : ℕ) : run G (k + 1) = run G k >>= phase G := by
  simp only [run, OracleComp.iterate_succ]

theorem mem_joiners {s : State V} {σ : Ranking V} {v : V} :
    v ∈ joiners G s σ ↔ v ∈ s.live ∧ ∀ w ∈ s.live, G.Adj v w → σ v < σ w := by
  simp only [joiners, mem_filter]

theorem step_chosen (s : State V) (σ : Ranking V) :
    (step G s σ).chosen = s.chosen ∪ joiners G s σ := rfl

theorem mem_step_live {s : State V} {σ : Ranking V} {v : V} :
    v ∈ (step G s σ).live ↔
      v ∈ s.live ∧ v ∉ joiners G s σ ∧ ∀ u ∈ joiners G s σ, ¬ G.Adj u v := by
  simp only [step, mem_filter]

theorem step_live_subset (s : State V) (σ : Ranking V) : (step G s σ).live ⊆ s.live :=
  fun _ hv => ((mem_step_live G).1 hv).1

/-- The law of one phase: the step under a uniform ranking. -/
theorem eval_phase (s : State V) :
    ProbComp.eval (phase G s) =
      (Probability.PMF.uniformOfFintype (Ranking V)).map (step G s) := by
  simp [phase, ProbComp.eval_uniform, PMF.map]

/-! ### Correctness -/

/-- The invariant of Luby's algorithm. -/
structure Invariant (s : State V) : Prop where
  /-- The chosen vertices are independent. -/
  isIndepSet : G.IsIndepSet (s.chosen : Set V)
  /-- A live vertex is neither chosen nor adjacent to a chosen vertex. -/
  disjoint : ∀ v ∈ s.live, ∀ u ∈ s.chosen, ¬ G.Adj u v ∧ u ≠ v
  /-- A vertex that is not live is chosen or adjacent to a chosen vertex. -/
  dominated : ∀ v, v ∉ s.live → v ∈ s.chosen ∨ ∃ u ∈ s.chosen, G.Adj u v

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem invariant_init : Invariant G (init : State V) :=
  ⟨by simp [init], by simp [init], by simp [init]⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Adding an independent subset `J ⊆ s.live` of joiners to `s.chosen` and removing `J` and its
neighbours from `s.live` preserves `Invariant`. -/
theorem Invariant.of_joiners {s : State V} (h : Invariant G s) {J : Finset V}
    [DecidablePred fun v => v ∉ J ∧ ∀ u ∈ J, ¬ G.Adj u v]
    (hJ_live : J ⊆ s.live) (hJ_ind : G.IsIndepSet (J : Set V)) :
    Invariant G ⟨s.chosen ∪ J, {v ∈ s.live | v ∉ J ∧ ∀ u ∈ J, ¬ G.Adj u v}⟩ := by
  obtain ⟨hi, hd, hdom⟩ := h
  exact ⟨fun _ _ _ _ _ ha => by grind [Set.Pairwise, ha.symm],
    fun _ _ _ _ => by grind, fun _ _ => by grind⟩

attribute [local grind =] liveGraph_adj mem_joiners mem_step_live

/-- A phase preserves the invariant, whatever the ranking. -/
theorem Invariant.step {s : State V} (h : Invariant G s) (σ : Ranking V) :
    Invariant G (LubyMIS.step G s σ) :=
  h.of_joiners G (fun _ _ => by grind) fun _ _ _ _ _ ha => by grind [ha.symm]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A chosen set satisfying the invariant is maximal exactly when no vertex is live. -/
theorem Invariant.maximal_iff {s : State V} (h : Invariant G s) :
    Maximal G.IsIndepSet (s.chosen : Set V) ↔ s.live = ∅ :=
  ⟨fun hmax => eq_empty_iff_forall_notMem.2 fun v hv => (h.disjoint v hv v (hmax.2
      (Set.pairwise_insert.2 ⟨h.isIndepSet, fun _ _ _ => by grind [h.disjoint, G.adj_comm]⟩)
      (Set.subset_insert _ _) (Set.mem_insert v _))).2 rfl,
    fun _ => ⟨h.isIndepSet, fun _ _ _ w _ => by grind [Set.Pairwise, h.dominated w, G.ne_of_adj]⟩⟩

/-- Every possible state after any number of phases satisfies the invariant. -/
theorem invariant_of_mem_support_run {k : ℕ} {s : State V}
    (hs : s ∈ (ProbComp.eval (run G k)).support) : Invariant G s :=
  ProbComp.iterate_invariant k (phase G) init (fun _ s => Invariant G s) (invariant_init G)
    (fun _ _ s hs next hnext => by
      supp_cases hnext [eval_phase] with ⟨σ, rfl⟩
      exact hs.step G σ) s hs

/-- Each phase with a live vertex removes at least one live vertex: the live vertex of least rank
joins. -/
theorem card_step_live_lt {s : State V} (hs : s.live.Nonempty) (σ : Ranking V) :
    (step G s σ).live.card < s.live.card := by
  obtain ⟨v, hv, hmin⟩ := s.live.exists_min_image σ hs
  exact card_lt_card ⟨step_live_subset G s σ, fun h => by grind [h hv, G.ne_of_adj, σ.injective]⟩

/-- **Las Vegas correctness.** After `k ≥ card V` phases, every possible output is a maximal
independent set. -/
theorem maximal_of_mem_support_lubyMIS {k : ℕ} (hk : Fintype.card V ≤ k) {S : Finset V}
    (hS : S ∈ (ProbComp.eval (lubyMIS G k)).support) :
    Maximal G.IsIndepSet (S : Set V) := by
  supp_cases hS [lubyMIS] with ⟨s, hs, rfl⟩
  have := ProbComp.iterate_invariant k (phase G) init
    (fun i s => s.live.card ≤ Fintype.card V - i) (by simp [init])
    (fun _ _ s hs _ hnext => by
      supp_cases hnext [eval_phase] with ⟨σ, rfl⟩
      exact s.live.eq_empty_or_nonempty.elim
        (fun he => by grind [card_le_card (step_live_subset G s σ)])
        (fun hne => by grind [card_step_live_lt G hne σ])) s hs
  exact (invariant_of_mem_support_run G hs).maximal_iff.2 (card_eq_zero.1 (by omega))

/-- **Independence.** After any number of phases, every possible output is an independent set. -/
theorem isIndepSet_of_mem_support_lubyMIS {k : ℕ} {S : Finset V}
    (hS : S ∈ (ProbComp.eval (lubyMIS G k)).support) : G.IsIndepSet (S : Set V) := by
  supp_cases hS [lubyMIS] with ⟨s, hs, rfl⟩
  exact (invariant_of_mem_support_run G hs).isIndepSet

/-! ### Random rankings -/

/-- In a uniform ranking, each vertex of a nonempty set `S` is the least of `S` with probability
`1 / |S|`: exactly `(card V)! / |S|` rankings put `u` first among `S`. -/
theorem card_filter_least_mul_card {S : Finset V} {u : V} (hu : u ∈ S) :
    (univ.filter fun σ : Ranking V => ∀ w ∈ S, w ≠ u → σ u < σ w).card * S.card =
      Fintype.card (Ranking V) :=
  Cslib.Probability.card_filter_least_mul_card hu

/-! ### Progress -/

section Progress

variable (s : State V)

/-- The per-vertex accounting of [Wattenhofer2016], Lemma 7.14: if some live neighbour `u` of a
live vertex `v` ranks least on `N(u) ∪ N(v)`, then `u` joins and `v` loses all its live edges, and
at most one neighbour can rank least there. -/
private theorem degree_step_add_le (σ : Ranking V) (v : V) :
    (liveGraph G (step G s σ).live).degree v +
        ∑ u ∈ (liveGraph G s.live).neighborFinset v,
          (if ∀ w ∈ (liveGraph G s.live).neighborFinset u ∪ (liveGraph G s.live).neighborFinset v,
              w ≠ u → σ u < σ w then (liveGraph G s.live).degree v else 0) ≤
      (liveGraph G s.live).degree v := by
  set H := liveGraph G s.live
  set W : V → Prop := fun u => ∀ w ∈ H.neighborFinset u ∪ H.neighborFinset v, w ≠ u → σ u < σ w
  by_cases hex : ∃ u ∈ H.neighborFinset v, W u
  · obtain ⟨u, hu, hW⟩ := hex
    have hJ : u ∈ joiners G s σ := by grind [SimpleGraph.mem_neighborFinset, G.ne_of_adj]
    have hdeg0 : (liveGraph G (step G s σ).live).degree v = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
      grind [SimpleGraph.mem_neighborFinset, ((SimpleGraph.mem_neighborFinset ..).1 hu).1.symm]
    rw [hdeg0, zero_add, sum_eq_single_of_mem u hu, ite_eq_left hW]
    exact fun u' hu'' hne => ite_eq_right fun hW' =>
      lt_asymm (hW u' (mem_union_right _ hu'') hne) (hW' u (mem_union_right _ hu) hne.symm)
  · rw [sum_eq_zero fun u hu => ite_eq_right fun hW => hex ⟨u, hu, hW⟩, add_zero,
      ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact card_le_card fun _ _ => by grind [SimpleGraph.mem_neighborFinset, step_live_subset]

/-- **Edge removal** ([Wattenhofer2016], Lemma 7.14), counting form: summed over all rankings, a
phase keeps at most half of the live edges. -/
theorem two_mul_sum_liveEdges_step_le :
    2 * ∑ σ : Ranking V, liveEdges G (step G s σ) ≤
      Fintype.card (Ranking V) * liveEdges G s := by
  have hsum := sum_le_sum fun σ (_ : σ ∈ univ) =>
    sum_le_sum fun v (_ : v ∈ univ) => degree_step_add_le G s σ v
  set H := liveGraph G s.live
  set N := Fintype.card (Ranking V)
  set a : V → V → ℕ := fun u v => (univ.filter fun σ : Ranking V =>
    ∀ w ∈ H.neighborFinset u ∪ H.neighborFinset v, w ≠ u → σ u < σ w).card
  simp only [liveEdges, sum_add_distrib, SimpleGraph.sum_degrees_eq_twice_card_edges, ← mul_sum,
    sum_const, card_univ, smul_eq_mul] at hsum ⊢
  rw [show (∑ σ : Ranking V, ∑ v, ∑ u ∈ H.neighborFinset v, _) =
      ∑ v, ∑ u ∈ H.neighborFinset v, a u v * H.degree v by
    sum_ring [a, Finset.card_filter, ite_mul, one_mul, zero_mul]] at hsum
  have hcard {u v} (huv : H.Adj u v) : a u v * (H.neighborFinset u ∪ H.neighborFinset v).card = N :=
    card_filter_least_mul_card (mem_union_right _ ((SimpleGraph.mem_neighborFinset ..).2 huv.symm))
  have hsym {u v} (huv : H.Adj u v) : a u v = a v u := Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_eq Fintype.card_pos (hcard huv).symm))
    ((hcard huv).trans <| by rw [union_comm, hcard huv.symm])
  have hsw : ∑ v, ∑ u ∈ H.neighborFinset v, a u v * H.degree u =
      ∑ v, ∑ u ∈ H.neighborFinset v, a u v * H.degree v := by
    simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter]
    exact sum_comm.trans <| sum_congr rfl fun v _ => sum_congr rfl fun u _ =>
      ite_congr (propext (H.adj_comm u v)) (fun h => by rw [hsym h]) fun _ => rfl
  have h2 : 2 * (N * H.edgeFinset.card) ≤ 2 * ∑ v, ∑ u ∈ H.neighborFinset v, a u v * H.degree v :=
    (by simp [SimpleGraph.card_neighborFinset_eq_degree, ← sum_mul,
        H.sum_degrees_eq_twice_card_edges, mul_assoc, mul_comm N] :
      2 * (N * H.edgeFinset.card) = ∑ v, ∑ _u ∈ H.neighborFinset v, N).trans_le <|
    (sum_le_sum fun v _ => sum_le_sum fun u hu =>
      (hcard ((SimpleGraph.mem_neighborFinset ..).1 hu).symm).symm.le.trans <|
        Nat.mul_le_mul_left _ (card_union_le (H.neighborFinset u) _)).trans_eq <| by
      simp only [SimpleGraph.card_neighborFinset_eq_degree, mul_add, sum_add_distrib, hsw, two_mul]
  linarith

/-- **Edge removal** ([Wattenhofer2016], Lemma 7.14): one phase of Luby's algorithm keeps at most
half of the live edges in expectation. -/
theorem two_mul_expect_liveEdges_phase_le :
    2 * ∑' t, ProbComp.eval (phase G s) t * (liveEdges G t : ℝ≥0∞) ≤ liveEdges G s := by
  simp only [eval_phase, Probability.PMF.tsum_map_mul, tsum_fintype,
    Probability.PMF.uniformOfFintype_apply, ← Finset.mul_sum, mul_left_comm]
  rw [ENNReal.inv_mul_le_iff (by simp [Fintype.card_ne_zero]) (by simp)]
  exact_mod_cast two_mul_sum_liveEdges_step_le G s

end Progress

/-! ### Round bounds -/

theorem liveEdges_init : liveEdges G (init : State V) = G.edgeFinset.card :=
  congrArg card <| ext fun e => by
    simpa only [SimpleGraph.mem_edgeFinset] using Sym2.ind (fun _ _ => by simp [init]) e

/-- After `k` phases the expected number of live edges is at most `|E| / 2 ^ k`. -/
theorem two_pow_mul_expect_liveEdges_run_le (k : ℕ) :
    2 ^ k * ∑' t, ProbComp.eval (run G k) t * (liveEdges G t : ℝ≥0∞) ≤ G.edgeFinset.card := by
  simpa only [run, ProbComp.expect, one_pow, one_mul, liveEdges_init] using
    ProbComp.pow_mul_expect_iterate_le (c := 2) (d := 1) (phase G) init (fun t => ↑(liveEdges G t))
      (fun a => (two_mul_expect_liveEdges_phase_le G a).trans_eq (one_mul _).symm) k

/-- With no live edge left, the next phase makes every live vertex join, and none stays live. -/
theorem live_step_eq_empty {s : State V} (h : liveEdges G s = 0) (σ : Ranking V) :
    (step G s σ).live = ∅ := by
  rw [liveEdges, card_eq_zero, SimpleGraph.edgeFinset_eq_empty] at h
  have : ∀ u ∈ s.live, ∀ w ∈ s.live, ¬ G.Adj u w := fun _ hu _ hw ha => h.le ⟨ha, hu, hw⟩
  exact eq_empty_iff_forall_notMem.2 fun _ _ => by grind

/-- **Round bound.** After `k + 1` phases, some vertex is still live with probability at most
`|E| / 2 ^ k` (Markov's inequality for the live edges after `k` phases). -/
theorem two_pow_mul_toOuterMeasure_live_nonempty_le (k : ℕ) :
    2 ^ k * (ProbComp.eval (run G (k + 1))).toOuterMeasure {s | s.live.Nonempty} ≤
      G.edgeFinset.card := by
  rw [run_succ, ProbComp.eval_bind]
  refine (mul_le_mul_right (Probability.PMF.toOuterMeasure_bind_le_tsum_nat _ _ _
    (liveEdges G) fun a _ h0 b hb => ?_) _).trans (two_pow_mul_expect_liveEdges_run_le G k)
  supp_cases hb [eval_phase] with ⟨σ, rfl⟩
  simp [live_step_eq_empty G h0 σ]

/-- **High-probability round bound.** If `|E| ≤ 2 ^ m`, then after `m + t + 1` phases the chosen
set fails to be a maximal independent set with probability at most `2 ^ (-t)`. -/
theorem toOuterMeasure_not_maximal_lubyMIS_le {m : ℕ} (hm : G.edgeFinset.card ≤ 2 ^ m) (t : ℕ) :
    (ProbComp.eval (lubyMIS G (m + t + 1))).toOuterMeasure
        {S | ¬ Maximal G.IsIndepSet (S : Set V)} ≤ (2 ^ t)⁻¹ := by
  rw [lubyMIS, ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono (t := {s | s.live.Nonempty}) _ fun s ⟨hs, hsupp⟩ =>
    ne_empty_iff_nonempty.1 <| (invariant_of_mem_support_run G hsupp).maximal_iff.not.1 hs).trans ?_
  rw [← one_div, ← ENNReal.mul_div_mul_left 1 (2 ^ t) (c := (2 : ℝ≥0∞) ^ m) (by simp) (by simp),
    mul_one, ← pow_add, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm]
  exact (two_pow_mul_toOuterMeasure_live_nonempty_le G (m + t)).trans (by exact_mod_cast hm)

/-- The success form: if `|E| ≤ 2 ^ m`, then after `m + t + 1` phases the output is a maximal
independent set with probability at least `1 - 2 ^ (-t)`. -/
theorem one_sub_le_toOuterMeasure_maximal_lubyMIS {m : ℕ} (hm : G.edgeFinset.card ≤ 2 ^ m)
    (t : ℕ) :
    1 - (2 ^ t)⁻¹ ≤ (ProbComp.eval (lubyMIS G (m + t + 1))).toOuterMeasure
        {S | Maximal G.IsIndepSet (S : Set V)} :=
  Probability.PMF.one_sub_le_toOuterMeasure_of_compl_le _ _
    (toOuterMeasure_not_maximal_lubyMIS_le G hm t)

/-- The success form with `m = ⌈log₂ |E|⌉`: `⌈log₂ |E|⌉ + t + 1` phases suffice. -/
theorem one_sub_le_toOuterMeasure_maximal_lubyMIS_clog (t : ℕ) :
    1 - (2 ^ t)⁻¹ ≤ (ProbComp.eval
        (lubyMIS G (Nat.clog 2 G.edgeFinset.card + t + 1))).toOuterMeasure
        {S | Maximal G.IsIndepSet (S : Set V)} :=
  one_sub_le_toOuterMeasure_maximal_lubyMIS G (Nat.le_pow_clog one_lt_two _) t

omit [DecidableEq V] in
/-- A graph on `n` vertices has at most `2 ^ (2 ⌈log₂ n⌉)` edges. -/
theorem card_edgeFinset_le_two_pow_two_mul_clog :
    G.edgeFinset.card ≤ 2 ^ (2 * Nat.clog 2 (Fintype.card V)) :=
  ((G.card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) 2)).trans_eq (by rw [← pow_mul, mul_comm])

/-- The success form in terms of the number `n` of vertices: `2 ⌈log₂ n⌉ + t + 1` phases
suffice. -/
theorem one_sub_le_toOuterMeasure_maximal_lubyMIS_card (t : ℕ) :
    1 - (2 ^ t)⁻¹ ≤ (ProbComp.eval
        (lubyMIS G (2 * Nat.clog 2 (Fintype.card V) + t + 1))).toOuterMeasure
        {S | Maximal G.IsIndepSet (S : Set V)} :=
  one_sub_le_toOuterMeasure_maximal_lubyMIS G (card_edgeFinset_le_two_pow_two_mul_clog G) t

/-- **With high probability.** On a nonempty graph (`[Nonempty V]`), after
`(c + 2) ⌈log₂ n⌉ + 1` phases, the output fails to be a maximal independent set with probability
at most `n ^ (-c)`. -/
-- Nonemptiness excludes the vacuous `V = Empty` (`0⁻¹ = ⊤`) case; the `ℝ≥0∞` bound holds
-- algebraically without it.
@[nolint unusedArguments]
theorem toOuterMeasure_not_maximal_lubyMIS_le_inv_pow [Nonempty V] (c : ℕ) :
    (ProbComp.eval (lubyMIS G ((c + 2) * Nat.clog 2 (Fintype.card V) + 1))).toOuterMeasure
        {S | ¬ Maximal G.IsIndepSet (S : Set V)} ≤ ((Fintype.card V : ℝ≥0∞) ^ c)⁻¹ :=
  (by ring : (c + 2) * Nat.clog 2 (Fintype.card V) + 1 =
      2 * Nat.clog 2 (Fintype.card V) + c * Nat.clog 2 (Fintype.card V) + 1) ▸
    (toOuterMeasure_not_maximal_lubyMIS_le G (card_edgeFinset_le_two_pow_two_mul_clog G) _).trans
      (ENNReal.inv_le_inv.2 <| (pow_le_pow_left
        (by exact_mod_cast Nat.le_pow_clog one_lt_two _) c).trans_eq (pow_mul' _ _ _).symm)

end Cslib.Algorithms.Lean.LubyMIS
