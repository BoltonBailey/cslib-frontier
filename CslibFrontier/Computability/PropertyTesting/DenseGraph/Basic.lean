/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.Semantics
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
public import Mathlib.Order.SymmDiff
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SymmDiff
import CslibFrontier.Tactic.LinarithCast

/-!
# Property testing in the dense graph model

In the dense graph model of [Goldreich, Goldwasser and Ron][GoldreichGoldwasserRon1998] a tester
for graphs on the vertex set `Fin n` accesses the graph only through its adjacency matrix: it asks
whether two vertices are adjacent and receives one bit [Goldreich, Chapter 8][Goldreich2017].
Here a tester is a probabilistic oracle program (`Tester n`, a `ProbOracleComp`) that tosses
private coins and asks vertex-pair queries adaptively; it runs against the deterministic adjacency
oracle of the graph (`adjOracle`), and `acceptProb T G` is the probability that it outputs
`true`.

The distance between two graphs on the same finite vertex set is the number of vertex pairs on
which they differ (`editDist`, the number of edges of their symmetric difference). A graph is
`ε`-far from a property `P` when every graph with property `P` differs from it in more than `ε n²`
pairs (`IsFar`). Goldreich normalizes by the `n²` ordered entries of the adjacency matrix, each
changed pair accounting for two entries, so his distance `ε` corresponds to `IsFar G P (ε / 2)`
here. A
*one-sided tester* (`IsOneSidedTester`) makes at most `q` queries on every run, accepts every graph
with the property with probability one and accepts every `ε`-far graph with probability at most
`1 / 3`; a family of properties is `OneSidedTestable` with query bound `q` if every proximity
`ε > 0` and every number of vertices admits a one-sided tester with `q ε` queries, independent
of `n`. Goldreich restricts property testing to graph properties that are invariant under graph
isomorphism. The definitions `IsOneSidedTester` and `OneSidedTestable` here do not require
isomorphism invariance, allowing arbitrary predicates `P : SimpleGraph (Fin n) → Prop`; this is
a harmless generalization that specializes to isomorphism-invariant properties.

The far notion is related to Mathlib's deletion distance: an `ε`-far graph is
`ε n²`-delete-far (`IsFar.deleteFar`), in particular `ε`-far from triangle-free in the sense of
`SimpleGraph.FarFromTriangleFree` (`IsFar.farFromTriangleFree`); conversely, for a property that is
closed under taking subgraphs, deletion distance more than `ε n²` implies `ε`-far
(`isFar_of_deleteFar`, `isFar_of_farFromTriangleFree`).

Repetition (`OracleComp.repeatAll`) runs independent copies of a tester and accepts when all of them
accept; its acceptance probability is the power of the single-run acceptance probability
(`acceptProb_repeatAll`). This turns a perfectly complete `q`-query test that rejects far graphs
with probability at least `δ` into a one-sided tester after `k` runs with `2 ≤ δ k`
(`isOneSidedTester_repeatAll`).

This file bounds queries only; it makes no claim about running time.

## Main definitions

* `Cslib.DenseGraphTesting.Tester`: probabilistic oracle programs asking vertex-pair queries.
* `Cslib.DenseGraphTesting.acceptProb`: the acceptance probability of a tester on a graph.
* `Cslib.DenseGraphTesting.editDist`: the number of vertex pairs on which two graphs differ.
* `Cslib.DenseGraphTesting.IsFar`: `ε`-far from a property, relative to `n²`.
* `Cslib.DenseGraphTesting.IsOneSidedTester`: one-sided testers with a worst-case query bound.
* `Cslib.DenseGraphTesting.OneSidedTestable`: testability with a query bound depending only on
  the proximity parameter.

## Main results

* `Cslib.DenseGraphTesting.IsFar.deleteFar`, `IsFar.farFromTriangleFree`,
  `isFar_of_deleteFar`, `isFar_of_farFromTriangleFree`: comparison with Mathlib's deletion
  distance.
* `Cslib.DenseGraphTesting.acceptProb_repeatAll`, `isQueryBounded_repeatAll`: repetition with
  `OracleComp.repeatAll` multiplies acceptance probabilities and query bounds.
* `Cslib.DenseGraphTesting.isOneSidedTester_repeatAll`: amplification of a perfectly complete
  test.

## References

* [O. Goldreich, S. Goldwasser, D. Ron, *Property testing and its connection to learning and
  approximation*][GoldreichGoldwasserRon1998]
* [O. Goldreich, *Introduction to Property Testing*][Goldreich2017]
-/

public section

namespace Cslib.DenseGraphTesting

open SimpleGraph Finset

/-- Vertex-pair queries: the query `(u, v)` is answered by one bit, whether `u` and `v` are
adjacent. -/
abbrev pairSpec (V : Type) : V × V → Type := fun _ => Bool

/-- A tester for graphs on `Fin n`: a probabilistic oracle program that asks vertex-pair queries
and outputs `true` (accept) or `false` (reject). -/
abbrev Tester (n : ℕ) : Type := ProbOracleComp (pairSpec (Fin n)) Bool

open Classical in
/-- The adjacency oracle of a graph: it answers the query `(u, v)` deterministically with whether
`u` and `v` are adjacent. -/
noncomputable def adjOracle {V : Type} (G : SimpleGraph V) : (q : V × V) → PMF (pairSpec V q) :=
  fun (u, v) => PMF.pure (decide (G.Adj u v))

/-- The probability that the tester `T` accepts the graph `G`, with its coins uniform and its
queries answered by the adjacency oracle of `G`. -/
noncomputable def acceptProb {n : ℕ} (T : Tester n) (G : SimpleGraph (Fin n)) : ℝ :=
  (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (adjOracle G)) T true).toReal

/-- Unfolding lemma for `acceptProb`. -/
theorem acceptProb_eq {n : ℕ} (T : Tester n) (G : SimpleGraph (Fin n)) :
    acceptProb T G =
      (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (adjOracle G)) T
        true).toReal := by
  rw [acceptProb]

/-- The adjacency oracle answers the query `(u, v)` with the adjacency bit. -/
theorem adjOracle_apply {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjOracle G (u, v) = PMF.pure (decide (G.Adj u v)) := by
  rw [adjOracle]
  congr

/-- The edit distance of two graphs on the same finite vertex set: the number of vertex pairs that
are an edge of exactly one of them. The finite vertex type ensures that `Nat.card` counts differing
pairs rather than returning `0` on an infinite symmetric difference. -/
-- Finiteness restricts the public domain; `Nat.card` itself does not require it.
@[nolint unusedArguments]
noncomputable def editDist {V : Type*} [Finite V] (G H : SimpleGraph V) : ℕ :=
  Nat.card (symmDiff G H).edgeSet

/-- `G` is `ε`-far from the property `P`: every graph with property `P` differs from `G` in more
than `ε n²` vertex pairs, where `n` is the number of vertices. -/
def IsFar {V : Type*} [Fintype V] (G : SimpleGraph V) (P : SimpleGraph V → Prop) (ε : ℝ) :
    Prop :=
  ∀ H, P H → ε * (Fintype.card V ^ 2 : ℕ) < editDist G H

/-- `T` is a one-sided tester for the property `P` of graphs on `Fin n` with proximity `ε` and
query bound `q`: every run asks at most `q` vertex-pair queries, every graph with property `P` is
accepted with probability one, and every graph `ε`-far from `P` is accepted with probability at
most `1 / 3`. The property `P` need not be isomorphism-invariant: this generalizes Goldreich's
definition, which restricts to invariant graph properties. -/
structure IsOneSidedTester {n : ℕ} (T : Tester n) (P : SimpleGraph (Fin n) → Prop) (ε : ℝ)
    (q : ℕ) : Prop where
  /-- Every run of the tester asks at most `q` vertex-pair queries. -/
  queryBounded : ProbOracleComp.IsQueryBounded T q
  /-- Perfect completeness: graphs with the property are always accepted. -/
  accept : ∀ G, P G → acceptProb T G = 1
  /-- Soundness: graphs `ε`-far from the property are accepted with probability at most
  `1 / 3`. -/
  reject : ∀ G, IsFar G P ε → acceptProb T G ≤ 1 / 3

/-- The family of graph properties `P n` (one for each number `n` of vertices) is one-sided
testable with query bound `q`: for every proximity `ε > 0` and every `n` there is a one-sided
tester for `P n` with proximity `ε` asking at most `q ε` queries, a bound independent of `n`.
This is nonuniform query complexity in both `n` and `ε`. No algorithm generating the testers
is required. In particular an arbitrary property of the vertex count alone needs no queries.
The properties `P n` need not be isomorphism-invariant. -/
def OneSidedTestable (P : ∀ n, SimpleGraph (Fin n) → Prop) (q : ℝ → ℕ) : Prop :=
  ∀ ε, 0 < ε → ∀ n, ∃ T : Tester n, IsOneSidedTester T (P n) ε (q ε)

theorem isFar_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {P : SimpleGraph V → Prop}
    {ε : ℝ} : IsFar G P ε ↔ ∀ H, P H → ε * (Fintype.card V ^ 2 : ℕ) < editDist G H :=
  Iff.rfl

theorem oneSidedTestable_iff {P : ∀ n, SimpleGraph (Fin n) → Prop} {q : ℝ → ℕ} :
    OneSidedTestable P q ↔ ∀ ε, 0 < ε → ∀ n, ∃ T : Tester n, IsOneSidedTester T (P n) ε (q ε) :=
  Iff.rfl

/-! ### Edit distance -/

section EditDist

variable {V : Type*}

@[simp]
theorem editDist_eq_zero [Finite V] {G H : SimpleGraph V} : editDist G H = 0 ↔ G = H := by
  rw [editDist, Nat.card_coe_set_eq, Set.ncard_eq_zero (hs := Set.toFinite _),
    SimpleGraph.edgeSet_eq_empty, symmDiff_eq_bot]

@[simp]
theorem editDist_self [Finite V] (G : SimpleGraph V) : editDist G G = 0 :=
  editDist_eq_zero.2 rfl

theorem editDist_comm [Finite V] (G H : SimpleGraph V) : editDist G H = editDist H G := by
  rw [editDist, editDist, symmDiff_comm]

theorem editDist_triangle [Finite V] (G H K : SimpleGraph V) :
    editDist G K ≤ editDist G H + editDist H K := by
  rw [editDist, editDist, editDist, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Cslib.ForMathlib.SimpleGraph.edgeSet_symmDiff, Cslib.ForMathlib.SimpleGraph.edgeSet_symmDiff,
    Cslib.ForMathlib.SimpleGraph.edgeSet_symmDiff]
  exact (Set.ncard_le_ncard (symmDiff_triangle G.edgeSet H.edgeSet K.edgeSet)
    (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-- Relabelling both graphs by the same bijection preserves their edit distance. -/
theorem editDist_comap_equiv [Finite V] {W : Type*} [Finite W] (e : V ≃ W) (G H : SimpleGraph W) :
    editDist (G.comap e) (H.comap e) = editDist G H := by
  have h : symmDiff (G.comap e) (H.comap e) = (symmDiff G H).comap e := by
    ext a b
    simp [Cslib.ForMathlib.SimpleGraph.symmDiff_adj]
  rw [editDist, editDist, h]
  exact Nat.card_congr (Iso.comap e (symmDiff G H)).mapEdgeSet

/-- On a finite vertex set the edit distance is the size of the symmetric difference of the edge
sets. -/
theorem editDist_eq_card [Fintype V] [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : editDist G H = #(symmDiff G.edgeFinset H.edgeFinset) := by
  rw [editDist, Nat.card_coe_set_eq, Cslib.ForMathlib.SimpleGraph.edgeSet_symmDiff,
    ← SimpleGraph.coe_edgeFinset, ← SimpleGraph.coe_edgeFinset, ← Finset.coe_symmDiff,
    Set.ncard_coe_finset]

/-- Deleting a set `s` of edges of `G` changes exactly the pairs in `s`. -/
theorem editDist_deleteEdges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset (Sym2 V)} (hs : s ⊆ G.edgeFinset) : editDist G (G.deleteEdges s) = #s := by
  have he : (symmDiff G (G.deleteEdges s)).edgeSet = s := by
    rw [Cslib.ForMathlib.SimpleGraph.edgeSet_symmDiff, SimpleGraph.edgeSet_deleteEdges]
    ext e
    have := @hs e
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Finset.mem_coe, SimpleGraph.mem_edgeFinset]
      at this ⊢
    tauto
  rw [editDist, he, Nat.card_coe_set_eq, Set.ncard_coe_finset]

end EditDist

/-! ### Far graphs and deletion distance -/

section Far

variable {V : Type*} [Fintype V]

/-- A graph with property `P` is not `ε`-far from `P` for any `ε ≥ 0`. -/
theorem not_isFar_of_property {G : SimpleGraph V} {P : SimpleGraph V → Prop} (hG : P G) {ε : ℝ}
    (hε : 0 ≤ ε) : ¬ IsFar G P ε := fun h => by
  have h₁ := h G hG
  rw [editDist_self, Nat.cast_zero] at h₁
  have h₂ : (0 : ℝ) ≤ ε * (Fintype.card V ^ 2 : ℕ) := by positivity
  linarith

variable {G : SimpleGraph V} [DecidableRel G.Adj] {P : SimpleGraph V → Prop}

/-- An `ε`-far graph is `ε n²`-delete-far: at least `ε n²` edges must be deleted to reach the
property. -/
theorem IsFar.deleteFar {ε : ℝ} (h : IsFar G P ε) :
    G.DeleteFar P (ε * (Fintype.card V ^ 2 : ℕ)) := fun _ hs hP =>
  (editDist_deleteEdges G hs ▸ h _ hP).le

/-- A graph `ε`-far from triangle-free is `ε`-far from triangle-free in the sense of Mathlib's
triangle removal lemma. -/
theorem IsFar.farFromTriangleFree {ε : ℝ} (h : IsFar G (fun H => H.CliqueFree 3) ε) :
    G.FarFromTriangleFree ε :=
  h.deleteFar

/-- For a property closed under taking subgraphs, more than `ε n²` deletion distance implies
`ε`-far: the edges of `G` that a graph `H` with the property lacks can be deleted from `G`, and
the result is a subgraph of `H`. -/
theorem isFar_of_deleteFar (hP : ∀ ⦃H H' : SimpleGraph V⦄, H ≤ H' → P H' → P H) {ε r : ℝ}
    (h : G.DeleteFar P r) (hr : ε * (Fintype.card V ^ 2 : ℕ) < r) : IsFar G P ε := by
  intro H hH
  classical
  have h₁ := h (s := G.edgeFinset \ H.edgeFinset) Finset.sdiff_subset <| hP (fun u v huv => by
    obtain ⟨hG, hn⟩ := SimpleGraph.deleteEdges_adj.mp huv
    exact Classical.byContradiction fun hH' => hn (by simp [hG, hH'])) hH
  rw [editDist_eq_card]
  cast_linarith [Finset.card_le_card (s := G.edgeFinset \ H.edgeFinset) fun _ he =>
    Finset.mem_symmDiff.mpr (.inl (Finset.mem_sdiff.mp he))]

/-- On a nonempty vertex set, being `ε'`-far from triangle-free in the sense of Mathlib implies
being `ε`-far from triangle-free for every `ε < ε'`. -/
theorem isFar_of_farFromTriangleFree [Nonempty V] {ε ε' : ℝ} (h : G.FarFromTriangleFree ε')
    (hεε' : ε < ε') : IsFar G (fun H => H.CliqueFree 3) ε := by
  refine isFar_of_deleteFar (fun _ _ hle hH' => hH'.anti hle) h ?_
  cast_nlinarith [Nat.pow_pos (n := 2) (Fintype.card_pos (α := V))]

end Far

/-! ### Queries and repetition -/

/-- Ask whether the vertices `u` and `v` are adjacent. -/
def queryAdj {n : ℕ} (u v : Fin n) : ProbOracleComp (pairSpec (Fin n)) Bool :=
  ProbOracleComp.query (u, v)

/-- The adjacency oracle answers a pair query with the adjacency bit. -/
theorem evalWith_queryAdj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (adjOracle G))
      (queryAdj u v) = PMF.pure (decide (G.Adj u v)) := by
  rw [queryAdj, ProbOracleComp.query, OracleComp.evalWith_query]
  simp only [OracleComp.sumHandler, adjOracle]
  congr

theorem isQueryBounded_queryAdj {n : ℕ} (u v : Fin n) :
    ProbOracleComp.IsQueryBounded (queryAdj u v) 1 :=
  ProbOracleComp.IsQueryBounded.query _

theorem acceptProb_nonneg {n : ℕ} (T : Tester n) (G : SimpleGraph (Fin n)) :
    0 ≤ acceptProb T G :=
  ENNReal.toReal_nonneg

@[simp]
theorem acceptProb_pure {n : ℕ} (b : Bool) (G : SimpleGraph (Fin n)) :
    acceptProb (pure b : Tester n) G = if b then 1 else 0 := by
  cases b <;> simp [acceptProb]

/-- Nonuniformity permits every property of the vertex count alone, even for an undecidable
set of counts. The tester can hardcode the answer for its size. -/
theorem oneSidedTestable_of_size (U : Set ℕ) :
    OneSidedTestable (fun n _ => n ∈ U) (fun _ => 0) := by
  classical
  intro ε hε n
  refine ⟨pure (decide (n ∈ U)), .pure _ _, fun G hG => ?_, fun G hfar => ?_⟩
  · simp [hG]
  · have hn : n ∉ U := fun hn =>
      not_isFar_of_property (P := fun _ => n ∈ U) (G := G) hn hε.le hfar
    rw [acceptProb_pure, decide_eq_false hn, ite_eq_right (by decide)]
    positivity

/-- A one-sided tester never rejects a graph with the property. -/
theorem IsOneSidedTester.evalWith_false_eq_zero {n : ℕ} {P : SimpleGraph (Fin n) → Prop}
    {T : Tester n} {ε : ℝ} {q : ℕ} (hT : IsOneSidedTester T P ε q) {H : SimpleGraph (Fin n)}
    (hH : P H) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (adjOracle H)) T false = 0 := by
  have h := hT.accept H hH
  rw [acceptProb_eq, ENNReal.toReal_eq_one_iff, PMF.apply_eq_one_iff] at h
  rw [PMF.apply_eq_zero_iff, h]
  simp

/-- Independent repetition multiplies acceptance probabilities. -/
theorem acceptProb_repeatAll {n : ℕ} (T : Tester n) (G : SimpleGraph (Fin n)) (k : ℕ) :
    acceptProb (OracleComp.repeatAll T k) G = acceptProb T G ^ k :=
  OracleComp.evalWith_repeatAll_true_toReal _ T k

/-- `k` repetitions of a `q`-query tester ask at most `q k` queries. -/
theorem isQueryBounded_repeatAll {n : ℕ} {T : Tester n} {q : ℕ}
    (hT : ProbOracleComp.IsQueryBounded T q) (k : ℕ) :
    ProbOracleComp.IsQueryBounded (OracleComp.repeatAll T k) (q * k) := by
  induction k with
  | zero => exact .pure _ _
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (q * k)]
    refine hT.bind fun b => ?_
    cases b
    · exact OracleComp.IsCostBounded.pure _ _
    · exact ih

/-- Amplification: if the `q`-query tester `T` accepts every graph with property `P` with
probability one and accepts every `ε`-far graph with probability at most `1 - δ`, then `k`
independent repetitions with `2 ≤ δ k` form a one-sided tester with `q k` queries. -/
theorem isOneSidedTester_repeatAll {n : ℕ} {T : Tester n} {P : SimpleGraph (Fin n) → Prop}
    {ε δ : ℝ} {q k : ℕ} (hq : ProbOracleComp.IsQueryBounded T q)
    (hacc : ∀ G, P G → acceptProb T G = 1)
    (hrej : ∀ G, IsFar G P ε → acceptProb T G ≤ 1 - δ) (hk : 2 ≤ δ * k) :
    IsOneSidedTester (OracleComp.repeatAll T k) P ε (q * k) where
  queryBounded := isQueryBounded_repeatAll hq k
  accept G hG := by rw [acceptProb_repeatAll, hacc G hG, one_pow]
  reject G hG := by
    rw [acceptProb_repeatAll]
    exact Real.pow_le_one_third (acceptProb_nonneg T G) (hrej G hG) hk

end Cslib.DenseGraphTesting
