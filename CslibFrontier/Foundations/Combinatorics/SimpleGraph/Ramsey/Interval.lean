/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChordalDiracGavrilAndLovaszPerfectGraphs
public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.Basic

import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ErdosStoneMoonMoserAndCaroWei.CaroWei
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.IndepNum
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Graph Interval, Unit-Interval, and Cluster Ramsey Bounds

Original formalization of multi-graph Ramsey numbers for families of interval, unit-interval, and
cluster graphs: simultaneously avoiding homogeneous `M`-sets (subsets that are a clique or an
independent set in every graph of the family).

Reuses `Cslib.Combinatorics.ChordalAndPerfectGraphs.IsIntervalGraph` (integer interval intersection
graphs, which coincide with real interval graphs on finite vertex sets via endpoint rank
compression), Lovász's perfection product bound (`lovasz_isPerfect_iff_card_le`), Caro–Wei
(`caro_wei_le_maxIndepCard`), and Kőnig's bipartite matching–vertex-cover duality
(`exists_maxMatching_eq_minVertexCover`).

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.IsUnitIntervalGraph`: real unit-interval intersection graphs
  (`|c u - c v| ≤ 1`).
* `Cslib.ForMathlib.SimpleGraph.IsClusterGraph`: cluster (`P₃`-free / transitive-adjacency) graphs.
* `Cslib.ForMathlib.SimpleGraph.IsHomogeneousSet`,
  `Cslib.ForMathlib.SimpleGraph.HasNoHomogeneous`: simultaneous clique/independent homogeneity for
  a `Fin t`-indexed family of simple graphs on a shared vertex set.
* `Cslib.ForMathlib.SimpleGraph.intervalRamsey`,
  `Cslib.ForMathlib.SimpleGraph.unitIntervalRamsey`,
  `Cslib.ForMathlib.SimpleGraph.clusterRamsey`,
  `Cslib.ForMathlib.SimpleGraph.clusterIntervalRamsey`: maximum vertex count `N` admitting a family
  of the corresponding graph class on `Fin N` with no homogeneous `M`-set (`1 ≤ M` is genuine and
  attained, with `M = 1` attained at `N = 0`; `M = 0` is infeasible so `sSup ∅ = 0`).

## Main results

* `Cslib.ForMathlib.SimpleGraph.IsClusterGraph.isUnitIntervalGraph`,
  `Cslib.ForMathlib.SimpleGraph.IsUnitIntervalGraph.isIntervalGraph`,
  `Cslib.ForMathlib.SimpleGraph.IsClusterGraph.isIntervalGraph`: class hierarchy on finite vertex
  sets.
* `Cslib.ForMathlib.SimpleGraph.card_edgeFinset_le_of_isIntervalGraph`,
  `Cslib.ForMathlib.SimpleGraph.two_mul_card_edgeFinset_add_le_of_isIntervalGraph`,
  `Cslib.ForMathlib.SimpleGraph.two_mul_card_edgeFinset_le_of_isClusterGraph`: degeneracy edge
  bounds for interval and cluster graphs with bounded clique size.
* `Cslib.ForMathlib.SimpleGraph.card_le_sq_of_isIntervalGraph_one`,
  `Cslib.ForMathlib.SimpleGraph.card_le_of_isIntervalGraph_hasNoHomogeneous`: base `t = 1`
  quadratic bound and direct factorial bound `|V| ≤ 2^(t - 1) * t! * (M - 1)^(t + 1)`.
* `Cslib.ForMathlib.SimpleGraph.pow_le_clusterRamsey`,
  `Cslib.ForMathlib.SimpleGraph.clusterRamsey_le_unitIntervalRamsey`,
  `Cslib.ForMathlib.SimpleGraph.unitIntervalRamsey_le_intervalRamsey`: grid lower bound
  `(M - 1)^(t + 1)` and class monotonicity.
* `Cslib.ForMathlib.SimpleGraph.intervalRamsey_one`,
  `Cslib.ForMathlib.SimpleGraph.clusterRamsey_one`,
  `Cslib.ForMathlib.SimpleGraph.intervalRamsey_two_right`: exact base cases.
* `Cslib.ForMathlib.SimpleGraph.intervalRamsey_recurrence`,
  `Cslib.ForMathlib.SimpleGraph.clusterRamsey_recurrence`,
  `Cslib.ForMathlib.SimpleGraph.intervalRamsey_le_factorial`,
  `Cslib.ForMathlib.SimpleGraph.clusterRamsey_le_factorial`: degeneracy recurrences and factorial
  upper bounds.
* `Cslib.ForMathlib.SimpleGraph.clusterRamsey_two`: exact value `clusterRamsey 2 M = (M - 1)^3` via
  Kőnig's theorem.
* `Cslib.ForMathlib.SimpleGraph.clusterIntervalRamsey_le`,
  `Cslib.ForMathlib.SimpleGraph.intervalRamsey_two_le`,
  `Cslib.ForMathlib.SimpleGraph.clusterIntervalRamsey_three_le`,
  `Cslib.ForMathlib.SimpleGraph.intervalRamsey_two_three_le`: upper bounds for `t = 2` (the `M = 3`
  bounds `18` and `24` strictly beat the linear-in-`N` simplifications `20` and `26` by keeping the
  positive constant term in the quadratic).
-/

@[expose] public section

namespace Cslib.ForMathlib.SimpleGraph

open scoped BigOperators
open Cslib.Combinatorics.ChordalAndPerfectGraphs (IsIntervalGraph)
open Cslib.SimpleGraph.ErdosStoneMoonMoser

/-! ### 1. Unit-interval and cluster graphs, hierarchy, and `comap` closure -/

/-- `G` is a *unit-interval graph*: vertices admit real centers `c v` with adjacency iff
distinct vertices satisfy `|c u - c v| ≤ 1`. -/
def IsUnitIntervalGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → ℝ, ∀ u v, G.Adj u v ↔ u ≠ v ∧ |c u - c v| ≤ 1

/-- `G` is a *cluster graph*: adjacency is transitive on distinct vertices (disjoint union of
cliques). -/
def IsClusterGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → u ≠ w → G.Adj u w

private lemma interval_max_le_min_iff {a b c d : ℤ} (hac : a ≤ c) (hbd : b ≤ d) :
    max a b ≤ min c d ↔ a ≤ d ∧ b ≤ c := by
  rw [max_le_iff, le_min_iff, le_min_iff]
  exact ⟨fun ⟨⟨_, had⟩, ⟨hbc, _⟩⟩ => ⟨had, hbc⟩, fun ⟨had, hbc⟩ => ⟨⟨hac, had⟩, ⟨hbc, hbd⟩⟩⟩

/-- Every finite unit-interval graph is an integer interval graph
(`Cslib.Combinatorics.ChordalAndPerfectGraphs.IsIntervalGraph`), via endpoint rank compression. -/
theorem IsUnitIntervalGraph.isIntervalGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsUnitIntervalGraph G) : IsIntervalGraph G := by
  classical
  cases nonempty_fintype V
  obtain ⟨c, hc⟩ := h
  let L : V → ℝ := c
  let R : V → ℝ := fun v => c v + 1
  let pts : Finset ℝ := Finset.univ.image L ∪ Finset.univ.image R
  let rk : ℝ → ℤ := fun x => ((pts.filter (· < x)).card : ℤ)
  have hLmem : ∀ v, L v ∈ pts := fun v =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem L (Finset.mem_univ v))
  have hRmem : ∀ v, R v ∈ pts := fun v =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem R (Finset.mem_univ v))
  have hrk_le : ∀ {x y : ℝ}, x ∈ pts → y ∈ pts → (rk x ≤ rk y ↔ x ≤ y) := by
    intro x y hx hy
    simp only [rk, Nat.cast_le]
    refine ⟨fun hle => le_of_not_gt fun hyx => ?_, fun hxy =>
      Finset.card_le_card fun z hz => by
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.left, lt_of_lt_of_le hz.right hxy⟩⟩
    have hss : pts.filter (· < y) ⊂ pts.filter (· < x) :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz => by
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.left, lt_trans hz.right hyx⟩,
         fun heq => by
          have hy_mem : y ∈ pts.filter (· < x) := Finset.mem_filter.mpr ⟨hy, hyx⟩
          rw [← heq] at hy_mem
          exact lt_irrefl y (Finset.mem_filter.mp hy_mem).right⟩
    exact absurd (Finset.card_lt_card hss) (not_lt.mpr hle)
  have hlr : ∀ v : V, rk (L v) ≤ rk (R v) := fun v =>
    (hrk_le (hLmem v) (hRmem v)).mpr (by dsimp only [L, R]; linarith)
  refine ⟨fun v => rk (L v), fun v => rk (R v), hlr, fun u v huv => ?_⟩
  rw [interval_max_le_min_iff (hlr u) (hlr v), hrk_le (hLmem u) (hRmem v),
    hrk_le (hLmem v) (hRmem u), hc u v, abs_le]
  dsimp only [L, R]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨huv, by linarith, by linarith⟩

private lemma isClique_closedNhbd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsClusterGraph G) (v : V) :
    G.IsClique ((insert v (G.neighborFinset v) : Finset V) : Set V) := fun _ ha _ hb hab => by
  simp only [Finset.mem_coe, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (hab rfl).elim
  · exact hb
  · exact ha.symm
  · exact h ha.symm hb hab

private lemma cluster_closedNhbd_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsClusterGraph G) (u v : V) :
    insert u (G.neighborFinset u) = insert v (G.neighborFinset v) ↔ u = v ∨ G.Adj u v := by
  refine ⟨fun heq => (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self u _)).imp id
    fun hadj => ((G.mem_neighborFinset v u).mp hadj).symm, ?_⟩
  rintro (rfl | huv)
  · rfl
  ext w
  simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  exact ⟨fun hw => hw.elim (fun hwu => Or.inr (hwu ▸ huv.symm)) fun huw =>
      if hwv : w = v then Or.inl hwv else Or.inr (h huv.symm huw (Ne.symm hwv)),
    fun hw => hw.elim (fun hwv => Or.inr (hwv ▸ huv)) fun hvw =>
      if hwu : w = u then Or.inl hwu else Or.inr (h huv hvw (Ne.symm hwu))⟩

/-- Every finite cluster graph is a unit-interval graph. -/
theorem IsClusterGraph.isUnitIntervalGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsClusterGraph G) : IsUnitIntervalGraph G := by
  classical
  cases nonempty_fintype V
  let cl : V → Finset V := fun v => insert v (G.neighborFinset v)
  let e := Fintype.equivFin (Finset V)
  refine ⟨fun v => 2 * ((e (cl v)).val : ℝ), fun u v => ?_⟩
  have habs : |2 * ((e (cl u)).val : ℝ) - 2 * ((e (cl v)).val : ℝ)| ≤ 1 ↔ cl u = cl v := by
    rw [abs_le]
    refine ⟨fun ⟨_, _⟩ => by_contra fun hne => ?_, fun heq => by rw [heq]; norm_num⟩
    rcases lt_or_gt_of_ne (fun hv => hne (e.injective (Fin.ext hv))) with hlt | hgt
    · cast_linarith
    · cast_linarith
  rw [habs, cluster_closedNhbd_eq_iff h u v]
  exact ⟨fun hadj => ⟨G.ne_of_adj hadj, Or.inr hadj⟩, fun ⟨hne, h'⟩ => h'.elim (absurd · hne) id⟩

/-- Every finite cluster graph is an integer interval graph. -/
theorem IsClusterGraph.isIntervalGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : IsClusterGraph G) : IsIntervalGraph G :=
  h.isUnitIntervalGraph.isIntervalGraph

/-- `IsIntervalGraph` is preserved under pullback along any injective map (in particular, induced
subgraphs and graph isomorphisms). -/
theorem isIntervalGraph_comap {V W : Type*} {G : SimpleGraph V} (h : IsIntervalGraph G)
    {f : W → V} (hf : Function.Injective f) : IsIntervalGraph (G.comap f) :=
  let ⟨l, r, hlr, hadj⟩ := h
  ⟨l ∘ f, r ∘ f, fun w => hlr (f w), fun u v huv => by
    simpa only [SimpleGraph.comap_adj, Function.comp_apply] using hadj (f u) (f v) (hf.ne huv)⟩

/-- `IsUnitIntervalGraph` is preserved under pullback along any injective map. -/
theorem IsUnitIntervalGraph.comap {V W : Type*} {G : SimpleGraph V} (h : IsUnitIntervalGraph G)
    {f : W → V} (hf : Function.Injective f) : IsUnitIntervalGraph (G.comap f) :=
  let ⟨c, hc⟩ := h
  ⟨c ∘ f, fun u v => by
    simp only [SimpleGraph.comap_adj, hc (f u) (f v), ne_eq, hf.eq_iff, Function.comp_apply]⟩

/-- `IsClusterGraph` is preserved under pullback along any injective map. -/
theorem IsClusterGraph.comap {V W : Type*} {G : SimpleGraph V} (h : IsClusterGraph G)
    {f : W → V} (hf : Function.Injective f) : IsClusterGraph (G.comap f) :=
  fun _ _ _ h1 h2 hne => h h1 h2 (hf.ne hne)

private lemma isClusterGraph_bot {V : Type*} : IsClusterGraph (⊥ : SimpleGraph V) :=
  fun _ _ _ huv => False.elim huv

/-! ### 2. Multi-graph homogeneity and Ramsey numbers -/

/-- `U` is *homogeneous* for a family `G : Fin t → SimpleGraph V` if `U` is a clique or an
independent set in every `G i`. -/
def IsHomogeneousSet {V : Type*} {t : ℕ} (G : Fin t → SimpleGraph V) (U : Finset V) : Prop :=
  ∀ i : Fin t, (G i).IsClique (U : Set V) ∨ (G i).IsIndepSet (U : Set V)

/-- `G` has *no homogeneous set of size `M`*. Notice that `HasNoHomogeneous G 0` is always false
(the empty set is vacuously a `0`-clique), while `HasNoHomogeneous G 1` holds iff `V` is empty. -/
def HasNoHomogeneous {V : Type*} {t : ℕ} (G : Fin t → SimpleGraph V) (M : ℕ) : Prop :=
  ∀ U : Finset V, U.card = M → ¬ IsHomogeneousSet G U

/-- Maximum vertex count `N` of `t` interval graphs on `Fin N` with no homogeneous `M`-set.
For `1 ≤ M` the set is nonempty (containing `N = 0`) and bounded above, so the supremum is
attained; at `M = 0` the set is empty (`sSup ∅ = 0`). -/
noncomputable def intervalRamsey (t M : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ G : Fin t → SimpleGraph (Fin N),
    (∀ i, IsIntervalGraph (G i)) ∧ HasNoHomogeneous G M}

/-- Maximum vertex count `N` of `t` unit-interval graphs on `Fin N` with no homogeneous `M`-set.
Attained for `1 ≤ M`; at `M = 0` the set is empty (`sSup ∅ = 0`). -/
noncomputable def unitIntervalRamsey (t M : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ G : Fin t → SimpleGraph (Fin N),
    (∀ i, IsUnitIntervalGraph (G i)) ∧ HasNoHomogeneous G M}

/-- Maximum vertex count `N` of `t` cluster graphs on `Fin N` with no homogeneous `M`-set.
Attained for `1 ≤ M`; at `M = 0` the set is empty (`sSup ∅ = 0`). -/
noncomputable def clusterRamsey (t M : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ G : Fin t → SimpleGraph (Fin N),
    (∀ i, IsClusterGraph (G i)) ∧ HasNoHomogeneous G M}

/-- Maximum vertex count `N` of a cluster-and-interval pair `(G₁, G₂)` on `Fin N` with no
homogeneous `M`-set. Attained for `1 ≤ M`; at `M = 0` the set is empty (`sSup ∅ = 0`). -/
noncomputable def clusterIntervalRamsey (M : ℕ) : ℕ :=
  sSup {N : ℕ | ∃ (G₁ G₂ : SimpleGraph (Fin N)),
    IsClusterGraph G₁ ∧ IsIntervalGraph G₂ ∧ HasNoHomogeneous ![G₁, G₂] M}

private lemma card_coe_set {V : Type*} (C : Finset V) [Fintype (C : Set V)] :
    Fintype.card (C : Set V) = C.card :=
  (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe)).trans (Fintype.card_coe C)

private lemma clique_or_indep_map {V W : Type*} {G : SimpleGraph V} (f : W ↪ V) {U : Finset W}
    (h : (G.comap f).IsClique (U : Set W) ∨ (G.comap f).IsIndepSet (U : Set W)) :
    G.IsClique ((U.map f : Finset V) : Set V) ∨ G.IsIndepSet ((U.map f : Finset V) : Set V) := by
  have hpush : ∀ {R : V → V → Prop}, Set.Pairwise (U : Set W) (fun a b => R (f a) (f b)) →
      Set.Pairwise ((U.map f : Finset V) : Set V) R := fun hR _ hx _ hy hxy => by
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨_, ha, rfl⟩
    rcases hy with ⟨_, hb, rfl⟩
    exact hR ha hb (fun hab => hxy (congrArg f hab))
  exact h.imp hpush hpush

private lemma hasNoHomogeneous_comap {V W : Type*} {t M : ℕ} {G : Fin t → SimpleGraph V}
    (h : HasNoHomogeneous G M) (e : W ≃ V) : HasNoHomogeneous (fun i => (G i).comap e) M :=
  fun U hcard hhom => h (U.map e.toEmbedding) (by rw [Finset.card_map, hcard]) fun i =>
    clique_or_indep_map e.toEmbedding (hhom i)

private lemma hasNoHomogeneous_induce_clique {V : Type*} {t M : ℕ}
    {G : Fin (t + 1) → SimpleGraph V} (h : HasNoHomogeneous G M) (i₀ : Fin (t + 1))
    {C : Finset V} (hC : (G i₀).IsClique (C : Set V)) :
    HasNoHomogeneous (fun j : Fin t => (G (i₀.succAbove j)).induce (C : Set V)) M :=
  fun U hcard hhom => h (U.map (Function.Embedding.subtype _)) (by rw [Finset.card_map, hcard])
    fun i => by
      by_cases hi : i = i₀
      · subst hi
        refine Or.inl (hC.subset fun _ hx => ?_)
        simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image] at hx
        rcases hx with ⟨a, _, rfl⟩
        exact a.property
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact clique_or_indep_map (Function.Embedding.subtype _) (hhom j)

private lemma hasNoHomogeneous_induce_clique_fin2 {V : Type*} {M : ℕ}
    {G : Fin 2 → SimpleGraph V} (hH : HasNoHomogeneous G M) (i : Fin 2)
    {C : Finset V} (hC : (G i).IsClique (C : Set V)) :
    HasNoHomogeneous (fun _ : Fin 1 => (G (i.succAbove 0)).induce (C : Set V)) M := by
  have h := hasNoHomogeneous_induce_clique hH i hC
  convert h using 1
  ext j
  fin_cases j
  rfl

private lemma hasNoHomogeneous_finZero {t M : ℕ} (hM : 1 ≤ M)
    (G : Fin t → SimpleGraph (Fin 0)) : HasNoHomogeneous G M := fun U hcard _ => by
  have h0 : U.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty U)
  omega

private lemma hasNoHomogeneous_finOne {t M : ℕ} (hM : 2 ≤ M)
    (G : Fin t → SimpleGraph (Fin 1)) : HasNoHomogeneous G M := fun U hcard _ => by
  have hle : U.card ≤ 1 := by simpa only [Fintype.card_fin] using Finset.card_le_univ U
  omega

private lemma hasNoHomogeneous_zero_false {V : Type*} {t : ℕ} (G : Fin t → SimpleGraph V) :
    ¬ HasNoHomogeneous G 0 := fun hH =>
  hH ∅ Finset.card_empty fun _ =>
    Or.inl (by simp only [Finset.coe_empty, SimpleGraph.isClique_empty])

private lemma card_eq_zero_of_hasNoHomogeneous_one {V : Type*} [Fintype V] {t : ℕ}
    {G : Fin t → SimpleGraph V} (hH : HasNoHomogeneous G 1) : Fintype.card V = 0 := by
  refine by_contra fun hne => ?_
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
  exact hH {v} (Finset.card_singleton v) fun _ =>
    Or.inl (by simp only [Finset.coe_singleton, SimpleGraph.isClique_singleton])

private lemma mul_pred_add_one_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * (b - 1) + 1 ≤ a * b := by
  have h := (Nat.mul_add_one a (b - 1)).symm.trans (congrArg (a * ·) (Nat.sub_add_cancel hb))
  omega

/-! ### 3. Caro–Wei / Turán bound and degeneracy edge bounds -/

/-- Integer Turán form of Caro–Wei: `|V|² ≤ α(H) * (2 |E(H)| + |V|)`. -/
private theorem sq_card_le_maxIndepCard_mul_two_edges_add_card {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (Fintype.card V) ^ 2 ≤ maxIndepCard H * (2 * H.edgeFinset.card + Fintype.card V) := by
  let a : V → ℚ := fun v => (H.degree v + 1 : ℚ)
  have ha_pos : ∀ v : V, 0 < a v := fun v => by dsimp only [a]; positivity
  have hsum_a : ∑ v : V, a v = (2 * H.edgeFinset.card + Fintype.card V : ℚ) := by
    have hnat : ∑ v : V, (H.degree v + 1) = 2 * H.edgeFinset.card + Fintype.card V := by
      rw [Finset.sum_add_distrib, H.sum_degrees_eq_twice_card_edges, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one]
    dsimp only [a]
    exact_mod_cast hnat
  have hcs : ((Fintype.card V : ℚ)) ^ 2 ≤ (∑ u : V, a u) * (∑ v : V, (a v)⁻¹) := by
    have hnn : (0 : ℚ) ≤ ∑ u : V, ∑ v : V, (a u - a v) ^ 2 / (a u * a v) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
        div_nonneg (sq_nonneg _) (mul_pos (ha_pos u) (ha_pos v)).le
    have hterm : ∀ u v : V, (a u - a v) ^ 2 / (a u * a v) = a u * (a v)⁻¹ + a v * (a u)⁻¹ - 2 :=
      fun u v => by
        have hu := (ha_pos u).ne'
        have hv := (ha_pos v).ne'
        field_simp
        ring
    have hexp : (∑ u : V, ∑ v : V, (a u - a v) ^ 2 / (a u * a v)) =
        2 * ((∑ u : V, a u) * (∑ v : V, (a v)⁻¹) - ((Fintype.card V : ℚ)) ^ 2) := by
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    linarith
  have hq : ((Fintype.card V : ℚ)) ^ 2 ≤
      (maxIndepCard H : ℚ) * (2 * H.edgeFinset.card + Fintype.card V : ℚ) :=
    hcs.trans ((mul_le_mul_of_nonneg_left (caro_wei_le_maxIndepCard H)
      (Finset.sum_nonneg fun u _ => (ha_pos u).le)).trans_eq (by rw [mul_comm, hsum_a]))
  exact_mod_cast hq

private lemma interval_left_order {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsIntervalGraph G) :
    ∃ σ : Fin (Fintype.card V) ≃ V, ∀ {R : ℕ},
      (∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ R) →
      ∀ j : Fin (Fintype.card V),
        (Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)).card ≤
          R - 1 := by
  classical
  obtain ⟨l, r, hlr, hadj⟩ := hG
  let σ := (Tuple.sort (l ∘ (Fintype.equivFin V).symm)).trans (Fintype.equivFin V).symm
  have hmono : Monotone (l ∘ σ) := Tuple.monotone_sort (l ∘ (Fintype.equivFin V).symm)
  refine ⟨σ, fun {R} hcl j => ?_⟩
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)
  have hnot : σ j ∉ S.image σ := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨_, hi, hij⟩
    exact lt_irrefl j (σ.injective hij ▸ (Finset.mem_filter.mp hi).right.left)
  have hc := hcl (insert (σ j) (S.image σ)) fun _ hu _ hv huv => by
    simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu hv
    rcases hu with rfl | ⟨i₁, ⟨hi₁lt, hi₁adj⟩, rfl⟩
    · rcases hv with rfl | ⟨_, ⟨_, hi₂adj⟩, rfl⟩
      · exact (huv rfl).elim
      exact hi₂adj.symm
    · rcases hv with rfl | ⟨i₂, ⟨hi₂lt, hi₂adj⟩, rfl⟩
      · exact hi₁adj
      have h1 := (interval_max_le_min_iff (hlr _) (hlr _)).mp
        ((hadj _ _ (G.ne_of_adj hi₁adj)).mp hi₁adj)
      have h2 := (interval_max_le_min_iff (hlr _) (hlr _)).mp
        ((hadj _ _ (G.ne_of_adj hi₂adj)).mp hi₂adj)
      rw [hadj _ _ huv, interval_max_le_min_iff (hlr _) (hlr _)]
      rcases lt_or_gt_of_ne (fun h => huv (congrArg σ h)) with hlt | hgt
      · exact ⟨(hmono hlt.le).trans (hlr _), (hmono hi₂lt.le).trans h1.right⟩
      · exact ⟨(hmono hi₁lt.le).trans h2.right, (hmono hgt.le).trans (hlr _)⟩
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective S σ.injective] at hc
  change S.card ≤ _
  omega

private lemma card_edgeFinset_eq_sum_leftDeg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Fin (Fintype.card V) ≃ V) :
    G.edgeFinset.card =
      ∑ j : Fin (Fintype.card V),
        (Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)).card := by
  classical
  have hA : (Finset.univ.filter fun p : Fin (Fintype.card V) × Fin (Fintype.card V) =>
      p.fst < p.snd ∧ G.Adj (σ p.fst) (σ p.snd)).card = G.edgeFinset.card :=
    Finset.card_bij (fun p _ => s(σ p.fst, σ p.snd))
      (fun _ hp => SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).right.right)
      (fun _ hp _ hq heq => by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext (σ.injective h1) (σ.injective h2)
        · exact absurd (σ.injective h1 ▸ σ.injective h2 ▸ (Finset.mem_filter.mp hp).right.left)
            (lt_asymm (Finset.mem_filter.mp hq).right.left))
      (Sym2.ind fun u v he => by
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        rcases lt_or_gt_of_ne (fun h => G.ne_of_adj huv (σ.symm.injective h)) with h | h
        · exact ⟨(σ.symm u, σ.symm v), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h, by simpa only [Equiv.apply_symm_apply] using huv⟩,
            by simp only [Equiv.apply_symm_apply]⟩
        · exact ⟨(σ.symm v, σ.symm u), Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h, by simpa only [Equiv.apply_symm_apply] using huv.symm⟩,
            by simp only [Equiv.apply_symm_apply, Sym2.eq_swap]⟩)
  rw [← hA, Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm

/-- Degeneracy edge bound for interval graphs: clique size `≤ R` implies
`|E(G)| ≤ |V| * (R - 1)`. -/
theorem card_edgeFinset_le_of_isIntervalGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsIntervalGraph G) {R : ℕ}
    (hcl : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ R) :
    G.edgeFinset.card ≤ Fintype.card V * (R - 1) := by
  obtain ⟨σ, hσ⟩ := interval_left_order hG
  rw [card_edgeFinset_eq_sum_leftDeg G σ]
  exact (Finset.sum_le_sum fun j _ => hσ hcl j).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])

/-- Sharp interval-graph edge bound `2 |E(G)| + R (R - 1) ≤ 2 |V| (R - 1)` when `R ≤ |V|`. -/
theorem two_mul_card_edgeFinset_add_le_of_isIntervalGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsIntervalGraph G) {R : ℕ}
    (hRN : R ≤ Fintype.card V)
    (hcl : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ R) :
    2 * G.edgeFinset.card + R * (R - 1) ≤ 2 * Fintype.card V * (R - 1) := by
  obtain ⟨σ, hσ⟩ := interval_left_order hG
  rw [card_edgeFinset_eq_sum_leftDeg G σ]
  have hsum_le : ∑ j : Fin (Fintype.card V),
      (Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)).card ≤
      (∑ k ∈ Finset.range R, k) + (Fintype.card V - R) * (R - 1) := by
    refine (Finset.sum_le_sum fun j _ => (show _ ≤ if j.val < R then j.val else R - 1 by
      split_ifs with hlt
      · let S := Finset.univ.filter fun i : Fin (Fintype.card V) => i < j ∧ G.Adj (σ i) (σ j)
        refine (Finset.card_image_of_injective S Fin.val_injective).symm.trans_le
          ((Finset.card_le_card fun _ hk => ?_).trans_eq (Finset.card_range j.val))
        rcases Finset.mem_image.mp hk with ⟨_, hi, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).right.left
      · exact hσ hcl j)).trans_eq ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < R then k else R - 1) (Fintype.card V),
      ← Finset.sum_range_add_sum_Ico _ hRN]
    congr 1
    · exact Finset.sum_congr rfl fun _ hk => by simp only [Finset.mem_range.mp hk, ↓reduceIte]
    · rw [Finset.sum_congr rfl (g := fun _ => R - 1) fun _ hk => by
          simp only [not_lt.mpr (Finset.mem_Ico.mp hk).left, ↓reduceIte],
        Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hmul : 2 * (∑ k ∈ Finset.range R, k) + 2 * ((Fintype.card V - R) * (R - 1)) +
      R * (R - 1) = 2 * Fintype.card V * (R - 1) := by
    rw [mul_comm 2, Finset.sum_range_id_mul_two]
    zify [hRN]
    ring
  omega

/-- Cluster-graph edge bound: clique size `≤ R` implies `2 |E(G)| ≤ |V| * (R - 1)`. -/
theorem two_mul_card_edgeFinset_le_of_isClusterGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsClusterGraph G) {R : ℕ}
    (hcl : ∀ C : Finset V, G.IsClique (C : Set V) → C.card ≤ R) :
    2 * G.edgeFinset.card ≤ Fintype.card V * (R - 1) := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine (Finset.sum_le_sum fun v _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul])
  have hc := hcl _ (isClique_closedNhbd hG v)
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  omega

/-- Base case `t = 1`: an interval graph with no `M`-clique or `M`-independent set has at most
`(M - 1) ^ 2` vertices, via perfection (`lovasz_isPerfect_iff_card_le`). -/
theorem card_le_sq_of_isIntervalGraph_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsIntervalGraph G) {M : ℕ}
    (hH : HasNoHomogeneous (fun _ : Fin 1 => G) M) : Fintype.card V ≤ (M - 1) ^ 2 := by
  classical
  have hsub : ∀ {S : Finset V},
      (G.IsClique (S : Set V) ∨ G.IsIndepSet (S : Set V)) → S.card ≤ M - 1 := fun {S} hS =>
    by_contra fun hgt => by
      obtain ⟨U, hUS, hUc⟩ := Finset.exists_subset_card_eq (by omega : M ≤ S.card)
      exact hH U hUc fun _ => hS.imp (fun h => h.subset (Finset.coe_subset.mpr hUS))
        (fun h _ ha _ hb => h (hUS ha) (hUS hb))
  have hperf :=
    (Cslib.Combinatorics.ChordalAndPerfectGraphs.intervalGraph_chordal_perfect_atFree_and_separation
      G).left hG |>.right.left
  have hcard :=
    (Cslib.Combinatorics.ChordalAndPerfectGraphs.lovasz_isPerfect_iff_card_le G).mp hperf
      Finset.univ
  obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [Finset.card_univ] at hcard
  exact hcard.trans <| (Nat.mul_le_mul
    ((G.cliqueNum_induce_le _).trans (hC.card_eq ▸ hsub (Or.inl hC.isClique)))
    ((SimpleGraph.Embedding.induce _).indepNum_le.trans
      (hI.card_eq ▸ hsub (Or.inr hI.isIndepSet)))).trans_eq (sq _).symm

private lemma sq_card_le_of_union_edges {V : Type*} [Fintype V] {t M : ℕ}
    (G : Fin t → SimpleGraph V) [∀ i, DecidableRel (G i).Adj] (hH : HasNoHomogeneous G M) :
    (Fintype.card V) ^ 2 ≤
      (M - 1) * (2 * (∑ i : Fin t, (G i).edgeFinset.card) + Fintype.card V) := by
  classical
  let H : SimpleGraph V := ⨆ i : Fin t, G i
  refine (sq_card_le_maxIndepCard_mul_two_edges_add_card H).trans (Nat.mul_le_mul ?_
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      ((Finset.card_le_card (Sym2.ind fun _ _ he => by
        obtain ⟨i, hi⟩ := SimpleGraph.iSup_adj.mp (SimpleGraph.mem_edgeFinset.mp he)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          SimpleGraph.mem_edgeFinset.mpr hi⟩)).trans Finset.card_biUnion_le)) _))
  refine by_contra fun hgt => ?_
  by_cases hM0 : M = 0
  · subst hM0
    exact hasNoHomogeneous_zero_false G hH
  · obtain ⟨S, hS_ind, hS_card⟩ := (maxIndepCard_and_maxCliqueCard_spec H).left
    obtain ⟨U, hUS, hUc⟩ := Finset.exists_subset_card_eq (by omega : M ≤ S.card)
    exact hH U hUc fun i => Or.inr fun _ hu _ hv huv hadj =>
      hS_ind (hUS (Finset.mem_coe.mp hu)) (hUS (Finset.mem_coe.mp hv)) huv
        (SimpleGraph.iSup_adj.mpr ⟨i, hadj⟩)

private lemma card_le_of_edge_sum {V : Type*} [Fintype V] {t M R c : ℕ}
    {G : Fin t → SimpleGraph V} [∀ i, DecidableRel (G i).Adj] (hH : HasNoHomogeneous G M)
    (hsum : 2 * ∑ i : Fin t, (G i).edgeFinset.card ≤ c * (Fintype.card V * (R - 1))) :
    Fintype.card V ≤ (M - 1) * (c * (R - 1) + 1) := by
  by_cases hN : Fintype.card V = 0
  · omega
  have hmul : Fintype.card V * Fintype.card V ≤ Fintype.card V * ((M - 1) * (c * (R - 1) + 1)) := by
    rw [← sq]
    exact ((sq_card_le_of_union_edges G hH).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum _))).trans_eq (by ring)
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero hN)

private lemma card_le_of_clique_bound_interval {V : Type*} [Fintype V] {t M R : ℕ}
    {G : Fin t → SimpleGraph V} (hG : ∀ i, IsIntervalGraph (G i)) (hH : HasNoHomogeneous G M)
    (hcl : ∀ i (C : Finset V), (G i).IsClique (C : Set V) → C.card ≤ R) :
    Fintype.card V ≤ (M - 1) * (2 * t * (R - 1) + 1) := by
  classical
  exact card_le_of_edge_sum hH ((Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun i _ =>
    card_edgeFinset_le_of_isIntervalGraph (hG i) (hcl i))).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]))

/-! ### 4. Direct factorial bound and exact `sSup` specifications -/

/-- Direct vertex-count bound on `t ≥ 1` interval graphs with no homogeneous `M`-set. -/
theorem card_le_of_isIntervalGraph_hasNoHomogeneous {V : Type*} [Fintype V] {t M : ℕ}
    (ht : 1 ≤ t) {G : Fin t → SimpleGraph V}
    (hG : ∀ i, IsIntervalGraph (G i)) (hH : HasNoHomogeneous G M) :
    Fintype.card V ≤ 2 ^ (t - 1) * t.factorial * (M - 1) ^ (t + 1) := by
  have hM : 1 ≤ M := by
    by_contra hlt
    have h0 : M = 0 := by omega
    exact hasNoHomogeneous_zero_false G (h0 ▸ hH)
  by_cases hM1 : M = 1
  · subst hM1
    rw [card_eq_zero_of_hasNoHomogeneous_one hH]
    exact Nat.zero_le _
  induction t generalizing V with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, Nat.factorial_one, one_mul]
      exact card_le_sq_of_isIntervalGraph_one (hG 0)
        (by convert hH using 1; ext i; fin_cases i; rfl)
    | succ k =>
      let R := 2 ^ k * (k + 1).factorial * (M - 1) ^ (k + 2)
      have hRpos : 1 ≤ R := Nat.mul_le_mul (Nat.mul_le_mul (Nat.one_le_pow _ 2 (by omega))
        (Nat.factorial_pos _)) (Nat.one_le_pow _ (M - 1) (by omega))
      have hcl : ∀ i (C : Finset V), (G i).IsClique (C : Set V) → C.card ≤ R := fun i C hC => by
        rw [← card_coe_set C]
        simpa only [Nat.add_sub_cancel] using ih (by omega)
          (G := fun j => (G (i.succAbove j)).induce (C : Set V))
          (fun j => isIntervalGraph_comap (hG (i.succAbove j)) Subtype.val_injective)
          (hasNoHomogeneous_induce_clique hH i hC)
      refine ((card_le_of_clique_bound_interval hG hH hcl).trans
        (Nat.mul_le_mul_left _ (mul_pred_add_one_le (by omega) hRpos))).trans_eq ?_
      simp only [R, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ]
      ring

private lemma card_le_pred_of_zero {V : Type*} [Fintype V] {M : ℕ}
    {G : Fin 0 → SimpleGraph V} (hH : HasNoHomogeneous G M) :
    Fintype.card V ≤ M - 1 := by
  by_cases hM0 : M = 0
  · subst hM0
    exact (hasNoHomogeneous_zero_false G hH).elim
  refine by_contra fun hgt => ?_
  obtain ⟨U, _, hUc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by rw [Finset.card_univ]; omega : M ≤ (Finset.univ : Finset V).card)
  exact hH U hUc fun i => Fin.elim0 i

private lemma bddAbove_ramsey {t M : ℕ} {P : ℕ → Prop}
    (hsub : ∀ N, P N → ∃ G : Fin t → SimpleGraph (Fin N),
      (∀ i, IsIntervalGraph (G i)) ∧ HasNoHomogeneous G M) : BddAbove {N | P N} := by
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨0, fun N hN => by
      obtain ⟨G, _, hH⟩ := hsub N hN
      exact (hasNoHomogeneous_zero_false G hH).elim⟩
  by_cases ht0 : t = 0
  · subst ht0
    exact ⟨M - 1, fun N hN => by
      obtain ⟨_, _, hH⟩ := hsub N hN
      simpa only [Fintype.card_fin] using card_le_pred_of_zero hH⟩
  exact ⟨2 ^ (t - 1) * t.factorial * (M - 1) ^ (t + 1), fun N hN => by
    obtain ⟨_, hG, hH⟩ := hsub N hN
    simpa only [Fintype.card_fin] using
      card_le_of_isIntervalGraph_hasNoHomogeneous (by omega) hG hH⟩

/-- Any finite vertex set carrying `t` interval graphs with no homogeneous `M`-set has cardinality
at most `intervalRamsey t M`. -/
theorem card_le_intervalRamsey {V : Type*} [Fintype V] {t M : ℕ}
    {G : Fin t → SimpleGraph V} (hG : ∀ i, IsIntervalGraph (G i))
    (hH : HasNoHomogeneous G M) : Fintype.card V ≤ intervalRamsey t M :=
  le_csSup (bddAbove_ramsey fun _ => id)
    ⟨fun i => (G i).comap (Fintype.equivFin V).symm,
      fun i => isIntervalGraph_comap (hG i) (Fintype.equivFin V).symm.injective,
      hasNoHomogeneous_comap hH (Fintype.equivFin V).symm⟩

/-- For `1 ≤ M`, `intervalRamsey t M` is attained by a family of `t` interval graphs on
`Fin (intervalRamsey t M)`. -/
theorem exists_intervalRamsey_witness {t M : ℕ} (hM : 1 ≤ M) :
    ∃ G : Fin t → SimpleGraph (Fin (intervalRamsey t M)),
      (∀ i, IsIntervalGraph (G i)) ∧ HasNoHomogeneous G M :=
  Nat.sSup_mem (s := {N | ∃ _ : Fin t → SimpleGraph (Fin N), _})
    ⟨0, fun _ => ⊥, fun _ => isClusterGraph_bot.isIntervalGraph, hasNoHomogeneous_finZero hM _⟩
    (bddAbove_ramsey fun _ => id)

/-- Any finite vertex set carrying `t` unit-interval graphs with no homogeneous `M`-set has
cardinality at most `unitIntervalRamsey t M`. -/
theorem card_le_unitIntervalRamsey {V : Type*} [Fintype V] {t M : ℕ}
    {G : Fin t → SimpleGraph V} (hG : ∀ i, IsUnitIntervalGraph (G i))
    (hH : HasNoHomogeneous G M) : Fintype.card V ≤ unitIntervalRamsey t M :=
  le_csSup (bddAbove_ramsey fun _ ⟨G, hG, hH⟩ => ⟨G, fun i => (hG i).isIntervalGraph, hH⟩)
    ⟨fun i => (G i).comap (Fintype.equivFin V).symm,
      fun i => (hG i).comap (Fintype.equivFin V).symm.injective,
      hasNoHomogeneous_comap hH (Fintype.equivFin V).symm⟩

/-- For `1 ≤ M`, `unitIntervalRamsey t M` is attained by a family of `t` unit-interval graphs. -/
theorem exists_unitIntervalRamsey_witness {t M : ℕ} (hM : 1 ≤ M) :
    ∃ G : Fin t → SimpleGraph (Fin (unitIntervalRamsey t M)),
      (∀ i, IsUnitIntervalGraph (G i)) ∧ HasNoHomogeneous G M :=
  Nat.sSup_mem (s := {N | ∃ _ : Fin t → SimpleGraph (Fin N), _})
    ⟨0, fun _ => ⊥, fun _ => isClusterGraph_bot.isUnitIntervalGraph, hasNoHomogeneous_finZero hM _⟩
    (bddAbove_ramsey fun _ ⟨G, hG, hH⟩ => ⟨G, fun i => (hG i).isIntervalGraph, hH⟩)

/-- Any finite vertex set carrying `t` cluster graphs with no homogeneous `M`-set has cardinality
at most `clusterRamsey t M`. -/
theorem card_le_clusterRamsey {V : Type*} [Fintype V] {t M : ℕ}
    {G : Fin t → SimpleGraph V} (hG : ∀ i, IsClusterGraph (G i))
    (hH : HasNoHomogeneous G M) : Fintype.card V ≤ clusterRamsey t M :=
  le_csSup (bddAbove_ramsey fun _ ⟨G, hG, hH⟩ => ⟨G, fun i => (hG i).isIntervalGraph, hH⟩)
    ⟨fun i => (G i).comap (Fintype.equivFin V).symm,
      fun i => (hG i).comap (Fintype.equivFin V).symm.injective,
      hasNoHomogeneous_comap hH (Fintype.equivFin V).symm⟩

/-- For `1 ≤ M`, `clusterRamsey t M` is attained by a family of `t` cluster graphs. -/
theorem exists_clusterRamsey_witness {t M : ℕ} (hM : 1 ≤ M) :
    ∃ G : Fin t → SimpleGraph (Fin (clusterRamsey t M)),
      (∀ i, IsClusterGraph (G i)) ∧ HasNoHomogeneous G M :=
  Nat.sSup_mem (s := {N | ∃ _ : Fin t → SimpleGraph (Fin N), _})
    ⟨0, fun _ => ⊥, fun _ => isClusterGraph_bot, hasNoHomogeneous_finZero hM _⟩
    (bddAbove_ramsey fun _ ⟨G, hG, hH⟩ => ⟨G, fun i => (hG i).isIntervalGraph, hH⟩)

/-- Any finite vertex set carrying a cluster-and-interval pair with no homogeneous `M`-set has
cardinality at most `clusterIntervalRamsey M`. -/
theorem card_le_clusterIntervalRamsey {V : Type*} [Fintype V] {M : ℕ}
    {G₁ G₂ : SimpleGraph V} (h1 : IsClusterGraph G₁) (h2 : IsIntervalGraph G₂)
    (hH : HasNoHomogeneous ![G₁, G₂] M) : Fintype.card V ≤ clusterIntervalRamsey M :=
  let e := (Fintype.equivFin V).symm
  le_csSup (bddAbove_ramsey (t := 2) fun _ ⟨G₁, G₂, h1, h2, hH⟩ =>
      ⟨![G₁, G₂], fun i => by fin_cases i <;> [exact h1.isIntervalGraph; exact h2], hH⟩)
    ⟨G₁.comap e, G₂.comap e, h1.comap e.injective, isIntervalGraph_comap h2 e.injective,
      by convert hasNoHomogeneous_comap hH e using 1; ext i; fin_cases i <;> rfl⟩

/-- For `1 ≤ M`, `clusterIntervalRamsey M` is attained by a cluster-and-interval pair. -/
theorem exists_clusterIntervalRamsey_witness {M : ℕ} (hM : 1 ≤ M) :
    ∃ (G₁ G₂ : SimpleGraph (Fin (clusterIntervalRamsey M))),
      IsClusterGraph G₁ ∧ IsIntervalGraph G₂ ∧ HasNoHomogeneous ![G₁, G₂] M :=
  Nat.sSup_mem (s := {N | ∃ G₁ G₂ : SimpleGraph (Fin N), _})
    ⟨0, ⊥, ⊥, isClusterGraph_bot, isClusterGraph_bot.isIntervalGraph, hasNoHomogeneous_finZero hM _⟩
    (bddAbove_ramsey (t := 2) fun _ ⟨G₁, G₂, h1, h2, hH⟩ =>
      ⟨![G₁, G₂], fun i => by fin_cases i <;> [exact h1.isIntervalGraph; exact h2], hH⟩)

/-! ### 5. Hierarchy, grid lower bound, base cases, and recurrences -/

/-- Class monotonicity: `clusterRamsey t M ≤ unitIntervalRamsey t M`. -/
theorem clusterRamsey_le_unitIntervalRamsey {t M : ℕ} (hM : 1 ≤ M) :
    clusterRamsey t M ≤ unitIntervalRamsey t M := by
  obtain ⟨G, hG, hH⟩ := exists_clusterRamsey_witness (t := t) hM
  simpa only [Fintype.card_fin] using
    card_le_unitIntervalRamsey (fun i => (hG i).isUnitIntervalGraph) hH

/-- Class monotonicity: `unitIntervalRamsey t M ≤ intervalRamsey t M`. -/
theorem unitIntervalRamsey_le_intervalRamsey {t M : ℕ} (hM : 1 ≤ M) :
    unitIntervalRamsey t M ≤ intervalRamsey t M := by
  obtain ⟨G, hG, hH⟩ := exists_unitIntervalRamsey_witness (t := t) hM
  simpa only [Fintype.card_fin] using
    card_le_intervalRamsey (fun i => (hG i).isIntervalGraph) hH

/-- Grid lower bound `(M - 1) ^ (t + 1) ≤ clusterRamsey t M` for `1 ≤ M`. -/
theorem pow_le_clusterRamsey {t M : ℕ} (hM : 1 ≤ M) :
    (M - 1) ^ (t + 1) ≤ clusterRamsey t M := by
  by_cases hM1 : M = 1
  · subst hM1
    simp only [Nat.sub_self, zero_pow (Nat.succ_ne_zero t), Nat.zero_le]
  let V := Fin (t + 1) → Fin (M - 1)
  let G : Fin t → SimpleGraph V := fun i =>
    { Adj := fun u v => u ≠ v ∧ u i.castSucc = v i.castSucc
      symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, heq.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hle_fin : ∀ (U : Finset V) (f : V → Fin (M - 1)), Set.InjOn f (U : Set V) →
      U.card ≤ M - 1 := fun U f hinj => (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have hH : HasNoHomogeneous G M := fun U hUcard hhom => by
    have hall : ∀ i : Fin t, (G i).IsClique (U : Set V) := fun i => (hhom i).elim id fun hind =>
      False.elim <| by
        have := hle_fin U (fun u => u i.castSucc) fun _ hu _ hv h =>
          by_contra fun hne => hind hu hv hne ⟨hne, h⟩
        omega
    have := hle_fin U (fun u => u (Fin.last t)) fun u hu v hv hlast => by_contra fun hne =>
      hne <| funext fun k => Fin.lastCases hlast (fun i => (hall i hu hv hne).right) k
    omega
  simpa only [V, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ] using
    card_le_clusterRamsey (G := G)
      (fun _ _ _ _ h1 h2 hne => ⟨hne, h1.right.trans h2.right⟩) hH

/-- Exact base case `t = 1`: `intervalRamsey 1 M = (M - 1) ^ 2` for `1 ≤ M`. -/
theorem intervalRamsey_one (M : ℕ) (hM : 1 ≤ M) : intervalRamsey 1 M = (M - 1) ^ 2 := by
  refine le_antisymm ?_ ((pow_le_clusterRamsey (t := 1) hM).trans
    ((clusterRamsey_le_unitIntervalRamsey hM).trans (unitIntervalRamsey_le_intervalRamsey hM)))
  obtain ⟨G, hG, hH⟩ := exists_intervalRamsey_witness (t := 1) hM
  simpa only [Fintype.card_fin] using card_le_sq_of_isIntervalGraph_one (hG 0)
    (by convert hH using 1; ext i; fin_cases i; rfl)

/-- Exact base case `t = 1`: `clusterRamsey 1 M = (M - 1) ^ 2` for `1 ≤ M`. -/
theorem clusterRamsey_one (M : ℕ) (hM : 1 ≤ M) : clusterRamsey 1 M = (M - 1) ^ 2 :=
  le_antisymm ((clusterRamsey_le_unitIntervalRamsey hM).trans
    ((unitIntervalRamsey_le_intervalRamsey hM).trans_eq (intervalRamsey_one M hM)))
    (pow_le_clusterRamsey (t := 1) hM)

/-- Exact base case `M = 2`: `intervalRamsey t 2 = 1` for all `t : ℕ`. -/
theorem intervalRamsey_two_right (t : ℕ) : intervalRamsey t 2 = 1 := by
  refine le_antisymm ?_ (by
    simpa only [Fintype.card_fin] using card_le_intervalRamsey
      (G := fun _ : Fin t => (⊥ : SimpleGraph (Fin 1)))
      (fun _ => isClusterGraph_bot.isIntervalGraph) (hasNoHomogeneous_finOne (by omega) _))
  obtain ⟨G, _, hH⟩ := exists_intervalRamsey_witness (t := t) (M := 2) (by omega)
  by_contra hgt
  let u : Fin (intervalRamsey t 2) := ⟨0, by omega⟩
  let v : Fin (intervalRamsey t 2) := ⟨1, by omega⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val h
    dsimp only [u, v] at this
    omega
  refine hH {u, v} (Finset.card_pair huv) fun i => ?_
  by_cases hadj : (G i).Adj u v
  · exact Or.inl (by simpa only [Finset.coe_insert, Finset.coe_singleton,
      SimpleGraph.isClique_pair] using fun _ => hadj)
  · refine Or.inr ?_
    rw [Finset.coe_insert, Finset.coe_singleton]
    exact Set.pairwise_pair.mpr fun _ => ⟨hadj, fun h => hadj h.symm⟩

/-- Degeneracy recurrence for `intervalRamsey` (`1 ≤ t`, `1 ≤ M`). -/
theorem intervalRamsey_recurrence {t M : ℕ} (ht : 1 ≤ t) (hM : 1 ≤ M) :
    intervalRamsey t M ≤ (M - 1) * (2 * t * (intervalRamsey (t - 1) M - 1) + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨G, hG, hH⟩ := exists_intervalRamsey_witness (t := k + 1) hM
  simpa only [Fintype.card_fin, Nat.add_sub_cancel] using card_le_of_clique_bound_interval hG hH
    fun i C hC => (card_coe_set C).symm.trans_le <| card_le_intervalRamsey (t := k)
      (fun j => isIntervalGraph_comap (hG (i.succAbove j)) Subtype.val_injective)
      (hasNoHomogeneous_induce_clique hH i hC)

/-- Degeneracy recurrence for `clusterRamsey` (`1 ≤ t`, `1 ≤ M`). -/
theorem clusterRamsey_recurrence {t M : ℕ} (ht : 1 ≤ t) (hM : 1 ≤ M) :
    clusterRamsey t M ≤ (M - 1) * (t * (clusterRamsey (t - 1) M - 1) + 1) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨G, hG, hH⟩ := exists_clusterRamsey_witness (t := k + 1) hM
  have hsum : 2 * ∑ i : Fin (k + 1), (G i).edgeFinset.card ≤
      (k + 1) * (Fintype.card (Fin (clusterRamsey (k + 1) M)) * (clusterRamsey k M - 1)) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => two_mul_card_edgeFinset_le_of_isClusterGraph (hG i)
      fun C hC => (card_coe_set C).symm.trans_le <| card_le_clusterRamsey (t := k)
        (fun j => (hG (i.succAbove j)).comap Subtype.val_injective)
        (hasNoHomogeneous_induce_clique hH i hC)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  simpa only [Fintype.card_fin, Nat.add_sub_cancel] using card_le_of_edge_sum hH hsum

/-- Factorial upper bound on `intervalRamsey t M` (`1 ≤ t`, `1 ≤ M`). -/
theorem intervalRamsey_le_factorial {t M : ℕ} (ht : 1 ≤ t) (hM : 1 ≤ M) :
    intervalRamsey t M ≤ 2 ^ (t - 1) * t.factorial * (M - 1) ^ (t + 1) := by
  obtain ⟨_, hG, hH⟩ := exists_intervalRamsey_witness (t := t) hM
  simpa only [Fintype.card_fin] using card_le_of_isIntervalGraph_hasNoHomogeneous ht hG hH

/-- Factorial upper bound on `clusterRamsey t M` (`1 ≤ M`). -/
theorem clusterRamsey_le_factorial {t M : ℕ} (hM : 1 ≤ M) :
    clusterRamsey t M ≤ t.factorial * (M - 1) ^ (t + 1) := by
  by_cases hM1 : M = 1
  · subst hM1
    obtain ⟨G, _, hH⟩ := exists_clusterRamsey_witness (t := t) (M := 1) le_rfl
    have h0 := card_eq_zero_of_hasNoHomogeneous_one hH
    simp only [Fintype.card_fin] at h0
    rw [h0]
    exact Nat.zero_le _
  induction t with
  | zero =>
    obtain ⟨_, _, hH⟩ := exists_clusterRamsey_witness (t := 0) hM
    have hle := card_le_pred_of_zero hH
    simpa only [Fintype.card_fin, Nat.factorial_zero, one_mul, Nat.zero_add, pow_one] using hle
  | succ k ih =>
    have hpos : 1 ≤ clusterRamsey k M := (Nat.one_le_pow _ (M - 1) (by omega)).trans
      (pow_le_clusterRamsey (t := k) hM)
    refine ((clusterRamsey_recurrence (t := k + 1) (by omega) hM).trans
      ((Nat.mul_le_mul_left _ (mul_pred_add_one_le (by omega) hpos)).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)))).trans_eq ?_
    simp only [Nat.factorial_succ, pow_succ]
    ring

/-! ### 6. Exact `t = 2` cluster Ramsey via Kőnig's theorem and `t = 2` upper bounds -/

/-- Exact value `clusterRamsey 2 M = (M - 1) ^ 3` (`1 ≤ M`), via Kőnig's theorem. -/
theorem clusterRamsey_two {M : ℕ} (hM : 1 ≤ M) : clusterRamsey 2 M = (M - 1) ^ 3 := by
  classical
  refine le_antisymm ?_ (pow_le_clusterRamsey (t := 2) hM)
  obtain ⟨G, hG, hH⟩ := exists_clusterRamsey_witness (t := 2) hM
  let V := Fin (clusterRamsey 2 M)
  let cl : Fin 2 → V → Finset V := fun i v => insert v ((G i).neighborFinset v)
  let L := {A : Finset V // A ∈ Finset.univ.image (cl 0)}
  let R := {B : Finset V // B ∈ Finset.univ.image (cl 1)}
  obtain ⟨Mat, Cov, hMat, hCov, hEq⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.exists_maxMatching_eq_minVertexCover
      (fun p : L × R => decide (∃ v : V, cl 0 v = p.fst.val ∧ cl 1 v = p.snd.val))
  have hMat_le : Mat.card ≤ M - 1 := by
    choose f hf0 hf1 using fun e : {p : L × R // p ∈ Mat} =>
      of_decide_eq_true (hMat.left.left e.val e.property)
    have hf_inj : Function.Injective f := fun e₁ e₂ heq => Subtype.ext (Prod.ext
      (Subtype.ext ((hf0 e₁).symm.trans (heq ▸ hf0 e₂)))
      (Subtype.ext ((hf1 e₁).symm.trans (heq ▸ hf1 e₂))))
    have hSind : ∀ i : Fin 2, (G i).IsIndepSet ((Mat.attach.image f : Finset V) : Set V) := by
      intro i _ hu _ hv huv hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨e₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨e₂, _, rfl⟩
      have hene : e₁.val ≠ e₂.val := fun h => huv (congrArg f (Subtype.ext h))
      fin_cases i
      · have h1 : e₁.val.fst = e₂.val.fst := Subtype.ext ((hf0 e₁).symm.trans
          (((cluster_closedNhbd_eq_iff (hG 0) _ _).mpr (Or.inr hadj)).trans (hf0 e₂)))
        exact hene (Prod.ext h1 (hMat.left.right.left _ _ _ e₁.property (h1 ▸ e₂.property)))
      · have h2 : e₁.val.snd = e₂.val.snd := Subtype.ext ((hf1 e₁).symm.trans
          (((cluster_closedNhbd_eq_iff (hG 1) _ _).mpr (Or.inr hadj)).trans (hf1 e₂)))
        exact hene (Prod.ext (hMat.left.right.right _ _ _ e₁.property (h2 ▸ e₂.property)) h2)
    by_contra hgt
    have hcard : (Mat.attach.image f).card = Mat.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
    obtain ⟨U, hUS, hUc⟩ := Finset.exists_subset_card_eq (by omega : M ≤ (Mat.attach.image f).card)
    exact hH U hUc fun i => Or.inr fun _ ha _ hb => hSind i (hUS ha) (hUS hb)
  have hbi_le : ∀ (i : Fin 2) (K : Finset {A : Finset V // A ∈ Finset.univ.image (cl i)}),
      (K.biUnion Subtype.val).card ≤ K.card * (M - 1) ^ 2 := fun i K =>
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => by
      rcases Finset.mem_image.mp a.property with ⟨v, _, hv⟩
      rw [← hv, ← card_coe_set (cl i v)]
      exact card_le_sq_of_isIntervalGraph_one
        (isIntervalGraph_comap (hG (i.succAbove 0)).isIntervalGraph Subtype.val_injective)
        (hasNoHomogeneous_induce_clique_fin2 hH i (isClique_closedNhbd (hG i) v)))).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hcov : (Finset.univ : Finset V) ⊆
      (Cov.left.biUnion Subtype.val) ∪ (Cov.right.biUnion Subtype.val) := fun v _ => by
    let a : L := ⟨cl 0 v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    let b : R := ⟨cl 1 v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
    rcases hCov.left a b (decide_eq_true ⟨v, rfl, rfl⟩) with ha | hb
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_insert_self v _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_insert_self v _⟩)
  have hle : clusterRamsey 2 M ≤ (Cov.left.card + Cov.right.card) * (M - 1) ^ 2 := by
    rw [Nat.add_mul, ← Fintype.card_fin (clusterRamsey 2 M), ← Finset.card_univ]
    exact ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add (hbi_le 0 Cov.left) (hbi_le 1 Cov.right))
  exact (hle.trans_eq (congrArg (· * _) hEq.symm)).trans
    ((Nat.mul_le_mul_right _ hMat_le).trans_eq (by ring))

private lemma pair_quad_step {N M k c : ℕ} {G₁ G₂ : SimpleGraph (Fin N)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hH : HasNoHomogeneous ![G₁, G₂] M)
    (hsum : 2 * (G₁.edgeFinset.card + G₂.edgeFinset.card) +
        k * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) ≤ c * N * ((M - 1) ^ 2 - 1)) :
    N ^ 2 + k * (M - 1) * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) ≤
      (M - 1) * (c * N * ((M - 1) ^ 2 - 1) + N) := by
  let _ : ∀ i : Fin 2, DecidableRel (![G₁, G₂] i).Adj := fun i =>
    match i with | ⟨0, _⟩ => ‹DecidableRel G₁.Adj› | ⟨1, _⟩ => ‹DecidableRel G₂.Adj›
  have hsq := sq_card_le_of_union_edges ![G₁, G₂] hH
  simp only [Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  have hrew : (M - 1) * (2 * (G₁.edgeFinset.card + G₂.edgeFinset.card) + N) +
      k * (M - 1) * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) =
      (M - 1) * (2 * (G₁.edgeFinset.card + G₂.edgeFinset.card) +
        k * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) + N) := by ring
  exact ((Nat.add_le_add_right hsq _).trans_eq hrew).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum _))

private lemma clique_le_sq_of_pair {V : Type*} {M : ℕ}
    {G₁ G₂ : SimpleGraph V} (h1 : IsIntervalGraph G₁) (h2 : IsIntervalGraph G₂)
    (hH : HasNoHomogeneous ![G₁, G₂] M) :
    (∀ C : Finset V, G₁.IsClique (C : Set V) → C.card ≤ (M - 1) ^ 2) ∧
    (∀ C : Finset V, G₂.IsClique (C : Set V) → C.card ≤ (M - 1) ^ 2) :=
  ⟨fun C hC => (card_coe_set C).symm.trans_le <| card_le_sq_of_isIntervalGraph_one
      (isIntervalGraph_comap h2 Subtype.val_injective)
      (hasNoHomogeneous_induce_clique_fin2 hH (0 : Fin 2) hC),
   fun C hC => (card_coe_set C).symm.trans_le <| card_le_sq_of_isIntervalGraph_one
      (isIntervalGraph_comap h1 Subtype.val_injective)
      (hasNoHomogeneous_induce_clique_fin2 hH (1 : Fin 2) hC)⟩

private lemma clusterInterval_quad_bound {M : ℕ} (hM : 1 ≤ M)
    (hRN : (M - 1) ^ 2 ≤ clusterIntervalRamsey M) :
    (clusterIntervalRamsey M) ^ 2 + (M - 1) * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) ≤
      (M - 1) * (3 * clusterIntervalRamsey M * ((M - 1) ^ 2 - 1) + clusterIntervalRamsey M) := by
  classical
  obtain ⟨G₁, G₂, h1, h2, hH⟩ := exists_clusterIntervalRamsey_witness hM
  obtain ⟨hcl1, hcl2⟩ := clique_le_sq_of_pair h1.isIntervalGraph h2 hH
  have he1 := two_mul_card_edgeFinset_le_of_isClusterGraph h1 hcl1
  have he2 := two_mul_card_edgeFinset_add_le_of_isIntervalGraph h2
    (by simpa only [Fintype.card_fin]) hcl2
  simp only [Fintype.card_fin] at he1 he2
  simpa only [one_mul] using pair_quad_step (k := 1) (c := 3) hH (by nlinarith)

private lemma intervalRamsey_two_quad_bound {M : ℕ} (hM : 1 ≤ M)
    (hRN : (M - 1) ^ 2 ≤ intervalRamsey 2 M) :
    (intervalRamsey 2 M) ^ 2 + 2 * (M - 1) * ((M - 1) ^ 2 * ((M - 1) ^ 2 - 1)) ≤
      (M - 1) * (4 * intervalRamsey 2 M * ((M - 1) ^ 2 - 1) + intervalRamsey 2 M) := by
  classical
  obtain ⟨G, hG, hH⟩ := exists_intervalRamsey_witness (t := 2) hM
  have hH' : HasNoHomogeneous ![G 0, G 1] M := by
    convert hH using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨hcl1, hcl2⟩ := clique_le_sq_of_pair (hG 0) (hG 1) hH'
  have he1 := two_mul_card_edgeFinset_add_le_of_isIntervalGraph (hG 0)
    (by simpa only [Fintype.card_fin]) hcl1
  have he2 := two_mul_card_edgeFinset_add_le_of_isIntervalGraph (hG 1)
    (by simpa only [Fintype.card_fin]) hcl2
  simp only [Fintype.card_fin] at he1 he2
  exact pair_quad_step (k := 2) (c := 4) hH' (by nlinarith)

private lemma le_of_quad_bound {N m c : ℕ} (hc : 2 ≤ c)
    (hquad : m ^ 2 ≤ N → N ^ 2 ≤ m * (c * N * (m ^ 2 - 1) + N)) :
    N ≤ c * m ^ 3 - (c - 1) * m := by
  by_cases hm0 : m = 0
  · subst hm0
    have hq := hquad (Nat.zero_le N)
    simp only [zero_mul] at hq
    have hN0 : N = 0 := sq_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hq)
    rw [hN0]
    exact Nat.zero_le _
  have h1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
  have h2 : (c - 1) * m ≤ c * m ^ 3 := Nat.mul_le_mul (Nat.sub_le c 1) (by nlinarith : m ≤ m ^ 3)
  by_cases hRN : m ^ 2 ≤ N
  · have hmul : N * N ≤ N * (m * (c * (m ^ 2 - 1) + 1)) := by
      rw [← sq]
      exact (hquad hRN).trans_eq (by ring)
    exact (Nat.le_of_mul_le_mul_left hmul (lt_of_lt_of_le (by positivity) hRN)).trans_eq
      (by zify [h1, h2, (by omega : 1 ≤ c)]; ring)
  · refine le_trans (by omega : N ≤ m ^ 2) ?_
    zify [h2, (by omega : 1 ≤ c)]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℤ) ≤ m by positivity)
      (show (0 : ℤ) ≤ m - 1 by omega)) (show (0 : ℤ) ≤ c * m + c - 1 by nlinarith)]

/-- Upper bound `clusterIntervalRamsey M ≤ 3 (M - 1)³ - 2 (M - 1)` for `1 ≤ M`. It is not attained
at `M = 3`, where `clusterIntervalRamsey_three_le` improves `20` to `18`. -/
theorem clusterIntervalRamsey_le {M : ℕ} (hM : 1 ≤ M) :
    clusterIntervalRamsey M ≤ 3 * (M - 1) ^ 3 - 2 * (M - 1) :=
  le_of_quad_bound (c := 3) (by omega) fun hRN =>
    Nat.le_trans (Nat.le_add_right _ _) (clusterInterval_quad_bound hM hRN)

/-- Upper bound `intervalRamsey 2 M ≤ 4 (M - 1)³ - 3 (M - 1)` for `1 ≤ M`. It is not attained at
`M = 3`, where `intervalRamsey_two_three_le` improves `26` to `24`. -/
theorem intervalRamsey_two_le {M : ℕ} (hM : 1 ≤ M) :
    intervalRamsey 2 M ≤ 4 * (M - 1) ^ 3 - 3 * (M - 1) :=
  le_of_quad_bound (c := 4) (by omega) fun hRN =>
    Nat.le_trans (Nat.le_add_right _ _) (intervalRamsey_two_quad_bound hM hRN)

/-- Improved `M = 3` bound `clusterIntervalRamsey 3 ≤ 18` (strictly tighter than the
`3 · 2³ - 2 · 2 = 20` linear simplification by retaining the constant term in the quadratic). -/
theorem clusterIntervalRamsey_three_le : clusterIntervalRamsey 3 ≤ 18 := by
  by_cases hRN : 4 ≤ clusterIntervalRamsey 3
  · have hq := clusterInterval_quad_bound (M := 3) (by omega) hRN
    norm_num at hq
    nlinarith
  · omega

/-- Improved `M = 3` bound `intervalRamsey 2 3 ≤ 24` (strictly tighter than the
`4 · 2³ - 3 · 2 = 26` linear simplification by retaining the constant term in the quadratic). -/
theorem intervalRamsey_two_three_le : intervalRamsey 2 3 ≤ 24 := by
  by_cases hRN : 4 ≤ intervalRamsey 2 3
  · have hq := intervalRamsey_two_quad_bound (M := 3) (by omega) hRN
    norm_num at hq
    nlinarith
  · omega

end Cslib.ForMathlib.SimpleGraph
