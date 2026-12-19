/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Cooperative.MoulinCostSharing
public import CslibFrontier.GameTheory.Cooperative.ShapleyValue
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rooted Multicast Trees and the Shapley (`SH`) and Marginal Cost (`MC`) Mechanisms

Core tree primitives, multicast TU cost-sharing games, and the two canonical incentive-compatible
multicast mechanisms ([MoulinShenker2001]; [FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007]; [JainMahdian2007]):

- Rooted trees (`RootedTree`), excludable-link OR games (`orGame`, `shapleyValue_orGame`),
  submodular multicast cost games (`MulticastInstance.toCostSharingGame_isSubmodular`), and the
  group-strategyproof per-link Shapley mechanism (`shShare`, `shScheme`, `shMechanism`).
- Supermodular net social welfare (`netWelfare_supermodular`), unique greatest welfare-maximizing
  coalition (`mcReceivers`), and the DSIC, non-surplus Clarke VCG Marginal Cost mechanism
  (`mcMechanism`, `mcMechanism_isDSIC`, `mcMechanism_payment_sum_le_cost`).

## Main definitions

* `Cslib.GameTheory.RootedTree`: finite rooted tree `(root, parent)` with `depth`, `IsAncestor`,
  `subtreeNodes`, and `children`.
* `Cslib.GameTheory.orGame`: excludable-resource OR cost-sharing game `c(S) = w` if `(S ∩ U) ≠ ∅`.
* `Cslib.GameTheory.MulticastInstance`: rooted tree with nonnegative link costs `edgeCost` and
  receiver placements `loc`, inducing `toCostSharingGame`.
* `Cslib.GameTheory.MulticastInstance.shShare`, `Cslib.GameTheory.MulticastInstance.shScheme`,
  `Cslib.GameTheory.MulticastInstance.shMechanism`: per-link Shapley shares and Moulin mechanism.
* `Cslib.GameTheory.MulticastInstance.netWelfare`,
  `Cslib.GameTheory.MulticastInstance.IsWelfareMaximizingSet`,
  `Cslib.GameTheory.MulticastInstance.mcReceivers`,
  `Cslib.GameTheory.MulticastInstance.mcMechanism`: net welfare, unique largest maximizer, and
  Clarke VCG Marginal Cost mechanism (`MC`).

## Main results

* `Cslib.GameTheory.shapleyValue_orGame`,
  `Cslib.GameTheory.MulticastInstance.toCostSharingGame_isSubmodular`,
  `Cslib.GameTheory.MulticastInstance.shapleyScheme_share_eq_shShare`,
  `Cslib.GameTheory.MulticastInstance.shMechanism_isGroupStrategyproof`: submodularity of multicast
  cost, per-link Shapley formula, and group-strategyproofness of `SH`.
* `Cslib.GameTheory.MulticastInstance.netWelfare_supermodular`,
  `Cslib.GameTheory.MulticastInstance.isGreatest_isWelfareMaximizingSet_mcReceivers`,
  `Cslib.GameTheory.MulticastInstance.mcMechanism_isDSIC`,
  `Cslib.GameTheory.MulticastInstance.mcMechanism_payment_sum_le_cost`: supermodularity, unique
  largest maximizer, truthfulness, and non-surplus budget bound for `MC`.

## References

* [H. Moulin, S. Shenker, *Strategyproof Sharing of Submodular Costs: Budget Balance versus
  Efficiency*][MoulinShenker2001]
* [J. Feigenbaum, C. H. Papadimitriou, S. Shenker, *Sharing the Cost of Multicast
  Transmissions*][FeigenbaumPapadimitriouShenker2001]
* [K. Jain, M. Mahdian, *Cost Sharing*][JainMahdian2007]
* [J. Feigenbaum, M. Schapira, S. Shenker, *Distributed Algorithmic Mechanism
  Design*][FeigenbaumSchapiraShenker2007]
-/

public section

namespace Cslib.GameTheory

open Finset

/-! ## 1. Rooted multicast trees -/

/-- A rooted tree on vertex type `V`, represented by a distinguished `root` and `parent` pointer
map with `parent root = root` such that iterating `parent` from every vertex reaches `root`. -/
structure RootedTree (V : Type*) where
  /-- The source / root vertex of the multicast tree. -/
  root : V
  /-- Parent pointer (`parent root = root`). -/
  parent : V → V
  /-- The root is a fixed point of `parent`. -/
  parent_root : parent root = root
  /-- Every vertex reaches `root` in finitely many `parent` steps. -/
  reaches_root : ∀ v, ∃ k, parent^[k] v = root

namespace RootedTree

/-- `u` is an **ancestor** of `w` in `T` (reflexively: `u` lies on the path from `w` to `root`). -/
@[expose] def IsAncestor {V : Type*} (T : RootedTree V) (u w : V) : Prop :=
  ∃ k, T.parent^[k] w = u

theorem isAncestor_refl {V : Type*} (T : RootedTree V) (u : V) : T.IsAncestor u u :=
  ⟨0, rfl⟩

theorem isAncestor_root {V : Type*} (T : RootedTree V) (w : V) : T.IsAncestor T.root w :=
  T.reaches_root w

theorem IsAncestor.trans {V : Type*} {T : RootedTree V} {u v w : V}
    (huv : T.IsAncestor u v) (hvw : T.IsAncestor v w) : T.IsAncestor u w :=
  let ⟨k₁, h₁⟩ := huv
  let ⟨k₂, h₂⟩ := hvw
  ⟨k₁ + k₂, by rw [Function.iterate_add_apply, h₂, h₁]⟩

theorem isAncestor_parent_self {V : Type*} (T : RootedTree V) (w : V) :
    T.IsAncestor (T.parent w) w :=
  ⟨1, rfl⟩

section Decidable

variable {V : Type*} [DecidableEq V] (T : RootedTree V)

/-- Distance (number of links) from `v` up to `T.root`. -/
def depth (v : V) : ℕ :=
  Nat.find (T.reaches_root v)

theorem parent_iter_depth (v : V) : T.parent^[T.depth v] v = T.root :=
  Nat.find_spec (T.reaches_root v)

@[simp]
theorem depth_eq_zero_iff {v : V} : T.depth v = 0 ↔ v = T.root :=
  Nat.find_eq_zero (T.reaches_root v)

scoped grind_pattern depth_eq_zero_iff => T.depth v

@[simp]
theorem depth_root : T.depth T.root = 0 :=
  T.depth_eq_zero_iff.mpr rfl

@[scoped grind =]
theorem depth_parent (v : V) : T.depth (T.parent v) = T.depth v - 1 := by
  by_cases hv : v = T.root
  · simp [hv, T.parent_root]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (mt T.depth_eq_zero_iff.mp hv)
    have hle : T.depth (T.parent v) ≤ m := Nat.find_min' _ <| by
      simpa [hm, Function.iterate_succ_apply] using T.parent_iter_depth v
    have hge : T.depth v ≤ T.depth (T.parent v) + 1 := Nat.find_min' _ <| by
      simpa [Function.iterate_succ_apply] using T.parent_iter_depth (T.parent v)
    omega

theorem depth_parent_lt {v : V} (hv : v ≠ T.root) : T.depth (T.parent v) < T.depth v := by
  grind

theorem depth_iterate_parent (k : ℕ) (v : V) : T.depth (T.parent^[k] v) = T.depth v - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    grind

theorem isAncestor_iff_iterate {u w : V} :
    T.IsAncestor u w ↔ T.parent^[T.depth w - T.depth u] w = u ∧ T.depth u ≤ T.depth w := by
  refine ⟨?_, fun ⟨hiter, _⟩ => ⟨T.depth w - T.depth u, hiter⟩⟩
  rintro ⟨k, rfl⟩
  by_cases hroot : T.parent^[k] w = T.root
  · rw [hroot, T.depth_root, Nat.sub_zero]
    exact ⟨T.parent_iter_depth w, Nat.zero_le _⟩
  · have hpos : 0 < T.depth (T.parent^[k] w) := by grind
    rw [T.depth_iterate_parent] at hpos ⊢
    exact ⟨by rw [show T.depth w - (T.depth w - k) = k by omega], by omega⟩

instance instDecidableRelIsAncestor : DecidableRel T.IsAncestor :=
  fun _ _ => decidable_of_iff' _ T.isAncestor_iff_iterate

theorem IsAncestor.depth_le {T : RootedTree V} {u w : V} (h : T.IsAncestor u w) :
    T.depth u ≤ T.depth w :=
  (T.isAncestor_iff_iterate.mp h).2

scoped grind_pattern IsAncestor.depth_le => T.IsAncestor u w

omit [DecidableEq V] in
theorem IsAncestor.antisymm {T : RootedTree V} {u w : V}
    (huw : T.IsAncestor u w) (hwu : T.IsAncestor w u) : u = w := by
  classical
  simpa [Nat.sub_eq_zero_of_le hwu.depth_le] using (T.isAncestor_iff_iterate.mp huw).1.symm

/-- Two ancestors of the same vertex `w` are comparable by depth along the unique root path. -/
theorem IsAncestor.of_ancestors_of_depth_le {T : RootedTree V} {u₁ u₂ w : V}
    (h₁ : T.IsAncestor u₁ w) (h₂ : T.IsAncestor u₂ w) (hd : T.depth u₁ ≤ T.depth u₂) :
    T.IsAncestor u₁ u₂ := by
  obtain ⟨hit₁, _⟩ := T.isAncestor_iff_iterate.mp h₁
  obtain ⟨hit₂, hd₂⟩ := T.isAncestor_iff_iterate.mp h₂
  refine ⟨T.depth u₂ - T.depth u₁, ?_⟩
  conv_rhs => rw [← hit₁]
  rw [← show T.depth u₂ - T.depth u₁ + (T.depth w - T.depth u₂) =
      T.depth w - T.depth u₁ by omega, Function.iterate_add_apply, hit₂]

omit [DecidableEq V] in
theorem IsAncestor.eq_or_isAncestor_parent {T : RootedTree V} {u w : V} (huw : T.IsAncestor u w) :
    w = u ∨ (w ≠ T.root ∧ T.IsAncestor u (T.parent w)) := by
  rcases huw with ⟨_ | m, h⟩
  · exact Or.inl h
  · exact (eq_or_ne w T.root).elim
      (fun hw => Or.inl (by rw [← h, hw, Function.iterate_fixed T.parent_root]))
      (fun hw => Or.inr ⟨hw, m, (Function.iterate_succ_apply T.parent m w).symm.trans h⟩)

section Finite

variable [Fintype V]

/-- Direct children `{c ≠ root | parent c = u}` of vertex `u`. -/
def children (u : V) : Finset V :=
  Finset.univ.filter fun c => c ≠ T.root ∧ T.parent c = u

@[simp]
theorem mem_children {u c : V} : c ∈ T.children u ↔ c ≠ T.root ∧ T.parent c = u :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ c))

theorem depth_of_mem_children {u c : V} (hc : c ∈ T.children u) : T.depth c = T.depth u + 1 := by
  have := T.mem_children.mp hc
  grind

scoped grind_pattern depth_of_mem_children => c ∈ T.children u

/-- Subtree of descendants `{w | IsAncestor u w}` rooted at `u`. -/
def subtreeNodes (u : V) : Finset V :=
  Finset.univ.filter (T.IsAncestor u)

@[simp]
theorem mem_subtreeNodes {u w : V} : w ∈ T.subtreeNodes u ↔ T.IsAncestor u w :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ w))

@[simp]
theorem subtreeNodes_root : T.subtreeNodes T.root = Finset.univ := by
  ext w
  simp [T.isAncestor_root w]

theorem notMem_biUnion_children_subtreeNodes (u : V) :
    u ∉ (T.children u).biUnion T.subtreeNodes := by
  simp only [Finset.mem_biUnion, mem_subtreeNodes]
  rintro ⟨c, hc, hcu⟩
  grind

theorem pairwiseDisjoint_children_subtreeNodes (u : V) :
    (T.children u : Set V).PairwiseDisjoint T.subtreeNodes := fun _ hc₁ _ hc₂ hne =>
  Finset.disjoint_left.mpr fun _ hw₁ hw₂ => hne <| by
    rw [mem_subtreeNodes] at hw₁ hw₂
    exact (hw₁.of_ancestors_of_depth_le hw₂ (by grind)).antisymm
      (hw₂.of_ancestors_of_depth_le hw₁ (by grind))

/-- Rooted-subtree decomposition: `subtreeNodes u` is the disjoint union of `{u}` and the subtrees
of `u`'s children. -/
theorem subtreeNodes_eq_insert_biUnion (u : V) :
    T.subtreeNodes u = insert u ((T.children u).biUnion T.subtreeNodes) := by
  ext w
  simp only [mem_subtreeNodes, Finset.mem_insert, Finset.mem_biUnion, mem_children]
  refine ⟨fun huw => ?_, fun h => h.elim (· ▸ T.isAncestor_refl w)
    fun ⟨c, ⟨_, hpc⟩, hcw⟩ => (hpc ▸ T.isAncestor_parent_self c).trans hcw⟩
  by_cases hwu : w = u
  · exact Or.inl hwu
  · obtain ⟨hit, hle⟩ := T.isAncestor_iff_iterate.mp huw
    have hlt : T.depth u < T.depth w := lt_of_le_of_ne hle fun h => hwu (by simpa [h] using hit)
    let k := T.depth w - (T.depth u + 1)
    have hdc : T.depth (T.parent^[k] w) = T.depth u + 1 := by
      rw [T.depth_iterate_parent]
      omega
    refine Or.inr ⟨T.parent^[k] w, ⟨by grind, ?_⟩, k, rfl⟩
    rwa [show T.depth w - T.depth u = k + 1 by omega, Function.iterate_succ_apply'] at hit

/-- Maximum depth across `V`, used for well-founded bottom-up recursion on `T`. -/
def maxDepth : ℕ :=
  Finset.univ.sup T.depth

theorem depth_le_maxDepth (v : V) : T.depth v ≤ T.maxDepth :=
  Finset.le_sup (f := T.depth) (Finset.mem_univ v)

scoped grind_pattern depth_le_maxDepth => T.depth v

end Finite

end Decidable

end RootedTree

/-! ## 2. Excludable-link OR game, multicast cost sharing, and Shapley (`SH`) -/

open Classical in
/-- **Excludable-resource OR game** `orGame U w`: coalition `S` incurs fixed cost `w` if at least
one member of `S` belongs to the user set `U`, and `0` otherwise. -/
noncomputable def orGame {B : Type*} (U : Finset B) (w : ℝ) : CostSharingGame B where
  cost S := if ∃ i ∈ S, i ∈ U then w else 0
  cost_empty := by simp

open Classical in
@[simp]
theorem orGame_cost {B : Type*} (U : Finset B) (w : ℝ) (S : Finset B) :
    (orGame U w).cost S = if ∃ i ∈ S, i ∈ U then w else 0 := by
  rfl

private theorem indicator_exists_submodular {B : Type*} [DecidableEq B] (P : B → Prop)
    {w : ℝ} (hw : 0 ≤ w) (R S : Finset B)
    {_ : Decidable (∃ i ∈ R ∪ S, P i)} {_ : Decidable (∃ i ∈ R ∩ S, P i)}
    {_ : Decidable (∃ i ∈ R, P i)} {_ : Decidable (∃ i ∈ S, P i)} :
    (if ∃ i ∈ R ∪ S, P i then w else 0) + (if ∃ i ∈ R ∩ S, P i then w else 0) ≤
      (if ∃ i ∈ R, P i then w else 0) + (if ∃ i ∈ S, P i then w else 0) := by
  split_ifs <;> first | linarith | grind

theorem orGame_isSubmodular {B : Type*} [DecidableEq B] (U : Finset B) {w : ℝ} (hw : 0 ≤ w) :
    (orGame U w).IsSubmodular := fun S T => by
  simp only [orGame_cost]
  exact indicator_exists_submodular (· ∈ U) hw S T

/-- The Shapley value of `orGame U w` splits `w` equally among `U` (`w / |U|`) and assigns `0`
outside `U`. -/
theorem shapleyValue_orGame {B : Type*} [Fintype B] [DecidableEq B]
    (U : Finset B) (w : ℝ) (i : B) :
    shapleyValue (orGame U w) i = if i ∈ U then w / (U.card : ℝ) else 0 := by
  have hdum : ∀ j ∉ U, shapleyValue (orGame U w) j = 0 := fun j hjU =>
    shapleyValue_satisfiesDummy (orGame U w) j fun S _ => by
      simp only [orGame_cost, Finset.exists_mem_insert, hjU, false_or]
      split_ifs <;> rfl
  have hsym : ∀ j ∈ U, ∀ k ∈ U, shapleyValue (orGame U w) j = shapleyValue (orGame U w) k :=
    fun j hjU k hkU => shapleyValue_isSymmetric (orGame U w) j k fun S _ _ => by
      simp only [orGame_cost,
        show ∃ x ∈ insert j S, x ∈ U from ⟨j, Finset.mem_insert_self j S, hjU⟩,
        show ∃ x ∈ insert k S, x ∈ U from ⟨k, Finset.mem_insert_self k S, hkU⟩, ↓reduceIte]
  split_ifs with hiU
  · have htot := shapleyValue_isEfficient (orGame U w)
    rw [show (orGame U w).cost Finset.univ = w from by
        simp only [orGame_cost,
          show ∃ x ∈ (Finset.univ : Finset B), x ∈ U from ⟨i, Finset.mem_univ i, hiU⟩, ↓reduceIte],
      ← Finset.sum_subset (Finset.subset_univ U) fun j _ hjU => hdum j hjU,
      Finset.sum_congr rfl fun j hj => hsym j hj i hiU,
      Finset.sum_const, nsmul_eq_mul, mul_comm] at htot
    exact eq_div_of_mul_eq (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiU⟩)).ne' htot
  · exact hdum i hiU

/-- A **multicast routing cost-sharing instance** ([FeigenbaumPapadimitriouShenker2001];
[MoulinShenker2001]) on a rooted tree `tree : RootedTree V` with nonnegative link costs `edgeCost`
(`edgeCost tree.root = 0`) and receiver node placements `loc : A → V`. -/
structure MulticastInstance (V A : Type*) where
  /-- Underlying rooted multicast routing tree. -/
  tree : RootedTree V
  /-- Nonnegative cost of the link `(tree.parent v, v)` entering `v` (`0` at `tree.root`). -/
  edgeCost : V → ℝ
  /-- The root carries no incoming link cost. -/
  edgeCost_root : edgeCost tree.root = 0
  /-- Link costs are nonnegative. -/
  edgeCost_nonneg : ∀ v, 0 ≤ edgeCost v
  /-- Node of `tree` at which each receiver `i : A` resides. -/
  loc : A → V

namespace MulticastInstance

section CostAndShapley

variable {V A : Type*} [Fintype V] [DecidableEq V] (M : MulticastInstance V A)

/-- Non-root tree links traversed by the minimal multicast subtree serving coalition `R`. -/
def activeLinks (R : Finset A) : Finset V :=
  Finset.univ.filter fun v => v ≠ M.tree.root ∧ ∃ i ∈ R, M.tree.IsAncestor v (M.loc i)

@[simp]
theorem mem_activeLinks {R : Finset A} {v : V} :
    v ∈ M.activeLinks R ↔ v ≠ M.tree.root ∧ ∃ i ∈ R, M.tree.IsAncestor v (M.loc i) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v))

/-- Cooperative TU cost-sharing game induced by `M`: serving `R` costs the sum of `edgeCost` over
`M.activeLinks R`. -/
def toCostSharingGame : CostSharingGame A where
  cost R := ∑ v ∈ M.activeLinks R, M.edgeCost v
  cost_empty := by simp [activeLinks]

theorem toCostSharingGame_cost (R : Finset A) :
    M.toCostSharingGame.cost R = ∑ v ∈ M.activeLinks R, M.edgeCost v := by
  rfl

/-- Equivalent sum over all `v : V` (since `edgeCost tree.root = 0`). -/
theorem toCostSharingGame_cost_eq_sum (R : Finset A) :
    M.toCostSharingGame.cost R =
      ∑ v : V, if ∃ i ∈ R, M.tree.IsAncestor v (M.loc i) then M.edgeCost v else 0 := by
  rw [toCostSharingGame_cost, activeLinks, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v = M.tree.root <;> simp [hv, M.edgeCost_root]

theorem toCostSharingGame_eq_sum_orGame [Fintype A] :
    M.toCostSharingGame =
      ∑ v : V, orGame (Finset.univ.filter fun i : A => M.tree.IsAncestor v (M.loc i))
        (M.edgeCost v) := by
  classical
  ext R
  rw [CostSharingGame.sum_cost, toCostSharingGame_cost_eq_sum]
  exact Finset.sum_congr rfl fun v _ => by simp [orGame_cost]

theorem restrict_toCostSharingGame_eq_sum_orGame (R : Finset A) :
    M.toCostSharingGame.restrict R =
      ∑ v : V, orGame (Finset.univ.filter fun x : R => M.tree.IsAncestor v (M.loc x.val))
        (M.edgeCost v) := by
  classical
  ext S
  rw [CostSharingGame.sum_cost, CostSharingGame.restrict_cost, toCostSharingGame_cost_eq_sum]
  exact Finset.sum_congr rfl fun v _ => by simp [orGame_cost]

theorem toCostSharingGame_mono : Monotone M.toCostSharingGame.cost := fun R S hRS => by
  simp only [toCostSharingGame_cost_eq_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs <;> first | exact le_rfl | exact M.edgeCost_nonneg v | grind

/-- Multicast tree cost `M.toCostSharingGame` is submodular ([MoulinShenker2001];
[FeigenbaumPapadimitriouShenker2001]). -/
theorem toCostSharingGame_isSubmodular [DecidableEq A] : M.toCostSharingGame.IsSubmodular := by
  intro R S
  simp only [toCostSharingGame_cost_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ =>
    indicator_exists_submodular (fun i => M.tree.IsAncestor v (M.loc i)) (M.edgeCost_nonneg v) R S

theorem toCostSharingGame_isNonneg : M.toCostSharingGame.IsNonneg :=
  fun _ => Finset.sum_nonneg fun v _ => M.edgeCost_nonneg v

section ShapleyMulticast

variable [DecidableEq A]

/-- Closed-form **Shapley multicast cost share (`SH`)** ([MoulinShenker2001];
[FeigenbaumPapadimitriouShenker2001]): each active link `v` on the path from `root` to `M.loc i`
divides `M.edgeCost v` equally among the serviced receivers in `R` downstream of `v`. -/
noncomputable def shShare (R : Finset A) (i : A) : ℝ :=
  if i ∈ R then
    ∑ v : V with M.tree.IsAncestor v (M.loc i),
      M.edgeCost v / ((R.filter fun j => M.tree.IsAncestor v (M.loc j)).card : ℝ)
  else 0

theorem shShare_apply (R : Finset A) (i : A) :
    M.shShare R i =
      if i ∈ R then
        ∑ v : V with M.tree.IsAncestor v (M.loc i),
          M.edgeCost v / ((R.filter fun j => M.tree.IsAncestor v (M.loc j)).card : ℝ)
      else 0 := by
  rfl

private theorem shapleyValue_sum {B ι : Type*} [Fintype B] [DecidableEq B]
    (s : Finset ι) (f : ι → CostSharingGame B) (x : B) :
    shapleyValue (∑ k ∈ s, f k) x = ∑ k ∈ s, shapleyValue (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact shapleyValue_satisfiesDummy 0 x fun _ _ => rfl
  | insert k s hks ih =>
    rw [Finset.sum_insert hks,
      congrFun (shapleyValue_isAdditive (f k) (∑ l ∈ s, f l)) x,
      Pi.add_apply, ih, Finset.sum_insert hks]

/-- **Per-link decomposition of the Shapley multicast scheme** ([MoulinShenker2001];
[FeigenbaumPapadimitriouShenker2001]): the coalition-restricted Shapley share
`M.toCostSharingGame.shapleyScheme.share R i` equals `M.shShare R i`. -/
theorem shapleyScheme_share_eq_shShare (R : Finset A) (i : A) :
    M.toCostSharingGame.shapleyScheme.share R i = M.shShare R i := by
  by_cases hi : i ∈ R
  · rw [CostSharingGame.shapleyScheme_eq_restrict M.toCostSharingGame hi,
      M.restrict_toCostSharingGame_eq_sum_orGame R, shapleyValue_sum]
    simp only [shShare, hi, ↓reduceIte, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [shapleyValue_orGame]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs
    · congr 2
      rw [Finset.univ_eq_attach, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      exact congrArg Finset.card <| by
        ext a
        simp [and_comm]
    · rfl
  · simp [shShare, hi]

/-- The **Shapley multicast cost-sharing scheme (`SH`)**, defined by the closed-form equal
per-link split `M.shShare`. -/
noncomputable def shScheme : CostSharingScheme A where
  share := M.shShare
  share_eq_zero_of_not_mem {_ _} hi := by simp [shShare, hi]

@[simp]
theorem shScheme_share (R : Finset A) (i : A) : M.shScheme.share R i = M.shShare R i := by
  rfl

theorem shScheme_eq_shapleyScheme : M.shScheme = M.toCostSharingGame.shapleyScheme := by
  ext R i
  exact (M.shapleyScheme_share_eq_shShare R i).symm

theorem shScheme_isNonneg : M.shScheme.IsNonneg := fun R i => by
  rw [shScheme_share, shShare_apply]
  split_ifs
  · exact Finset.sum_nonneg fun v _ => div_nonneg (M.edgeCost_nonneg v) (Nat.cast_nonneg _)
  · exact le_rfl

theorem shScheme_isBudgetBalanced : M.shScheme.IsBudgetBalanced M.toCostSharingGame 1 :=
  M.shScheme_eq_shapleyScheme ▸ M.toCostSharingGame.shapleyScheme_isBudgetBalanced

theorem shScheme_isCrossMonotone : M.shScheme.IsCrossMonotone :=
  M.shScheme_eq_shapleyScheme ▸ M.toCostSharingGame_isSubmodular.shapleyScheme_isCrossMonotone

theorem shScheme_inCore_univ [Fintype A] :
    M.toCostSharingGame.InCore (M.shScheme.share Finset.univ) :=
  M.shScheme.inCore_univ M.shScheme_isBudgetBalanced M.shScheme_isCrossMonotone

/-- The **Shapley (`SH`) multicast mechanism** `M.shScheme.moulinMechanism`
([MoulinShenker2001]; [FeigenbaumPapadimitriouShenker2001]). -/
noncomputable def shMechanism [Fintype A] : CostSharingMechanism A :=
  M.shScheme.moulinMechanism

@[simp]
theorem shMechanism_serviced [Fintype A] (b : A → ℝ) :
    M.shMechanism.serviced b = M.shScheme.moulinServiced b := by
  exact M.shScheme.moulinMechanism_serviced b

@[simp]
theorem shMechanism_payment [Fintype A] (b : A → ℝ) (i : A) :
    M.shMechanism.payment b i = M.shShare (M.shScheme.moulinServiced b) i := by
  unfold shMechanism
  rw [M.shScheme.moulinMechanism_payment, M.shScheme_share]

/-- **`SH` is group-strategyproof** ([MoulinShenker2001];
[FeigenbaumSchapiraShenker2007]). -/
theorem shMechanism_isGroupStrategyproof [Fintype A] : M.shMechanism.IsGroupStrategyproof :=
  M.shScheme.moulinMechanism_isGroupStrategyproof M.shScheme_isCrossMonotone

theorem shMechanism_isBudgetBalanced [Fintype A] :
    M.shMechanism.IsBudgetBalanced M.toCostSharingGame 1 :=
  M.shScheme.moulinMechanism_isBudgetBalanced M.shScheme_isBudgetBalanced

theorem shMechanism_noPositiveTransfers [Fintype A] : M.shMechanism.NoPositiveTransfers :=
  M.shScheme.moulinMechanism_noPositiveTransfers M.shScheme_isNonneg

theorem shMechanism_voluntaryParticipation [Fintype A] : M.shMechanism.VoluntaryParticipation :=
  M.shScheme.moulinMechanism_voluntaryParticipation

theorem shMechanism_consumerSovereignty [Fintype A] : M.shMechanism.ConsumerSovereignty :=
  M.shScheme.moulinMechanism_consumerSovereignty

end ShapleyMulticast

/-! ## 3. Marginal Cost (`MC` / Clarke VCG) multicast mechanism -/

/-- Net social welfare `(∑ i ∈ R, b i) - cost R` of serving coalition `R` under reported bids `b`
([FeigenbaumPapadimitriouShenker2001]). -/
def netWelfare (b : A → ℝ) (R : Finset A) : ℝ :=
  (∑ i ∈ R, b i) - M.toCostSharingGame.cost R

@[simp]
theorem netWelfare_empty (b : A → ℝ) : M.netWelfare b ∅ = 0 := by
  simp [netWelfare]

theorem netWelfare_apply (b : A → ℝ) (R : Finset A) :
    M.netWelfare b R = (∑ i ∈ R, b i) - M.toCostSharingGame.cost R := by
  rfl

/-- **Supermodularity of net welfare** on multicast trees ([FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007]). -/
theorem netWelfare_supermodular [DecidableEq A] (b : A → ℝ) (R S : Finset A) :
    M.netWelfare b R + M.netWelfare b S ≤
      M.netWelfare b (R ∪ S) + M.netWelfare b (R ∩ S) := by
  simp only [netWelfare]
  linarith [Finset.sum_union_inter (s₁ := R) (s₂ := S) (f := b),
    M.toCostSharingGame_isSubmodular R S]

/-- Coalition `R` maximizes reported net social welfare `M.netWelfare b`. -/
@[expose] def IsWelfareMaximizingSet (b : A → ℝ) (R : Finset A) : Prop :=
  ∀ S : Finset A, M.netWelfare b S ≤ M.netWelfare b R

theorem IsWelfareMaximizingSet.union [DecidableEq A] {M : MulticastInstance V A}
    {b : A → ℝ} {R S : Finset A}
    (hR : M.IsWelfareMaximizingSet b R) (hS : M.IsWelfareMaximizingSet b S) :
    M.IsWelfareMaximizingSet b (R ∪ S) := fun T =>
  (hR T).trans (by linarith [M.netWelfare_supermodular b R S, hS (R ∩ S)])

section FintypeAgentsOnly

variable [Fintype A]

/-- Maximum reported net social welfare `max_R netWelfare b R` (`≥ 0`). -/
noncomputable def maxNetWelfare (b : A → ℝ) : ℝ :=
  letI := Classical.decEq A
  Finset.univ.sup' Finset.univ_nonempty (M.netWelfare b)

theorem netWelfare_le_maxNetWelfare (b : A → ℝ) (R : Finset A) :
    M.netWelfare b R ≤ M.maxNetWelfare b := by
  classical
  exact Finset.le_sup' (M.netWelfare b) (Finset.mem_univ R)

theorem maxNetWelfare_nonneg (b : A → ℝ) : 0 ≤ M.maxNetWelfare b := by
  simpa using M.netWelfare_le_maxNetWelfare b ∅

theorem isWelfareMaximizingSet_iff_eq_maxNetWelfare {b : A → ℝ} {R : Finset A} :
    M.IsWelfareMaximizingSet b R ↔ M.netWelfare b R = M.maxNetWelfare b := by
  classical
  exact ⟨fun h => le_antisymm (M.netWelfare_le_maxNetWelfare b R)
      (Finset.sup'_le _ _ fun S _ => h S),
    fun h S => (M.netWelfare_le_maxNetWelfare b S).trans_eq h.symm⟩

end FintypeAgentsOnly

section FiniteAgents

variable [Fintype A] [DecidableEq A]

open Classical in
/-- The **unique largest welfare-maximizing receiver coalition** `mcReceivers b`: the union of all
coalitions maximizing `M.netWelfare b` ([FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007]). -/
noncomputable def mcReceivers (b : A → ℝ) : Finset A :=
  ((Finset.univ : Finset (Finset A)).filter (M.IsWelfareMaximizingSet b)).biUnion id

/-- **Unique largest welfare-maximizing coalition** ([FeigenbaumPapadimitriouShenker2001];
[FeigenbaumSchapiraShenker2007]): `mcReceivers b` is itself welfare-maximizing and contains every
welfare-maximizing coalition (`IsGreatest {R | IsWelfareMaximizingSet b R} (mcReceivers b)`). -/
theorem isGreatest_isWelfareMaximizingSet_mcReceivers (b : A → ℝ) :
    IsGreatest {R : Finset A | M.IsWelfareMaximizingSet b R} (M.mcReceivers b) := by
  classical
  obtain ⟨R₀, _, hR₀⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Finset A)) (M.netWelfare b) Finset.univ_nonempty
  have hbi : ∀ {U : Finset (Finset A)}, U.Nonempty →
      (∀ R ∈ U, M.IsWelfareMaximizingSet b R) → M.IsWelfareMaximizingSet b (U.biUnion id) := by
    intro U hU
    induction hU using Finset.Nonempty.cons_induction with
    | singleton R => simp
    | cons R U _ _ ih =>
      intro hall
      rw [Finset.cons_eq_insert, Finset.biUnion_insert]
      exact (hall R (Finset.mem_cons_self R U)).union
        (ih fun S hS => hall S (Finset.mem_cons.mpr (Or.inr hS)))
  exact ⟨hbi ⟨R₀, Finset.mem_filter.mpr ⟨Finset.mem_univ R₀, fun S => hR₀ S (Finset.mem_univ S)⟩⟩
      fun _ hR => (Finset.mem_filter.mp hR).2,
    fun R hR => Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR⟩)⟩

theorem netWelfare_mcReceivers (b : A → ℝ) :
    M.netWelfare b (M.mcReceivers b) = M.maxNetWelfare b :=
  M.isWelfareMaximizingSet_iff_eq_maxNetWelfare.mp
    (M.isGreatest_isWelfareMaximizingSet_mcReceivers b).1

/-- Maximum reported net social welfare achievable by coalitions excluding receiver `i`. -/
@[expose] noncomputable def maxNetWelfareWithout (b : A → ℝ) (i : A) : ℝ :=
  ((Finset.univ : Finset (Finset A)).filter fun R => i ∉ R).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, Finset.notMem_empty i⟩⟩ (M.netWelfare b)

theorem netWelfare_le_maxNetWelfareWithout {b : A → ℝ} {i : A} {R : Finset A} (hi : i ∉ R) :
    M.netWelfare b R ≤ M.maxNetWelfareWithout b i :=
  Finset.le_sup' (M.netWelfare b) (Finset.mem_filter.mpr ⟨Finset.mem_univ R, hi⟩)

theorem maxNetWelfareWithout_le_maxNetWelfare (b : A → ℝ) (i : A) :
    M.maxNetWelfareWithout b i ≤ M.maxNetWelfare b :=
  Finset.sup'_le _ _ fun R _ => M.netWelfare_le_maxNetWelfare b R

theorem maxNetWelfareWithout_update (b : A → ℝ) (i : A) (x : ℝ) :
    M.maxNetWelfareWithout (Function.update b i x) i = M.maxNetWelfareWithout b i :=
  Finset.sup'_congr _ rfl fun _ hR =>
    congrArg (· - _) <| Finset.sum_update_of_notMem (Finset.mem_filter.mp hR).2 b x

/-- The **Marginal Cost (`MC` / Clarke VCG) multicast mechanism**
([FeigenbaumPapadimitriouShenker2001]; [FeigenbaumSchapiraShenker2007]):
serves `mcReceivers b` and charges each served receiver `i` its Clarke pivot payment
`maxNetWelfareWithout b i - (netWelfare b (mcReceivers b) - b i)`. -/
noncomputable def mcMechanism : CostSharingMechanism A where
  serviced := M.mcReceivers
  payment b i :=
    if i ∈ M.mcReceivers b then
      M.maxNetWelfareWithout b i - (M.netWelfare b (M.mcReceivers b) - b i)
    else 0

@[simp]
theorem mcMechanism_serviced (b : A → ℝ) : M.mcMechanism.serviced b = M.mcReceivers b := by
  rfl

theorem mcMechanism_payment_of_mem {b : A → ℝ} {i : A} (hi : i ∈ M.mcReceivers b) :
    M.mcMechanism.payment b i =
      M.maxNetWelfareWithout b i - (M.netWelfare b (M.mcReceivers b) - b i) := by
  simp [mcMechanism, hi]

theorem mcMechanism_payment_of_notMem {b : A → ℝ} {i : A} (hi : i ∉ M.mcReceivers b) :
    M.mcMechanism.payment b i = 0 := by
  simp [mcMechanism, hi]

theorem mcMechanism_utility_eq (u b : A → ℝ) (i : A) :
    M.mcMechanism.utility u b i =
      M.netWelfare (Function.update b i (u i)) (M.mcReceivers b) -
        M.maxNetWelfareWithout b i := by
  rw [CostSharingMechanism.utility_eq]
  simp only [mcMechanism, netWelfare]
  by_cases hi : i ∈ M.mcReceivers b
  · rw [Finset.sum_apply_update_eq_add_sub_of_mem hi (fun _ x => x) b (u i)]
    simp only [hi, ↓reduceIte]
    ring
  · have heq_w : M.maxNetWelfareWithout b i = M.netWelfare b (M.mcReceivers b) :=
      le_antisymm ((M.maxNetWelfareWithout_le_maxNetWelfare b i).trans_eq
        (M.netWelfare_mcReceivers b).symm) (M.netWelfare_le_maxNetWelfareWithout hi)
    rw [Finset.sum_update_of_notMem hi b (u i), heq_w, M.netWelfare_apply]
    simp only [hi, ↓reduceIte]
    ring

/-- **Dominant-strategy truthfulness of `mcMechanism` on all real profiles**: reporting `u i`
weakly dominates any misreport `b i`. -/
theorem mcMechanism_utility_le_truthful (u b : A → ℝ) (i : A) :
    M.mcMechanism.utility u b i ≤ M.mcMechanism.utility u (Function.update b i (u i)) i := by
  rw [M.mcMechanism_utility_eq, M.mcMechanism_utility_eq, Function.update_idem,
    M.maxNetWelfareWithout_update]
  linarith [(M.isGreatest_isWelfareMaximizingSet_mcReceivers (Function.update b i (u i))).1
    (M.mcReceivers b)]

theorem mcMechanism_isDSIC : M.mcMechanism.toSingleParameterMechanism.IsDSIC := by
  intro i b v _ _
  have hv : v = Function.update b i v i := (Function.update_self i v b).symm
  rw [hv, CostSharingMechanism.toSingleParameterMechanism_utility,
    CostSharingMechanism.toSingleParameterMechanism_utility]
  simpa [Function.update_idem] using M.mcMechanism_utility_le_truthful (Function.update b i v) b i

theorem mcMechanism_voluntaryParticipation : M.mcMechanism.VoluntaryParticipation :=
  ⟨fun _ _ hi => M.mcMechanism_payment_of_notMem hi, fun b i hi => by
    rw [M.mcMechanism_payment_of_mem hi, M.netWelfare_mcReceivers]
    linarith [M.maxNetWelfareWithout_le_maxNetWelfare b i]⟩

/-- Each served receiver under `mcMechanism` pays at least its marginal cost
`cost (mcReceivers b) - cost (mcReceivers b \ {i}) ≥ 0`. -/
theorem cost_sub_erase_le_mcMechanism_payment {b : A → ℝ} {i : A} (hi : i ∈ M.mcReceivers b) :
    M.toCostSharingGame.cost (M.mcReceivers b) -
        M.toCostSharingGame.cost ((M.mcReceivers b).erase i) ≤
      M.mcMechanism.payment b i := by
  rw [M.mcMechanism_payment_of_mem hi]
  have her :=
    M.netWelfare_le_maxNetWelfareWithout (b := b) (Finset.notMem_erase i (M.mcReceivers b))
  simp only [netWelfare, ← Finset.sum_erase_add _ b hi] at her ⊢
  linarith

theorem mcMechanism_noPositiveTransfers : M.mcMechanism.NoPositiveTransfers := fun b i => by
  by_cases hi : i ∈ M.mcReceivers b
  · linarith [M.toCostSharingGame_mono (Finset.erase_subset i (M.mcReceivers b)),
      M.cost_sub_erase_le_mcMechanism_payment hi]
  · rw [M.mcMechanism_payment_of_notMem hi]

/-- **`mcMechanism` never runs a budget surplus** ([MoulinShenker2001];
[FeigenbaumPapadimitriouShenker2001]): for every real bid profile `b`, total VCG payments are at
most `cost (mcReceivers b)` (so `MC` either breaks even or incurs a budget deficit). -/
theorem mcMechanism_payment_sum_le_cost (b : A → ℝ) :
    ∑ i ∈ M.mcMechanism.serviced b, M.mcMechanism.payment b i ≤
      M.toCostSharingGame.cost (M.mcMechanism.serviced b) := by
  set R := M.mcReceivers b
  have hex : ∀ i : A, ∃ T : Finset A, i ∉ T ∧ T ⊆ R ∧
      M.netWelfare b T = M.maxNetWelfareWithout b i := fun i => by
    obtain ⟨W, hW_mem, hW_eq⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.univ.filter fun S : Finset A => i ∉ S) ⟨∅, by simp⟩ (M.netWelfare b)
    have hiRW : i ∉ R ∩ W := fun h => (Finset.mem_filter.mp hW_mem).2 (Finset.mem_inter.mp h).2
    refine ⟨R ∩ W, hiRW, Finset.inter_subset_left,
      le_antisymm (M.netWelfare_le_maxNetWelfareWithout hiRW) ?_⟩
    unfold maxNetWelfareWithout
    linarith [hW_eq, M.netWelfare_supermodular b R W,
      (M.isGreatest_isWelfareMaximizingSet_mcReceivers b).1 (R ∪ W)]
  choose T hTi hTR hTeq using hex
  have hgap : ∀ S : Finset A,
      M.netWelfare b R - M.netWelfare b (R.filter fun x => ∀ i ∈ S, x ∈ T i) ≤
        ∑ i ∈ S, (M.netWelfare b R - M.netWelfare b (T i)) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hjS ih =>
      let IS := R.filter fun x => ∀ i ∈ S, x ∈ T i
      have hflt : (R.filter fun x => ∀ i ∈ insert j S, x ∈ T i) = T j ∩ IS := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, Finset.mem_inter, IS]
        grind
      rw [hflt, Finset.sum_insert hjS]
      linarith [M.netWelfare_supermodular b (T j) IS,
        (M.isGreatest_isWelfareMaximizingSet_mcReceivers b).1 (T j ∪ IS)]
  have hempty : (R.filter fun x => ∀ i ∈ R, x ∈ T i) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx =>
      hTi x ((Finset.mem_filter.mp hx).2 x (Finset.mem_filter.mp hx).1)
  have hmain := hgap R
  rw [hempty, M.netWelfare_empty, sub_zero] at hmain
  have hpay_sum : ∑ i ∈ R, M.mcMechanism.payment b i =
      (∑ i ∈ R, b i) - ∑ i ∈ R, (M.netWelfare b R - M.netWelfare b (T i)) := by
    rw [Finset.sum_congr rfl fun i hi => M.mcMechanism_payment_of_mem hi]
    sum_ring [hTeq]
  change ∑ i ∈ R, M.mcMechanism.payment b i ≤ M.toCostSharingGame.cost R
  linarith [M.netWelfare_apply b R]

end FiniteAgents

end CostAndShapley

end MulticastInstance

end Cslib.GameTheory
