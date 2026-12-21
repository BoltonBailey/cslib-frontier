/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement

/-!
# Removing repeated decision-tree queries

`prune` remembers every observed answer in a partial assignment. Queries already answered are
skipped. On agreeing inputs it preserves evaluation and decreases pointwise natural weighted
cost; on a finite coordinate space its depth is bounded by the initially free coordinates.

A pruned tree never queries a coordinate twice on a path
(`DecisionTree.queriesDistinctFrom_prune`), as the book insists for decision trees
[O'Donnell, Definition 3.13][ODonnell2014], and it has no more leaves than the original
(`DecisionTree.leafCount_prune_le`). So bounds in terms of the leaves of trees without repeated
queries transfer to every tree.

## Main definitions

* `Cslib.DecisionTree.prune`: remove queries already fixed along the execution path.
* `Cslib.DecisionTree.QueriesDistinctFrom`, `Cslib.DecisionTree.QueriesDistinct`: no path queries
  a coordinate twice.

## Main results

* `Cslib.DecisionTree.eval_prune_of_agrees`: agreeing inputs retain their output.
* `Cslib.DecisionTree.weightedCost_prune_le_of_agrees`: their weighted query cost does not grow.
* `Cslib.DecisionTree.queries_prune_subset_of_agrees`,
  `Cslib.DecisionTree.queries_prune_empty_subset`: pruning only removes queried coordinates.
* `Cslib.DecisionTree.depth_prune_le`, `Cslib.DecisionTree.depth_prune_le_card_free`: pruning
  never increases structural depth and bounds it by the initially free coordinates.
* `Cslib.DecisionTree.queriesDistinctFrom_prune`, `Cslib.DecisionTree.leafCount_prune_le`,
  `Cslib.DecisionTree.QueriesDistinctFrom.queries_update_of_mem`: pruned trees never repeat a
  query, do not depend on coordinates in the forbidden set, and have no more leaves.
* `Cslib.DecisionTree.QueriesDistinctFrom.exists_card_queries_eq_depth`: some input makes a tree
  without repeated queries query as many variables as its depth.
* `Cslib.DecisionTree.complexity_eval_fill_le`: a tree that queries few of the variables a
  restriction leaves free computes a function of small decision tree complexity under it.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.DecisionTree

open BitString

variable {ι β : Type*} [DecidableEq ι]

/-- Prune queries whose answers are known, recording each newly queried coordinate before
recursing. Unlike `restrict`, the assignment grows along each branch. -/
@[expose] def prune : DecisionTree ι β → PartialAssignment ι → DecisionTree ι β
  | leaf b, _ => leaf b
  | node i left right, ρ => match ρ i with
    | some false => left.prune ρ
    | some true => right.prune ρ
    | none => node i (left.prune (Function.update ρ i (some false)))
        (right.prune (Function.update ρ i (some true)))

private theorem prune_spec (t : DecisionTree ι β) (ρ : PartialAssignment ι)
    (x : ι → Bool) (hx : ρ.Agrees x) (w : ι → ℕ) :
    (t.prune ρ).eval x = t.eval x ∧
      (t.prune ρ).weightedCost w x ≤ t.weightedCost w x ∧
      (t.prune ρ).queries x ⊆ t.queries x := by
  fun_induction prune t ρ with
  | case1 => exact ⟨rfl, le_rfl, Finset.Subset.rfl⟩
  | case2 i _ _ _ hρ ih | case3 i _ _ _ hρ ih =>
    obtain ⟨he, hc, hq⟩ := ih hx
    simp only [eval_node, weightedCost_node, queries_node, hx i _ hρ,
      Bool.cond_false, Bool.cond_true]
    exact ⟨he, Nat.le_add_right_of_le hc, hq.trans (Finset.subset_insert i _)⟩
  | case4 i _ _ _ _ ihl ihr =>
    cases hxi : x i <;>
      simp only [eval_node, weightedCost_node, queries_node, hxi, Bool.cond_false, Bool.cond_true]
    · obtain ⟨he, hc, hq⟩ := ihl (hx.update hxi)
      exact ⟨he, Nat.add_le_add_right hc _, Finset.insert_subset_insert i hq⟩
    · obtain ⟨he, hc, hq⟩ := ihr (hx.update hxi)
      exact ⟨he, Nat.add_le_add_right hc _, Finset.insert_subset_insert i hq⟩

/-- Pruning preserves evaluation on inputs agreeing with the initial assignment. -/
theorem eval_prune_of_agrees (t : DecisionTree ι β) (ρ : PartialAssignment ι)
    {x : ι → Bool} (hx : ρ.Agrees x) : (t.prune ρ).eval x = t.eval x :=
  (prune_spec t ρ x hx (fun _ => 0)).1

/-- Pruning never increases the weighted cost on an agreeing input. Costs may be zero. -/
theorem weightedCost_prune_le_of_agrees (t : DecisionTree ι β) (ρ : PartialAssignment ι)
    {x : ι → Bool} (hx : ρ.Agrees x) (w : ι → ℕ) :
    (t.prune ρ).weightedCost w x ≤ t.weightedCost w x :=
  (prune_spec t ρ x hx w).2.1

/-- Pruning never increases the structural depth of a decision tree. -/
theorem depth_prune_le (t : DecisionTree ι β) (ρ : PartialAssignment ι) :
    (t.prune ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf _ => exact le_rfl
  | node i _ _ ihl ihr =>
    rcases hρ : ρ i with _ | _ | _ <;> simp only [prune, hρ, depth_node]
    · exact Nat.succ_le_succ (max_le_max (ihl _) (ihr _))
    · exact (ihl ρ).trans ((Nat.le_max_left _ _).trans (Nat.le_succ _))
    · exact (ihr ρ).trans ((Nat.le_max_right _ _).trans (Nat.le_succ _))

/-- The depth after pruning is at most the number of initially free coordinates. -/
theorem depth_prune_le_card_free [Fintype ι] (t : DecisionTree ι β) (ρ : PartialAssignment ι) :
    (t.prune ρ).depth ≤ ρ.free.card := by
  fun_induction prune t ρ with
  | case4 i _ _ ρ hρ ihl ihr =>
    have hcard := Finset.card_erase_add_one (PartialAssignment.mem_free.2 hρ)
    simp only [depth_node, PartialAssignment.free_update] at ihl ihr ⊢
    omega
  | _ => grind [depth_leaf]

@[simp] theorem eval_prune_empty (t : DecisionTree ι β) (x : ι → Bool) :
    (t.prune PartialAssignment.empty).eval x = t.eval x :=
  eval_prune_of_agrees t _ (PartialAssignment.agrees_empty x)

theorem cost_prune_empty_le (t : DecisionTree ι β) (x : ι → Bool) :
    (t.prune PartialAssignment.empty).cost x ≤ t.cost x :=
  weightedCost_prune_le_of_agrees t _ (PartialAssignment.agrees_empty x) (fun _ => 1)

theorem depth_prune_empty_le_card [Fintype ι] (t : DecisionTree ι β) :
    (t.prune PartialAssignment.empty).depth ≤ Fintype.card ι := by
  simpa only [PartialAssignment.free_empty, Finset.card_univ] using
    depth_prune_le_card_free t PartialAssignment.empty

/-- No path of the tree queries a coordinate of `A`, or any coordinate twice. -/
@[expose] def QueriesDistinctFrom (A : Finset ι) : DecisionTree ι β → Prop
  | leaf _ => True
  | node i t₀ t₁ => i ∉ A ∧ QueriesDistinctFrom (insert i A) t₀ ∧
      QueriesDistinctFrom (insert i A) t₁

/-- No path of the tree queries a coordinate twice, as the book insists for decision trees
[O'Donnell, Definition 3.13][ODonnell2014]. -/
abbrev QueriesDistinct (t : DecisionTree ι β) : Prop := QueriesDistinctFrom ∅ t

/-- A tree that avoids `A` never queries a coordinate of `A`. -/
theorem QueriesDistinctFrom.notMem_queries {A : Finset ι} {t : DecisionTree ι β}
    (h : t.QueriesDistinctFrom A) (x : ι → Bool) {j : ι} (hj : j ∈ t.queries x) : j ∉ A := by
  induction t generalizing A with
  | leaf => simp at hj
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hx : x i <;> simp only [queries_node, hx, Bool.cond_false, Bool.cond_true,
      Finset.mem_insert] at hj <;> grind [QueriesDistinctFrom]

/-- Pruning does not add leaves. -/
theorem leafCount_prune_le (t : DecisionTree ι β) (ρ : PartialAssignment ι) :
    (t.prune ρ).leafCount ≤ t.leafCount := by
  induction t generalizing ρ with
  | leaf _ => exact le_rfl
  | node i _ _ ihl ihr =>
    rcases hρ : ρ i with _ | _ | _ <;> simp only [prune, hρ, leafCount]
    · exact Nat.add_le_add (ihl _) (ihr _)
    · exact (ihl ρ).trans (Nat.le_add_right _ _)
    · exact (ihr ρ).trans (Nat.le_add_left _ _)

/-- **A pruned tree never repeats a query**, nor queries a coordinate fixed by `ρ`. -/
theorem queriesDistinctFrom_prune {ρ : PartialAssignment ι} {A : Finset ι}
    (hA : ∀ j ∈ A, ρ j ≠ none) (t : DecisionTree ι β) : (t.prune ρ).QueriesDistinctFrom A := by
  fun_induction prune t ρ generalizing A with
  | case1 => trivial
  | case2 _ _ _ _ _ ih | case3 _ _ _ _ _ ih => exact ih hA
  | case4 i _ _ ρ hρ ihl ihr =>
    exact ⟨fun hi => hA i hi hρ, ihl fun j hj => by grind, ihr fun j hj => by grind⟩

/-- Pruning only drops already-determined queries on any input agreeing with `ρ`. -/
theorem queries_prune_subset_of_agrees (t : DecisionTree ι β) (ρ : PartialAssignment ι)
    {x : ι → Bool} (hx : ρ.Agrees x) : (t.prune ρ).queries x ⊆ t.queries x :=
  (prune_spec t ρ x hx (fun _ => 0)).2.2

theorem queries_prune_empty_subset (t : DecisionTree ι β) (x : ι → Bool) :
    (t.prune PartialAssignment.empty).queries x ⊆ t.queries x :=
  queries_prune_subset_of_agrees t _ (PartialAssignment.agrees_empty x)

/-- A tree avoiding `A` makes the same queries after updating any coordinate `i ∈ A`. -/
theorem QueriesDistinctFrom.queries_update_of_mem {A : Finset ι} {t : DecisionTree ι β}
    (h : t.QueriesDistinctFrom A) {i : ι} (hi : i ∈ A) (x : ι → Bool) (b : Bool) :
    t.queries (Function.update x i b) = t.queries x :=
  t.queries_eq_of_forall_mem_queries fun j hj =>
    Function.update_of_ne (fun hji : j = i => h.notMem_queries x hj (hji.symm ▸ hi)) b x

/-- A tree that never repeats a query has an input on which it queries as many variables as its
depth: the answers along a longest path are consistent. -/
theorem QueriesDistinctFrom.exists_card_queries_eq_depth {A : Finset ι} {t : DecisionTree ι β}
    (h : t.QueriesDistinctFrom A) : ∃ x, (t.queries x).card = t.depth := by
  induction t generalizing A with
  | leaf => exact ⟨fun _ => false, rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    have hstep {b : Bool} (hu : (cond b t₁ t₀).QueriesDistinctFrom (insert i A))
        {x : ι → Bool} (hx : ((cond b t₁ t₀).queries x).card = max t₀.depth t₁.depth) :
        ∃ y, ((node i t₀ t₁).queries y).card = (node i t₀ t₁).depth :=
      ⟨Function.update x i b, by
        rw [show (node i t₀ t₁).queries (Function.update x i b) =
            insert i ((cond b t₁ t₀).queries (Function.update x i b)) by cases b <;> simp,
          hu.queries_update_of_mem (Finset.mem_insert_self i A), Finset.card_insert_of_notMem
            fun hi => hu.notMem_queries x hi (Finset.mem_insert_self i A), hx, depth_node]⟩
    rcases le_total t₀.depth t₁.depth with hle | hle
    · exact (ih₁ h.2.2).elim fun x hx => hstep (b := true) h.2.2 (hx.trans (max_eq_right hle).symm)
    · exact (ih₀ h.2.1).elim fun x hx => hstep (b := false) h.2.1 (hx.trans (max_eq_left hle).symm)

/-- If on every input agreeing with `ρ` a tree queries at most `s` of the variables that `ρ`
leaves free, the function it computes under `ρ` has decision tree complexity at most `s`: prune
the queries that `ρ` and earlier queries answer. -/
theorem complexity_eval_fill_le [Fintype ι] (t : DecisionTree ι β) (ρ : PartialAssignment ι)
    {s : ℕ} (h : ∀ x, (t.queries (ρ.fill x) ∩ ρ.free).card ≤ s) :
    complexity (fun x => t.eval (ρ.fill x)) ≤ s := by
  have hu : (t.prune ρ).QueriesDistinctFrom ρ.freeᶜ :=
    queriesDistinctFrom_prune (fun _ hj => by simpa using hj) t
  have hfree (x) {j} (hj : j ∈ (t.prune ρ).queries x) : j ∈ ρ.free := by
    simpa using hu.notMem_queries x hj
  have hfill (x) : ∀ j ∈ (t.prune ρ).queries x, ρ.fill x j = x j :=
    fun _ hj => PartialAssignment.fill_of_eq_none (PartialAssignment.mem_free.1 (hfree x hj)) x
  obtain ⟨x, hx⟩ := hu.exists_card_queries_eq_depth
  refine (complexity_le_depth (t := t.prune ρ) fun y =>
    ((t.prune ρ).eval_eq_of_forall_mem_queries (hfill y)).symm.trans
      (eval_prune_of_agrees t ρ (PartialAssignment.agrees_fill ρ y))).trans ?_
  exact hx ▸ (Finset.card_le_card fun j hj => Finset.mem_inter.2
    ⟨queries_prune_subset_of_agrees t ρ (PartialAssignment.agrees_fill ρ x)
      (((t.prune ρ).queries_eq_of_forall_mem_queries (hfill x)).symm ▸ hj), hfree x hj⟩).trans (h x)

end Cslib.DecisionTree
