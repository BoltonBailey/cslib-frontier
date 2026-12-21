/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fin.Basic

/-!
# Labelled branching programs

A *labelled branching program* with labels in `L` is a directed acyclic multigraph with a source and
a target whose edges carry labels. Its nodes are listed in topological order: the first node is the
target, each later node has a list of edges, each a label and an earlier node (its *head*), and the
last node is the source (`LabelledBP.source`). Its size is its number of edges
(`LabelledBP.edgeCount`).

Two pieces of data on the labels give the notions shared by branching programs of different kinds:

* a *weight* `w l` in a semiring for each label: the *path sum* of a node is the sum, over the paths
  from it to the target, of the products of the weights in path order (`LabelledBP.sums`), and the
  value of the program is the path sum of its source (`LabelledBP.value`);
* the coordinate `var l` tested by each label, if any: `LabelledBP.tests` lists the coordinates
  tested along each path from a node to the target, and a program is *syntactically read-once*
  when no coordinate is tested twice on a path from its source (`LabelledBP.IsReadOnce`).

Algebraic branching programs (`Cslib.BranchingPrograms.ABP`) are labelled branching programs, and
read-once parity programs (`Cslib.BranchingPrograms.NBP`) map to them; both are turned into
syntactically multilinear circuits by one construction
(`Cslib.BranchingPrograms.LabelledBP.toArith`).

## Main definitions

* `Cslib.BranchingPrograms.LabelledBP`: labelled branching programs.
* `Cslib.BranchingPrograms.LabelledBP.addLayer`: add several nodes with edges to the old ones.
* `Cslib.BranchingPrograms.LabelledBP.sums`, `Cslib.BranchingPrograms.LabelledBP.value`: path sums.
* `Cslib.BranchingPrograms.LabelledBP.tests`, `Cslib.BranchingPrograms.LabelledBP.IsReadOnce`: the
  tested coordinates and the syntactic read-once condition.

## Main results

* `Cslib.BranchingPrograms.LabelledBP.sums_eq_zero_of_tests_eq_nil`: a node from which no path
  leads to the target has path sum zero.
-/

@[expose] public section

namespace Cslib.BranchingPrograms

/-- A *labelled branching program* with labels in `L` and `n` nodes in topological order: the first
node is the target, each later node has a list of edges to earlier nodes, each a label and a head,
and the last node is the source. -/
inductive LabelledBP (L : Type*) : ℕ → Type _ where
  /-- The program whose only node is the target. -/
  | target : LabelledBP L 1
  /-- The nodes of `P` followed by a node with the given edges to them. -/
  | node {n : ℕ} (P : LabelledBP L n) (edges : List (L × Fin n)) : LabelledBP L (n + 1)

namespace LabelledBP

variable {L : Type*} {n : ℕ}

/-- The source of a program: its last node. -/
def source : {n : ℕ} → LabelledBP L n → Fin n
  | _, target => 0
  | _, node _ _ => Fin.last _

/-- The size of a program: its number of edges. -/
def edgeCount : {n : ℕ} → LabelledBP L n → ℕ
  | _, target => 0
  | _, node P edges => P.edgeCount + edges.length

/-- Reindexing the node count along an equality preserves `edgeCount`. -/
@[simp] theorem edgeCount_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (P : LabelledBP L n₁) :
    (h ▸ P : LabelledBP L n₂).edgeCount = P.edgeCount := by
  subst h
  rfl

/-- `P.addLayer edges` is `P` followed by `m` new nodes, the `i`-th with the edges `edges i`. All
heads are nodes of `P`, so no edge joins two new nodes. -/
@[no_expose]
def addLayer (P : LabelledBP L n) : {m : ℕ} → (Fin m → List (L × Fin n)) → LabelledBP L (n + m)
  | 0, _ => P
  | m + 1, edges =>
    (P.addLayer (edges ∘ Fin.castSucc)).node
      ((edges (Fin.last m)).map (Prod.map id (Fin.castAdd m)))

/-- The source of `P.addLayer edges` for a nonempty added layer is its last new node. -/
@[simp] theorem source_addLayer_succ (P : LabelledBP L n) {m : ℕ}
    (edges : Fin (m + 1) → List (L × Fin n)) :
    (P.addLayer edges).source = Fin.natAdd n (Fin.last m) :=
  Fin.ext rfl

/-- When `addLayer` adds a single node, that node is the new source. -/
theorem source_addLayer_of_eq_one (P : LabelledBP L n) {m : ℕ} (hm : m = 1)
    (edges : Fin m → List (L × Fin n)) :
    (P.addLayer edges).source = Fin.natAdd n ⟨0, hm.symm ▸ Nat.zero_lt_one⟩ := by
  subst hm
  exact source_addLayer_succ P edges

/-- Adding `m` nodes increases the edge count by the total number of new edges. -/
theorem edgeCount_addLayer (P : LabelledBP L n) {m : ℕ}
    (edges : Fin m → List (L × Fin n)) :
    (P.addLayer edges).edgeCount =
      P.edgeCount + ((List.finRange m).map fun i => (edges i).length).sum := by
  induction m with
  | zero => simp [addLayer]
  | succ m ih =>
    simp [addLayer, edgeCount, ih, List.finRange_succ_last, List.map_append, List.map_map,
      Function.comp_def, Nat.add_assoc]

/-- Adding `m` nodes of out-degree at most `a` adds at most `m * a` edges. -/
theorem edgeCount_addLayer_le (P : LabelledBP L n) {m a : ℕ}
    (edges : Fin m → List (L × Fin n)) (h : ∀ i, (edges i).length ≤ a) :
    (P.addLayer edges).edgeCount ≤ P.edgeCount + m * a := by
  induction m with
  | zero => simp [addLayer]
  | succ m ih =>
    have h1 := ih (edges ∘ Fin.castSucc) fun i => h i.castSucc
    have h2 := h (Fin.last m)
    simp only [addLayer, edgeCount, List.length_map, Nat.succ_mul]
    omega

/-! ### Path sums -/

section Sums

variable {A : Type*} [Semiring A] (w : L → A)

/-- The *path sum* of each node: the sum, over the paths from it to the target, of the products of
the weights of the labels, the first edge of a path giving the leftmost factor. -/
def sums : {n : ℕ} → LabelledBP L n → Fin n → A
  | _, target, _ => 1
  | _, node P edges, v => Fin.lastCases ((edges.map fun e => w e.1 * P.sums e.2).sum) P.sums v

/-- The target has one path to itself, the empty one. -/
@[simp] theorem sums_target (v : Fin 1) : (target : LabelledBP L 1).sums w v = 1 :=
  rfl

/-- An earlier node has the same path sum in a longer program. -/
@[simp] theorem sums_node_castSucc (P : LabelledBP L n) (edges : List (L × Fin n)) (v : Fin n) :
    (P.node edges).sums w v.castSucc = P.sums w v := by
  simp [sums]

/-- The path sum of the last node is over its edges. -/
@[simp] theorem sums_node_last (P : LabelledBP L n) (edges : List (L × Fin n)) :
    (P.node edges).sums w (Fin.last n) = (edges.map fun e => w e.1 * P.sums w e.2).sum := by
  simp [sums]

/-- A node keeps its path sum when a layer is added. -/
@[simp] theorem sums_addLayer_castAdd (P : LabelledBP L n) {m : ℕ}
    (edges : Fin m → List (L × Fin n)) (v : Fin n) :
    (P.addLayer edges).sums w (Fin.castAdd m v) = P.sums w v := by
  induction m with
  | zero => rfl
  | succ m ih => exact (sums_node_castSucc w _ _ (Fin.castAdd m v)).trans (ih _)

/-- The path sum of a node of an added layer is over its edges. -/
@[simp] theorem sums_addLayer_natAdd (P : LabelledBP L n) {m : ℕ}
    (edges : Fin m → List (L × Fin n)) (i : Fin m) :
    (P.addLayer edges).sums w (Fin.natAdd n i) =
      ((edges i).map fun e => w e.1 * P.sums w e.2).sum := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    induction i using Fin.lastCases with
    | last =>
      refine (sums_node_last w _ _).trans ?_
      simp [Function.comp_def]
    | cast i => exact (sums_node_castSucc w _ _ (Fin.natAdd n i)).trans (ih _ i)

/-- The *value* of a program: the path sum of its source. -/
def value (P : LabelledBP L n) : A :=
  P.sums w P.source

/-- Reindexing the node count along an equality preserves `value`. -/
@[simp] theorem value_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (P : LabelledBP L n₁) :
    (h ▸ P : LabelledBP L n₂).value w = P.value w := by
  subst h
  rfl

end Sums

/-! ### Tests and the read-once condition -/

section Tests

variable {ι : Type*} (var : L → Option ι)

/-- For each path from each node to the target, the coordinates tested by its labels in order. -/
def tests : {n : ℕ} → LabelledBP L n → Fin n → List (List ι)
  | _, target, _ => [[]]
  | _, node P edges, v =>
    Fin.lastCases (edges.flatMap fun e => (P.tests e.2).map ((var e.1).toList ++ ·)) P.tests v

/-- The target has one path to itself, which tests nothing. -/
@[simp] theorem tests_target (v : Fin 1) : (target : LabelledBP L 1).tests var v = [[]] :=
  rfl

/-- An earlier node has the same paths in a longer program. -/
@[simp] theorem tests_node_castSucc (P : LabelledBP L n) (edges : List (L × Fin n)) (v : Fin n) :
    (P.node edges).tests var v.castSucc = P.tests var v := by
  simp [tests]

/-- The paths from the last node begin with one of its edges. -/
@[simp] theorem tests_node_last (P : LabelledBP L n) (edges : List (L × Fin n)) :
    (P.node edges).tests var (Fin.last n) =
      edges.flatMap fun e => (P.tests var e.2).map ((var e.1).toList ++ ·) := by
  simp [tests]

/-- The *routes* of a program: for each path from the source to the target, the coordinates tested
by its labels in order. -/
def routes (P : LabelledBP L n) : List (List ι) :=
  P.tests var P.source

/-- A program is *syntactically read-once* when no coordinate is tested twice on any path from the
source to the target. -/
def IsReadOnce (P : LabelledBP L n) : Prop :=
  ∀ l ∈ P.routes var, l.Nodup

/-- A node from which no path leads to the target has path sum zero, whatever the weights. -/
theorem sums_eq_zero_of_tests_eq_nil {A : Type*} [Semiring A] (w : L → A) :
    ∀ {n : ℕ} (P : LabelledBP L n) (v : Fin n), P.tests var v = [] → P.sums w v = 0
  | _, target, _, h => by simp at h
  | _, node P edges, v, h => by
    induction v using Fin.lastCases with
    | last =>
      rw [tests_node_last, List.flatMap_eq_nil_iff] at h
      rw [sums_node_last]
      refine List.sum_eq_zero fun a ha => ?_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      rw [sums_eq_zero_of_tests_eq_nil w P e.2 (List.map_eq_nil_iff.mp (h e he)), mul_zero]
    | cast v =>
      exact (sums_node_castSucc w P edges v).trans
        (sums_eq_zero_of_tests_eq_nil w P v ((tests_node_castSucc var P edges v).symm.trans h))

end Tests

end LabelledBP

end Cslib.BranchingPrograms
