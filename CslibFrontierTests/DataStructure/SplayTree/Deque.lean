/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.DataStructure.SplayTree.Deque.Lifetime
import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalLift
import CslibFrontier.DataStructure.SplayTree.Deque.PhysicalRecords
import CslibFrontier.DataStructure.SplayTree.Deque.SplayExecution
import CslibFrontier.DataStructure.SplayTree.Deque.Greedy
import Mathlib.Data.Finset.Sort

/-!
# Concrete witnesses for Splay and Geometric Greedy deque bounds

This test module provides concrete computed witnesses verifying:
* `pattern24315` evaluation by `decide`;
* `dequeStep` agreement with `SplayTree.splayMin` and `SplayTree.splayMax` on concrete trees;
* `Legal` push/pop sequence `dequeCost` and `dequeRotations` (and keyed variants) by `rfl`;
* concrete `Physical.Legal` and computable `Greedy.dequeCost` through `Greedy.treeHistory` on a
  right-chain BST (`0 → 1 → 2`) with deletion and reinsertion recovering non-singleton push
  touches despite `¬ Physical.Survives` on the pushed key;
* concrete eager-deletion regression witnesses on `[pushMax 1, popMax 1, pushMax 2]` and
  `[pushMax 2, popMax 2, pushMax 1]` from `{0}` verifying that popped keys do not block surviving
  columns, both order-isomorphic runs incur total cost `5` with step-2 touches `{0, 2}` and
  `{0, 1}`, every push into a nonempty state touches an existing live key, and live histories stay
  `ArborallySatisfied`.
-/

set_option linter.privateModule false

namespace Cslib.DataStructure.SplayTree.Deque.Tests

open Cslib.DataStructure.SplayTree.Geometry

/-- Concrete 5-node right-skewed shape tree for deque execution tests. -/
private def sampleShape : BinaryTree Unit :=
  .node () .nil (.node () .nil (.node () .nil (.node () .nil (.node () .nil .nil))))

/-- Concrete 5-node ordered tree on `ℕ` (`0 < 1 < 2 < 3 < 4`) leaning left for `splayMin`. -/
private def sampleLeftTree : BinaryTree ℕ :=
  .node 4 (.node 3 (.node 2 (.node 1 (.node 0 .nil .nil) .nil) .nil) .nil) .nil

/-- Concrete 5-node ordered tree on `ℕ` leaning right for `splayMax`. -/
private def sampleRightTree : BinaryTree ℕ :=
  .node 0 .nil (.node 1 .nil (.node 2 .nil (.node 3 .nil (.node 4 .nil .nil))))

/-- Concrete legal `DequeOp` sequence mixing pushes and pops at both ends. -/
private def sampleOps : List DequeOp :=
  [.pushMin, .popMin, .pushMax, .popMax, .popMin, .popMax, .pushMin, .popMin]

/-- Concrete full initial key set `Finset.univ : Finset (Fin 3)` for Greedy deque tests. -/
private def sampleInitSet : Finset (Fin 3) := Finset.univ

/-- Concrete full right-chain BST `0 → 1 → 2` on `Fin 3`. -/
private def sampleInitTree : BinaryTree (Fin 3) :=
  .node 0 .nil (.node 1 .nil (.node 2 .nil .nil))

/-- Concrete keyed deque sequence popping both extremes and reinserting key `0`. -/
private def sampleGreedyOps : List (KeyedOp (Fin 3)) :=
  [ ⟨.popMin, 0⟩
  , ⟨.popMax, 2⟩
  , ⟨.pushMin, 0⟩
  ]

private theorem sampleTreeHistory_eq :
    Greedy.treeHistory sampleInitSet sampleInitTree = initialStack sampleInitTree := by
  let f := sampleInitSet.orderEmbOfFin rfl
  have hord : ∀ x : Fin sampleInitSet.card, f x = x := fun x =>
    congrFun (Finset.orderEmbOfFin_unique rfl (fun y => Finset.mem_univ y) strictMono_id).symm x
  simp only [Greedy.treeHistory, f, hord]
  exact Finset.image_id

private instance instDecidableAllowedFin {n : ℕ} (s : Finset (Fin n)) (o : KeyedOp (Fin n)) :
    Decidable (o.Allowed s) :=
  decidable_of_iff
    ((o.key ∈ s ↔ o.op.isPush = false) ∧
      (o.op.isMin = true → ∀ z ∈ o.live s, o.key ≤ z) ∧
      (o.op.isMin = false → ∀ z ∈ o.live s, z ≤ o.key))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

private def decidableLegalFin {n : ℕ} :
    ∀ (s : Finset (Fin n)) (ops : List (KeyedOp (Fin n))), Decidable (Physical.Legal s ops)
  | _, [] => isTrue trivial
  | s, o :: ops =>
    let _ := decidableLegalFin (o.next s) ops
    inferInstanceAs (Decidable (o.Allowed s ∧ Physical.Legal (o.next s) ops))

private instance instDecidableLegalFin {n : ℕ} (s : Finset (Fin n))
    (ops : List (KeyedOp (Fin n))) : Decidable (Physical.Legal s ops) :=
  decidableLegalFin s ops

/-! ### `pattern24315` concrete evaluation -/

example : [0, 1, 2, 3, 4].map pattern24315 = [1, 3, 2, 0, 4] := by
  decide

/-! ### `dequeStep` rotation counts and resulting tree shapes -/

example :
    dequeStep .popMin 0 sampleLeftTree =
      ⟨.node 3 (.node 1 .nil (.node 2 .nil .nil)) (.node 4 .nil .nil), 4⟩ ∧
    dequeStep .popMax 0 sampleRightTree =
      ⟨.node 1 (.node 0 .nil .nil) (.node 3 (.node 2 .nil .nil) .nil), 4⟩ :=
  ⟨rfl, rfl⟩

/-! ### Concrete `Legal`, `dequeCost`, and `dequeRotations` -/

example : Legal sampleShape.numNodes sampleOps := by
  simp [sampleShape, sampleOps, Legal, DequeOp.isPush, DequeOp.nextCount]

example :
    dequeRotations sampleShape sampleOps = 3 ∧
    dequeCost sampleShape sampleOps = 11 ∧
    keyedDequeRotations sampleRightTree (sampleOps.map fun op => ⟨op, 99⟩) = 3 ∧
    keyedDequeCost sampleRightTree (sampleOps.map fun op => ⟨op, 99⟩) = 11 ∧
    keyedDequeRotations sampleLeftTree (sampleOps.map fun op => ⟨op, 99⟩) = 5 ∧
    keyedDequeCost sampleLeftTree (sampleOps.map fun op => ⟨op, 99⟩) = 13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Concrete keyed Greedy deque through `Greedy.treeHistory` -/

example :
    initialStack sampleInitTree =
      {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (2, -2)} := by
  decide

example : Physical.Legal sampleInitSet sampleGreedyOps := by
  decide

example :
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨0, by decide⟩ = {0} ∧
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨1, by decide⟩ = {1, 2} ∧
    Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨2, by decide⟩ = {0, 1} ∧
    Greedy.dequeCost sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps = 5 := by
  rw [sampleTreeHistory_eq]
  exact ⟨rfl, rfl, rfl, rfl⟩

example :
    historyRectangleEmpty (Greedy.liveHistory sampleInitSet sampleGreedyOps 2
      (Greedy.past sampleInitSet (initialStack sampleInitTree) sampleGreedyOps 2)) 3 0 1 2 ∧
    Physical.Survives sampleInitSet sampleGreedyOps 1 2 2 ∧
    ¬ Physical.Survives sampleInitSet sampleGreedyOps 0 2 2 ∧
    1 ∈ Greedy.touches sampleInitSet (Greedy.treeHistory sampleInitSet sampleInitTree)
      sampleGreedyOps ⟨2, by decide⟩ := by
  rw [sampleTreeHistory_eq]
  decide

/-! ### Live-key eager-deletion regression tests (dead keys must not block surviving columns) -/

/-- Singleton initial key set `{0} ⊆ Fin 3`. -/
private def sampleSingletonSet : Finset (Fin 3) := {0}

/-- Full 1-node `Ordered` BST on `Fin sampleSingletonSet.card`. -/
private def sampleSingletonTree : BinaryTree (Fin sampleSingletonSet.card) :=
  .node ⟨0, by decide⟩ .nil .nil

/-- Order-isomorphic deque sequence where dead key `1` lies numerically between `0` and `2`. -/
private def sampleDeadObstacleOps₁ : List (KeyedOp (Fin 3)) :=
  [ ⟨.pushMax, 1⟩
  , ⟨.popMax, 1⟩
  , ⟨.pushMax, 2⟩
  ]

/-- Order-isomorphic deque sequence where dead key `2` lies outside `[0, 1]`. -/
private def sampleDeadObstacleOps₂ : List (KeyedOp (Fin 3)) :=
  [ ⟨.pushMax, 2⟩
  , ⟨.popMax, 2⟩
  , ⟨.pushMax, 1⟩
  ]

private theorem sampleSingletonTreeHistory_eq :
    Greedy.treeHistory sampleSingletonSet sampleSingletonTree = {(0, 0)} := by
  have hstack : initialStack sampleSingletonTree = {(⟨0, by decide⟩, 0)} := by decide
  rw [Greedy.treeHistory, hstack, Finset.image_singleton]
  have hmem : sampleSingletonSet.orderEmbOfFin rfl ⟨0, by decide⟩ ∈ sampleSingletonSet :=
    Finset.orderEmbOfFin_mem sampleSingletonSet rfl ⟨0, by decide⟩
  have h0 : sampleSingletonSet.orderEmbOfFin rfl ⟨0, by decide⟩ = 0 := by
    simpa [sampleSingletonSet] using hmem
  simp [h0]

example :
    Physical.Legal sampleSingletonSet sampleDeadObstacleOps₁ ∧
    Physical.Legal sampleSingletonSet sampleDeadObstacleOps₂ := by
  decide

example :
    let H := Greedy.treeHistory sampleSingletonSet sampleSingletonTree
    Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₁ ⟨0, by decide⟩ = {0, 1} ∧
    Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₁ ⟨1, by decide⟩ = {1} ∧
    Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₁ ⟨2, by decide⟩ = {0, 2} ∧
    Greedy.dequeCost sampleSingletonSet H sampleDeadObstacleOps₁ = 5 ∧
    Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₂ ⟨0, by decide⟩ = {0, 2} ∧
    Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₂ ⟨1, by decide⟩ = {2} ∧
    Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₂ ⟨2, by decide⟩ = {0, 1} ∧
    Greedy.dequeCost sampleSingletonSet H sampleDeadObstacleOps₂ = 5 := by
  dsimp only
  rw [sampleSingletonTreeHistory_eq]
  decide

example :
    let H : History 3 := {(0, 0)}
    let P := Greedy.past sampleSingletonSet H sampleDeadObstacleOps₁ 2
    (1, 2) ∈ P ∧
    ¬ Physical.Survives sampleSingletonSet sampleDeadObstacleOps₁ 1 2 2 ∧
    inSweepRectangle (n := 3) 3 2 0 1 (1, 2) ∧
    ¬ historyRectangleEmpty P 3 2 0 1 ∧
    historyRectangleEmpty
      (Greedy.liveHistory sampleSingletonSet sampleDeadObstacleOps₁ 2 P) 3 2 0 1 := by
  decide

example :
    let H := Greedy.treeHistory sampleSingletonSet sampleSingletonTree
    (∀ i : Fin sampleDeadObstacleOps₁.length,
      sampleDeadObstacleOps₁[i].op.isPush = true →
      (Physical.before sampleSingletonSet sampleDeadObstacleOps₁ i).Nonempty →
      ∃ x ∈ Physical.before sampleSingletonSet sampleDeadObstacleOps₁ i,
        x ∈ Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₁ i) ∧
    (∀ i : Fin sampleDeadObstacleOps₂.length,
      sampleDeadObstacleOps₂[i].op.isPush = true →
      (Physical.before sampleSingletonSet sampleDeadObstacleOps₂ i).Nonempty →
      ∃ x ∈ Physical.before sampleSingletonSet sampleDeadObstacleOps₂ i,
        x ∈ Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₂ i) := by
  dsimp only
  rw [sampleSingletonTreeHistory_eq]
  decide

example (i : Fin sampleDeadObstacleOps₁.length) :
    let H := Greedy.treeHistory sampleSingletonSet sampleSingletonTree
    ArborallySatisfied
      (addRow (Greedy.liveHistory sampleSingletonSet sampleDeadObstacleOps₁ i
        (Greedy.past sampleSingletonSet H sampleDeadObstacleOps₁ i))
        (Greedy.touches sampleSingletonSet H sampleDeadObstacleOps₁ i) (i.val + 1)) := by
  have hl : Physical.Legal sampleSingletonSet sampleDeadObstacleOps₁ := by decide
  have hnonpos : ∀ p ∈ Greedy.treeHistory sampleSingletonSet sampleSingletonTree, p.2 ≤ 0 := by
    rw [sampleSingletonTreeHistory_eq]
    decide
  have hA := Greedy.arborallySatisfied_liveHistory_past hnonpos
    ((Greedy.liveHistory_zero_treeHistory sampleSingletonSet sampleSingletonTree
      sampleDeadObstacleOps₁).symm ▸ Greedy.arborallySatisfied_treeHistory _ _) hl
  exact hA.2 i

/-! ### Ordinary-import checks for `Physical.Lift.label` and `height_core` (`#14149`) -/

example {n : ℕ} {s : Finset (Fin n)} {ops : List (KeyedOp (Fin n))} {u : Finset ℤ}
    {rs : List LifetimeRow} (L : Physical.Lift s ops u rs)
    (i : Fin rs.length) (x : L.activeKeys i) (y : Physical.before s ops i)
    {X : Fin rs.length → Finset (Fin n)} (hX : ∀ k, X k ⊆ L.activeKeys k)
    (hraw : ∀ k, (L.atOp k).key ∈ X k) {z : Fin rs.length}
    (hz : L.labeled.dateColumns.address z = coreAddress rs (L.same.stateEquiv i y).val) :
    ((rs.map LifetimeRow.cmd)[i.val]'(by simp)).live
      (Physical.before u (rs.map LifetimeRow.cmd) i) = rs[i].live ∧
    (L.label i x).val = ((L.same.rowEquiv i (L.length_eq.symm ▸ i.isLt)) x).val ∧
    L.column i x = (L.labeled.rowEncoding i).column (L.label i x).val ∧
    (L.label i ⟨(L.atOp i).key, Finset.mem_insert_self ..⟩).val = rs[i].key ∧
    (L.same.stateEquiv i y).val =
      (L.label i ⟨y.val, Finset.mem_insert_of_mem y.property⟩).val ∧
    colHeightBelow (L.grid X hX) z (Physical.Lift.time i) =
      colHeightBelow (Physical.Lift.physicalGrid X) y.val (Physical.Lift.time i) :=
  ⟨L.targetLive i, by dsimp only [Physical.Lift.label]; rfl, rfl,
    L.label_endpoint i, L.label_before i y, L.height_core hX hraw i y hz⟩

end Cslib.DataStructure.SplayTree.Deque.Tests
