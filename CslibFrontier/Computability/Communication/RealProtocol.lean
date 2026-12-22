/-
Copyright (c) 2026 Samuel Schlesinger, Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Real comparison protocols

Each internal node compares a real value from Alice with a real value from Bob.
The namespace is preserved for compatibility with existing Stabbing Planes clients.

A local input reduction (`RealProtocol.comap`) can be followed by decoding the output with
`RealProtocol.map`. The combined protocol uses the same number of comparisons as the original.

## Main definitions

* `RealProtocol`, `RealProtocol.run`, `RealProtocol.depth`, `RealProtocol.leafCount`, and
  `RealProtocol.Solves` give the model, execution, costs, and correctness.

## Main results

* `RealProtocol.run_map` and `RealProtocol.depth_map` give the effect of decoding.
* `RealProtocol.run_mem_leafSet` and `RealProtocol.card_leafSet_le_two_pow_depth` bound the
  number of possible answers independently of the input sets.
-/

public section

namespace Cslib.Logic.PL.StabbingPlanes

noncomputable section

/-- A deterministic two-party **real communication protocol** ([Krajicek1998];
[BeameEtAl2018StabbingPlanes], ITCS 2018 §5.1 Def. 15 p. 10:13; arXiv:1710.03219 §6): at each
internal node, Alice privately computes `alice x : ℝ`, Bob privately computes `bob y : ℝ`, and the
players branch on `alice x < bob y`. -/
inductive RealProtocol (X Y Z : Type*) where
  /-- Leaf outputting `z : Z`. -/
  | output (z : Z)
  /-- Strictly local real comparison branching on `alice x < bob y`. -/
  | query (alice : X → ℝ) (bob : Y → ℝ) (ltBranch geBranch : RealProtocol X Y Z)

namespace RealProtocol

variable {X Y Z : Type*}

/-- Execute a real communication protocol on `(x, y)`. -/
@[expose] def run : RealProtocol X Y Z → X → Y → Z
  | .output z, _, _ => z
  | .query alice bob ltB geB, x, y =>
      if alice x < bob y then ltB.run x y else geB.run x y

/-- Maximum number of real comparison rounds along any root-to-leaf path. -/
@[expose] def depth : RealProtocol X Y Z → ℕ
  | .output _ => 0
  | .query _ _ ltB geB => 1 + max ltB.depth geB.depth

/-- Total number of leaves in the protocol tree. -/
@[expose] def leafCount : RealProtocol X Y Z → ℕ
  | .output _ => 1
  | .query _ _ ltB geB => ltB.leafCount + geB.leafCount

/-- A real protocol solves a relation `R` on `A × B` when its output satisfies `R x y` on every
input pair `(x, y) ∈ A × B`. -/
@[expose] def Solves (P : RealProtocol X Y Z) (R : X → Y → Z → Prop)
    (A : Set X) (B : Set Y) : Prop :=
  Communication.Solves P.run R A B

end RealProtocol

/-- Transform each party’s input locally before executing the protocol. -/
def RealProtocol.comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y) :
    RealProtocol X Y Z → RealProtocol X' Y' Z
  | .output z => .output z
  | .query a b l r => .query (a ∘ fa) (b ∘ fb) (l.comap fa fb) (r.comap fa fb)

/-- Running a locally transformed protocol runs the original on the transformed inputs. -/
theorem RealProtocol.run_comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y)
    (P : RealProtocol X Y Z) (x' : X') (y' : Y') :
    (P.comap fa fb).run x' y' = P.run (fa x') (fb y') := by
  induction P with
  | output _ => rfl
  | query a b l r ihl ihr =>
    dsimp only [RealProtocol.comap, RealProtocol.run, Function.comp_apply]
    split_ifs <;> [exact ihl; exact ihr]

/-- Local input transformations do not add comparison rounds. -/
theorem RealProtocol.depth_comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y)
    (P : RealProtocol X Y Z) : (P.comap fa fb).depth = P.depth := by
  induction P with
  | output _ => rfl
  | query _ _ _ _ ihl ihr =>
    dsimp only [RealProtocol.comap, RealProtocol.depth]
    rw [ihl, ihr]

/-- Local input transformations do not change the number of leaves. -/
theorem RealProtocol.leafCount_comap {X Y X' Y' Z : Type*} (fa : X' → X) (fb : Y' → Y)
    (P : RealProtocol X Y Z) : (P.comap fa fb).leafCount = P.leafCount := by
  induction P with
  | output _ => rfl
  | query _ _ _ _ ihl ihr =>
    dsimp only [RealProtocol.comap, RealProtocol.leafCount]
    rw [ihl, ihr]

end

end Cslib.Logic.PL.StabbingPlanes

namespace Cslib.Logic.PL.StabbingPlanes.RealProtocol

variable {X Y Z Z' : Type*}

/-- Postprocess the result of a real protocol by relabelling its leaves. -/
def map (f : Z → Z') : RealProtocol X Y Z → RealProtocol X Y Z'
  | .output z => .output (f z)
  | .query a b l r => .query a b (l.map f) (r.map f)

@[simp] theorem run_map (f : Z → Z') (p : RealProtocol X Y Z) (x : X) (y : Y) :
    (p.map f).run x y = f (p.run x y) := by
  induction p with
  | output => rfl
  | query a b l r ihl ihr =>
    simp only [map, run, ihl, ihr]
    split <;> rfl

@[simp] theorem depth_map (f : Z → Z') (p : RealProtocol X Y Z) :
    (p.map f).depth = p.depth := by
  induction p with
  | output => rfl
  | query _ _ _ _ ihl ihr => simp only [map, depth, ihl, ihr]

variable [DecidableEq Z]

/-- Distinct labels of the leaves, including any unreachable leaves. -/
def leafSet : RealProtocol X Y Z → Finset Z
  | .output z => {z}
  | .query _ _ l r => l.leafSet ∪ r.leafSet

/-- Every answer the players give occurs among the labels. -/
theorem run_mem_leafSet (p : RealProtocol X Y Z) (x : X) (y : Y) :
    p.run x y ∈ p.leafSet := by
  induction p with
  | output z => exact Finset.mem_singleton_self z
  | query a b l r ihl ihr =>
    dsimp only [run, leafSet]
    split
    · exact Finset.mem_union_left _ ihl
    · exact Finset.mem_union_right _ ihr

/-- A depth-`d` real protocol offers at most `2 ^ d` distinct answers. -/
theorem card_leafSet_le_two_pow_depth (p : RealProtocol X Y Z) :
    p.leafSet.card ≤ 2 ^ p.depth := by
  induction p with
  | output z => simp [leafSet, depth]
  | query a b l r ihl ihr =>
    rw [leafSet, depth, Nat.add_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_two_pow_max_succ ihl ihr)

end Cslib.Logic.PL.StabbingPlanes.RealProtocol
