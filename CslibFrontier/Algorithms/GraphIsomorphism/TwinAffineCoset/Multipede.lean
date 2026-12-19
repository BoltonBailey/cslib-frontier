/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Uncolored spine-anchored multipede graphs

Defines the vertex type `MultipedeVertex`, its finite/decidable instances, the `3`-uniformity and
linear `3`-uniformity predicates (`IsThreeUniform`, `IsLinearThreeUniform`), the uncolored
spine-anchored multipede simple graph `multipedeGraph`, and its constructor-level adjacency `simp`
API.

## Main definitions

* `MultipedeVertex`: vertices of an uncolored spine-anchored multipede over an `𝔽₂` parity-check
  matrix `A` and twist vector `b`.
* `IsThreeUniform`, `IsLinearThreeUniform`: `3`-uniformity and linear `3`-uniformity of `𝔽₂`
  matrices.
* `multipedeGraph`: the uncolored spine-anchored multipede `SimpleGraph`.
-/

public section

namespace Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset

open SimpleGraph Finset

/-- Vertices of the uncolored spine-anchored multipede over `A : Matrix (Fin m) (Fin s) (ZMod 2)`
and twist `b : Fin m → ZMod 2`. When `A` is `3`-uniform, there are `3 * s + 5 * m + 2` vertices
(`170` at `s = 16, m = 24`; `89` at `s = 9, m = 12`). -/
inductive MultipedeVertex (m s : ℕ) (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b : Fin m → ZMod 2) : Type
  /-- One of the two foot vertices of segment `seg : Fin s`, labeled by `bit : ZMod 2`. -/
  | foot (seg : Fin s) (bit : ZMod 2)
  /-- A parity-`b cls` assignment on the nonzero support of row `cls` of `A`. -/
  | parity (cls : Fin m) (assign : {i : Fin s // A cls i ≠ 0} → ZMod 2)
      (hsum : ∑ u, assign u = b cls)
  /-- Spine hub for segment `seg : Fin s`. -/
  | segHub (seg : Fin s)
  /-- Spine hub for clause `cls : Fin m`. -/
  | clsHub (cls : Fin m)
  /-- Penultimate vertex on the asymmetric spine anchor. -/
  | tailMid
  /-- Unique degree-`1` leaf on the asymmetric spine anchor. -/
  | tailLeaf

section MultipedeInstances

variable {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2}

instance : DecidableEq (MultipedeVertex m s A b) := fun x y => by
  cases x <;> cases y
  all_goals try exact isTrue rfl
  all_goals try exact isFalse (by simp only [reduceCtorEq, not_false_eq_true])
  · simp only [MultipedeVertex.foot.injEq]
    exact inferInstance
  · rename_i j₁ α₁ _ j₂ α₂ _
    by_cases hj : j₁ = j₂
    · subst hj
      exact decidable_of_iff (α₁ = α₂) (by simp)
    · exact isFalse fun h => hj (by injection h)
  · simp only [MultipedeVertex.segHub.injEq]
    exact inferInstance
  · simp only [MultipedeVertex.clsHub.injEq]
    exact inferInstance

instance : Inhabited (MultipedeVertex m s A b) := ⟨.tailLeaf⟩

instance : Fintype (MultipedeVertex m s A b) :=
  letI (j : Fin m) : Fintype {α : {i : Fin s // A j i ≠ 0} → ZMod 2 // ∑ u, α u = b j} :=
    Subtype.fintype _
  Fintype.ofEquiv
    ((Fin s × ZMod 2) ⊕ ((j : Fin m) × {α : {i : Fin s // A j i ≠ 0} → ZMod 2 // ∑ u, α u = b j}) ⊕
      Fin s ⊕ Fin m ⊕ Bool)
    { toFun
        | .inl (i, x) => .foot i x
        | .inr (.inl ⟨j, y⟩) => .parity j y.val y.property
        | .inr (.inr (.inl i)) => .segHub i
        | .inr (.inr (.inr (.inl j))) => .clsHub j
        | .inr (.inr (.inr (.inr false))) => .tailMid
        | .inr (.inr (.inr (.inr true))) => .tailLeaf
      invFun
        | .foot i x => .inl (i, x)
        | .parity j α hα => .inr (.inl ⟨j, ⟨α, hα⟩⟩)
        | .segHub i => .inr (.inr (.inl i))
        | .clsHub j => .inr (.inr (.inr (.inl j)))
        | .tailMid => .inr (.inr (.inr (.inr false)))
        | .tailLeaf => .inr (.inr (.inr (.inr true)))
      left_inv y := by rcases y with ⟨_, _⟩ | ⟨_, ⟨_, _⟩⟩ | _ | _ | (_ | _) <;> rfl
      right_inv x := by cases x <;> rfl }

end MultipedeInstances

/-- Row-support cardinality predicate: every clause of `A` has support size `3`. -/
@[expose] def IsThreeUniform {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) : Prop :=
  ∀ j : Fin m, (Finset.univ.filter fun i : Fin s => A j i ≠ 0).card = 3

/-- Linear `3`-uniformity: every row of `A` has weight `3`, and any two distinct rows share at
most one column. -/
@[expose] def IsLinearThreeUniform {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2)) : Prop :=
  IsThreeUniform A ∧
    ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      (Finset.univ.filter fun i : Fin s => A j₁ i ≠ 0 ∧ A j₂ i ≠ 0).card ≤ 1

private def multipedeAdj {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} : MultipedeVertex m s A b → MultipedeVertex m s A b → Prop
  | .tailLeaf, .tailMid => True
  | .tailMid, .tailLeaf => True
  | .tailMid, .segHub i => i.val = 0
  | .segHub i, .tailMid => i.val = 0
  | .segHub i₁, .segHub i₂ => i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val
  | .segHub i, .clsHub j => i.val + 1 = s ∧ j.val = 0
  | .clsHub j, .segHub i => i.val + 1 = s ∧ j.val = 0
  | .clsHub j₁, .clsHub j₂ => j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val
  | .segHub i₁, .foot i₂ _ => i₁ = i₂
  | .foot i₁ _, .segHub i₂ => i₁ = i₂
  | .foot i₁ x₁, .foot i₂ x₂ => i₁ = i₂ ∧ x₁ ≠ x₂
  | .clsHub j₁, .parity j₂ _ _ => j₁ = j₂
  | .parity j₁ _ _, .clsHub j₂ => j₁ = j₂
  | .parity j α _, .foot i bit => ∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = bit
  | .foot i bit, .parity j α _ => ∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = bit
  | _, _ => False

private theorem multipedeAdj_symm {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} {x y : MultipedeVertex m s A b} (h : multipedeAdj x y) :
    multipedeAdj y x := by
  cases x <;> cases y <;> simp only [multipedeAdj] at h ⊢
  all_goals first
    | exact h
    | exact h.symm
    | exact ⟨h.1.symm, h.2.symm⟩

private theorem multipedeAdj_irrefl {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)}
    {b : Fin m → ZMod 2} (x : MultipedeVertex m s A b) : ¬ multipedeAdj x x := by
  cases x <;> simp only [multipedeAdj, ne_eq, not_true_eq_false, and_false, not_false_eq_true]
  · omega
  · omega

/-- The uncolored spine-anchored multipede simple graph over `A` and twist `b`. -/
def multipedeGraph {m s : ℕ} (A : Matrix (Fin m) (Fin s) (ZMod 2))
    (b : Fin m → ZMod 2) : SimpleGraph (MultipedeVertex m s A b) where
  Adj := multipedeAdj
  symm := ⟨fun _ _ => multipedeAdj_symm⟩
  loopless := ⟨multipedeAdj_irrefl⟩

section MultipedeAdjSimp

variable {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2}

/-- `tailLeaf` is adjacent to `tailMid` in `multipedeGraph`. -/
@[simp] theorem multipedeGraph_adj_tailLeaf_tailMid :
    (multipedeGraph A b).Adj .tailLeaf .tailMid ↔ True := Iff.rfl

/-- `tailMid` is adjacent to `tailLeaf` in `multipedeGraph`. -/
@[simp] theorem multipedeGraph_adj_tailMid_tailLeaf :
    (multipedeGraph A b).Adj .tailMid .tailLeaf ↔ True := Iff.rfl

/-- `tailMid` is adjacent to `segHub i` iff `i = 0`. -/
@[simp] theorem multipedeGraph_adj_tailMid_segHub (i : Fin s) :
    (multipedeGraph A b).Adj .tailMid (.segHub i) ↔ i.val = 0 := Iff.rfl

/-- `segHub i` is adjacent to `tailMid` iff `i = 0`. -/
@[simp] theorem multipedeGraph_adj_segHub_tailMid (i : Fin s) :
    (multipedeGraph A b).Adj (.segHub i) .tailMid ↔ i.val = 0 := Iff.rfl

/-- Segment spine hubs are adjacent iff their indices differ by `1`. -/
@[simp] theorem multipedeGraph_adj_segHub_segHub (i₁ i₂ : Fin s) :
    (multipedeGraph A b).Adj (.segHub i₁) (.segHub i₂) ↔
      i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val := Iff.rfl

/-- `segHub i` is adjacent to `clsHub j` iff `i` is the last segment and `j = 0`. -/
@[simp] theorem multipedeGraph_adj_segHub_clsHub (i : Fin s) (j : Fin m) :
    (multipedeGraph A b).Adj (.segHub i) (.clsHub j) ↔ i.val + 1 = s ∧ j.val = 0 := Iff.rfl

/-- `clsHub j` is adjacent to `segHub i` iff `i` is the last segment and `j = 0`. -/
@[simp] theorem multipedeGraph_adj_clsHub_segHub (j : Fin m) (i : Fin s) :
    (multipedeGraph A b).Adj (.clsHub j) (.segHub i) ↔ i.val + 1 = s ∧ j.val = 0 := Iff.rfl

/-- Clause spine hubs are adjacent iff their indices differ by `1`. -/
@[simp] theorem multipedeGraph_adj_clsHub_clsHub (j₁ j₂ : Fin m) :
    (multipedeGraph A b).Adj (.clsHub j₁) (.clsHub j₂) ↔
      j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val := Iff.rfl

/-- `segHub i₁` is adjacent to `foot i₂ x` iff `i₁ = i₂`. -/
@[simp] theorem multipedeGraph_adj_segHub_foot (i₁ i₂ : Fin s) (x : ZMod 2) :
    (multipedeGraph A b).Adj (.segHub i₁) (.foot i₂ x) ↔ i₁ = i₂ := Iff.rfl

/-- `foot i₁ x` is adjacent to `segHub i₂` iff `i₁ = i₂`. -/
@[simp] theorem multipedeGraph_adj_foot_segHub (i₁ : Fin s) (x : ZMod 2) (i₂ : Fin s) :
    (multipedeGraph A b).Adj (.foot i₁ x) (.segHub i₂) ↔ i₁ = i₂ := Iff.rfl

/-- Two feet are adjacent iff they belong to the same segment with opposite bits. -/
@[simp] theorem multipedeGraph_adj_foot_foot (i₁ : Fin s) (x₁ : ZMod 2) (i₂ : Fin s) (x₂ : ZMod 2) :
    (multipedeGraph A b).Adj (.foot i₁ x₁) (.foot i₂ x₂) ↔ i₁ = i₂ ∧ x₁ ≠ x₂ := Iff.rfl

/-- `clsHub j₁` is adjacent to a parity vertex of clause `j₂` iff `j₁ = j₂`. -/
@[simp] theorem multipedeGraph_adj_clsHub_parity (j₁ j₂ : Fin m)
    (α : {i : Fin s // A j₂ i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j₂) :
    (multipedeGraph A b).Adj (.clsHub j₁) (.parity j₂ α hα) ↔ j₁ = j₂ := Iff.rfl

/-- A parity vertex of clause `j₁` is adjacent to `clsHub j₂` iff `j₁ = j₂`. -/
@[simp] theorem multipedeGraph_adj_parity_clsHub (j₁ : Fin m)
    (α : {i : Fin s // A j₁ i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j₁) (j₂ : Fin m) :
    (multipedeGraph A b).Adj (.parity j₁ α hα) (.clsHub j₂) ↔ j₁ = j₂ := Iff.rfl

/-- A parity vertex of clause `j` is adjacent to `foot i x` iff `A j i ≠ 0` and `α i = x`. -/
@[simp] theorem multipedeGraph_adj_parity_foot (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) (i : Fin s) (x : ZMod 2) :
    (multipedeGraph A b).Adj (.parity j α hα) (.foot i x) ↔
      ∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = x := Iff.rfl

/-- `foot i x` is adjacent to a parity vertex of clause `j` iff `A j i ≠ 0` and `α i = x`. -/
@[simp] theorem multipedeGraph_adj_foot_parity (i : Fin s) (x : ZMod 2) (j : Fin m)
    (α : {k : Fin s // A j k ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    (multipedeGraph A b).Adj (.foot i x) (.parity j α hα) ↔
      ∃ hi : A j i ≠ 0, α ⟨i, hi⟩ = x := Iff.rfl

/-- `tailLeaf` is never adjacent to `segHub`. -/
@[simp] theorem not_multipedeGraph_adj_tailLeaf_segHub (i : Fin s) :
    ¬ (multipedeGraph A b).Adj .tailLeaf (.segHub i) := id

/-- `tailLeaf` is never adjacent to `clsHub`. -/
@[simp] theorem not_multipedeGraph_adj_tailLeaf_clsHub (j : Fin m) :
    ¬ (multipedeGraph A b).Adj .tailLeaf (.clsHub j) := id

/-- `tailLeaf` is never adjacent to `foot`. -/
@[simp] theorem not_multipedeGraph_adj_tailLeaf_foot (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj .tailLeaf (.foot i x) := id

/-- `tailLeaf` is never adjacent to `parity`. -/
@[simp] theorem not_multipedeGraph_adj_tailLeaf_parity (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj .tailLeaf (.parity j α hα) := id

/-- `tailMid` is never adjacent to `clsHub`. -/
@[simp] theorem not_multipedeGraph_adj_tailMid_clsHub (j : Fin m) :
    ¬ (multipedeGraph A b).Adj .tailMid (.clsHub j) := id

/-- `tailMid` is never adjacent to `foot`. -/
@[simp] theorem not_multipedeGraph_adj_tailMid_foot (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj .tailMid (.foot i x) := id

/-- `tailMid` is never adjacent to `parity`. -/
@[simp] theorem not_multipedeGraph_adj_tailMid_parity (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj .tailMid (.parity j α hα) := id

/-- `segHub` is never adjacent to `tailLeaf`. -/
@[simp] theorem not_multipedeGraph_adj_segHub_tailLeaf (i : Fin s) :
    ¬ (multipedeGraph A b).Adj (.segHub i) .tailLeaf := id

/-- `segHub` is never adjacent to `parity`. -/
@[simp] theorem not_multipedeGraph_adj_segHub_parity (i : Fin s) (j : Fin m)
    (α : {k : Fin s // A j k ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj (.segHub i) (.parity j α hα) := id

/-- `clsHub` is never adjacent to `tailLeaf`. -/
@[simp] theorem not_multipedeGraph_adj_clsHub_tailLeaf (j : Fin m) :
    ¬ (multipedeGraph A b).Adj (.clsHub j) .tailLeaf := id

/-- `clsHub` is never adjacent to `tailMid`. -/
@[simp] theorem not_multipedeGraph_adj_clsHub_tailMid (j : Fin m) :
    ¬ (multipedeGraph A b).Adj (.clsHub j) .tailMid := id

/-- `clsHub` is never adjacent to `foot`. -/
@[simp] theorem not_multipedeGraph_adj_clsHub_foot (j : Fin m) (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj (.clsHub j) (.foot i x) := id

/-- `foot` is never adjacent to `tailLeaf`. -/
@[simp] theorem not_multipedeGraph_adj_foot_tailLeaf (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj (.foot i x) .tailLeaf := id

/-- `foot` is never adjacent to `tailMid`. -/
@[simp] theorem not_multipedeGraph_adj_foot_tailMid (i : Fin s) (x : ZMod 2) :
    ¬ (multipedeGraph A b).Adj (.foot i x) .tailMid := id

/-- `foot` is never adjacent to `clsHub`. -/
@[simp] theorem not_multipedeGraph_adj_foot_clsHub (i : Fin s) (x : ZMod 2) (j : Fin m) :
    ¬ (multipedeGraph A b).Adj (.foot i x) (.clsHub j) := id

/-- `parity` is never adjacent to `tailLeaf`. -/
@[simp] theorem not_multipedeGraph_adj_parity_tailLeaf (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj (.parity j α hα) .tailLeaf := id

/-- `parity` is never adjacent to `tailMid`. -/
@[simp] theorem not_multipedeGraph_adj_parity_tailMid (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) :
    ¬ (multipedeGraph A b).Adj (.parity j α hα) .tailMid := id

/-- `parity` is never adjacent to `segHub`. -/
@[simp] theorem not_multipedeGraph_adj_parity_segHub (j : Fin m)
    (α : {i : Fin s // A j i ≠ 0} → ZMod 2) (hα : ∑ u, α u = b j) (i : Fin s) :
    ¬ (multipedeGraph A b).Adj (.parity j α hα) (.segHub i) := id

/-- Distinct or equal parity vertices are never adjacent in `multipedeGraph`. -/
@[simp] theorem not_multipedeGraph_adj_parity_parity (j₁ : Fin m)
    (α₁ : {i : Fin s // A j₁ i ≠ 0} → ZMod 2) (hα₁ : ∑ u, α₁ u = b j₁) (j₂ : Fin m)
    (α₂ : {i : Fin s // A j₂ i ≠ 0} → ZMod 2) (hα₂ : ∑ u, α₂ u = b j₂) :
    ¬ (multipedeGraph A b).Adj (.parity j₁ α₁ hα₁) (.parity j₂ α₂ hα₂) := id

end MultipedeAdjSimp

instance {m s : ℕ} {A : Matrix (Fin m) (Fin s) (ZMod 2)} {b : Fin m → ZMod 2} :
    DecidableRel (multipedeGraph A b).Adj := fun x y => by
  cases x <;> cases y <;>
    simp only [multipedeGraph_adj_tailLeaf_tailMid, multipedeGraph_adj_tailMid_tailLeaf,
      multipedeGraph_adj_tailMid_segHub, multipedeGraph_adj_segHub_tailMid,
      multipedeGraph_adj_segHub_segHub, multipedeGraph_adj_segHub_clsHub,
      multipedeGraph_adj_clsHub_segHub, multipedeGraph_adj_clsHub_clsHub,
      multipedeGraph_adj_segHub_foot, multipedeGraph_adj_foot_segHub,
      multipedeGraph_adj_foot_foot, multipedeGraph_adj_clsHub_parity,
      multipedeGraph_adj_parity_clsHub, multipedeGraph_adj_parity_foot,
      multipedeGraph_adj_foot_parity, not_multipedeGraph_adj_tailLeaf_segHub,
      not_multipedeGraph_adj_tailLeaf_clsHub, not_multipedeGraph_adj_tailLeaf_foot,
      not_multipedeGraph_adj_tailLeaf_parity, not_multipedeGraph_adj_tailMid_clsHub,
      not_multipedeGraph_adj_tailMid_foot, not_multipedeGraph_adj_tailMid_parity,
      not_multipedeGraph_adj_segHub_tailLeaf, not_multipedeGraph_adj_segHub_parity,
      not_multipedeGraph_adj_clsHub_tailLeaf, not_multipedeGraph_adj_clsHub_tailMid,
      not_multipedeGraph_adj_clsHub_foot, not_multipedeGraph_adj_foot_tailLeaf,
      not_multipedeGraph_adj_foot_tailMid, not_multipedeGraph_adj_foot_clsHub,
      not_multipedeGraph_adj_parity_tailLeaf, not_multipedeGraph_adj_parity_tailMid,
      not_multipedeGraph_adj_parity_segHub, not_multipedeGraph_adj_parity_parity,
      SimpleGraph.irrefl] <;>
    exact inferInstance

end Cslib.Algorithms.GraphIsomorphism.TwinAffineCoset
