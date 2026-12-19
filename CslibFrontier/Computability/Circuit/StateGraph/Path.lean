/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Signature
public import Mathlib.Data.Set.Insert

/-!
# Paths of available values

A vertex records every value a program can still use. In the pointwise interpretation these
are the functions selectable as outputs. A line adjoins one value, so an argument can be used
again or repeated. We retain loops to account even for the cost of redundant lines.

`StatePath` records the exact sum of arbitrary natural operation costs. Its endpoints need
not be finite. The states reachable from fixed sources are union-closed by `StatePath.union`
and accessible by `StatePath.exists_erase`. When the reachable ground set is finite, removing
the sources thus gives an antimatroid. This is an original formulation.
-/

public section

namespace Cslib.Circuits

universe v u
variable {σ : Signature.{v}} {U : Type u}

/-- A path in the semantic graph of an interpretation, indexed by endpoint and total cost. -/
inductive StatePath (I : Interpretation σ U) (w : σ.Op → ℕ) (S : Set U) : Set U → ℕ → Prop
  /-- A path may stop immediately. -/
  | refl : StatePath I w S S 0
  /-- One more line reads any tuple from the current state. -/
  | gate {T : Set U} {k : ℕ} (p : StatePath I w S T k) (op : σ.Op)
      (args : Fin (σ.Arity op) → U) (ha : ∀ i, args i ∈ T) :
      StatePath I w S (insert (I op args) T) (k + w op)

namespace StatePath

variable {I : Interpretation σ U} {w : σ.Op → ℕ} {S T R : Set U} {k l : ℕ}

theorem subset (p : StatePath I w S T k) : S ⊆ T := by
  induction p with
  | refl => exact Set.Subset.rfl
  | gate _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

theorem trans (p : StatePath I w S T k) (q : StatePath I w T R l) :
    StatePath I w S R (k + l) := by
  induction q with
  | refl => exact p
  | gate _ op args ha ih =>
    rw [← Nat.add_assoc]
    exact ih.gate op args ha

/-- Replay a construction in a larger initial state, preserving the exact cost. -/
theorem replay (p : StatePath I w S T k) (h : S ⊆ R) :
    StatePath I w R (R ∪ T) k := by
  induction p with
  | refl =>
    rw [Set.union_eq_self_of_subset_right h]
    exact .refl
  | gate _ op args ha ih =>
    rw [Set.union_insert]
    exact ih.gate op args fun i => Or.inr (ha i)

theorem union (p : StatePath I w S T k) (q : StatePath I w S R l) :
    StatePath I w S (T ∪ R) (k + l) :=
  p.trans (q.replay p.subset)

/-- A noninitial state can lose one nonsource value and remain reachable. -/
theorem exists_erase (p : StatePath I w S T k) (h : T ≠ S) :
    ∃ x ∈ T \ S, ∃ l ≤ k, StatePath I w S (T \ {x}) l := by
  induction p with
  | refl => exact (h rfl).elim
  | @gate T k p op args _ ih =>
    by_cases hx : I op args ∈ T
    · rw [Set.insert_eq_of_mem hx] at h ⊢
      obtain ⟨x, hx', l, hl, q⟩ := ih h
      exact ⟨x, hx', l, Nat.le_add_right_of_le hl, q⟩
    · refine ⟨I op args, ⟨Set.mem_insert _ _, fun hs => hx (p.subset hs)⟩,
        k, Nat.le_add_right _ _, ?_⟩
      rwa [Set.insert_sdiff_self_of_notMem hx]

end StatePath

end Cslib.Circuits
