/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Sparse
import CslibFrontier.Tactic.LinarithCast

/-!
# Expected number of occupied cells

For a normalized `k`-sparse vector, the sum of the probabilities of detecting occupation
at each cell is at most `k`. The theorem also covers unnormalized branches.

The proof splits one cell at a time. Both branches keep the support bound. The occupied
branch spends one unit of it, since only terms supported on a set containing the cell
survive. Keeping track of that unit avoids constructing a joint measurement indexed by
all subsets of addresses.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix TableRegister Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {V : X → Type*} [∀ x, Fintype (V x)]
  [∀ x, DecidableEq (V x)] {D : Type*} [Fintype D] [DecidableEq D]
  {φ : EuclideanSpace ℂ (D × Table V)} {S : Finset X} {k : ℕ}

/-- Uniformity tests at any two cells commute. -/
theorem uniformAt_commute (x y : X) :
    Commute (uniformAt V D x) (uniformAt V D y) := by
  by_cases h : x = y
  · subst y
    exact Commute.refl _
  exact onRegister_commute h _ _

/-- A uniformity test and an occupation test commute, even at the same cell. -/
theorem uniformAt_commute_occupiedAt (x y : X) :
    Commute (uniformAt V D x) (occupiedAt V D y) :=
  (Commute.one_right _).sub_right (uniformAt_commute x y)

/-- Occupation tests commute at any two cells. -/
theorem occupiedAt_commute (x y : X) :
    Commute (occupiedAt V D x) (occupiedAt V D y) :=
  (Commute.one_left _).sub_left (uniformAt_commute_occupiedAt x y)

/-- An operation on the device alone leaves the occupation test on the table unchanged. -/
theorem occupiedAt_commute_onDevice (x : X) (G : Matrix D D ℂ) :
    Commute (occupiedAt V D x) (onDevice G) :=
  (Commute.one_left _).sub_left (onRegister_commute_onDevice x _ G)

theorem Supported.uniformAt_apply (x : X) (h : Supported S φ) :
    Supported S ((uniformAt V D x).toEuclideanLin φ) := fun y hy => by
  rw [toEuclideanLin_comm_apply (uniformAt_commute y x), h y hy]

theorem Supported.occupiedAt_apply (x : X) (h : Supported S φ) :
    Supported S ((occupiedAt V D x).toEuclideanLin φ) := fun y hy => by
  rw [occupiedAt, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
    map_sub, h y hy, h.uniformAt_apply x y hy]

/-- At most `k` cells can be occupied, counting `n` already detected outside `s`. -/
private def budget (V : X → Type*) [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)]
    (D : Type*) [Fintype D] [DecidableEq D] (k n : ℕ) (s : Finset X) :
    Submodule ℂ (EuclideanSpace ℂ (D × Table V)) :=
  Submodule.span ℂ {ψ | ∃ S : Finset X, (s ∩ S).card + n ≤ k ∧ Supported S ψ}

private theorem split_budget {x : X} {s : Finset X} {n : ℕ} (hx : x ∉ s)
    (h : φ ∈ budget V D k n (insert x s)) :
    (uniformAt V D x).toEuclideanLin φ ∈ budget V D k n s ∧
    (occupiedAt V D x).toEuclideanLin φ ∈ budget V D k (n + 1) s := by
  rw [budget] at h
  induction h using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨S, hS, hψ⟩ := hψ
    constructor
    · have hle : s ∩ S ⊆ insert x s ∩ S :=
        inter_subset_inter (subset_insert _ _) (Subset.refl _)
      exact Submodule.subset_span ⟨S, (Nat.add_le_add_right (card_le_card hle) _).trans hS,
        hψ.uniformAt_apply x⟩
    · by_cases h : x ∈ S
      · rw [insert_inter_of_mem h, card_insert_of_notMem (by simp [hx])] at hS
        exact Submodule.subset_span ⟨S, by omega, hψ.occupiedAt_apply x⟩
      · rw [occupiedAt, map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
          hψ x h, sub_self]
        exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ i j =>
    simp only [map_add]
    exact ⟨Submodule.add_mem _ i.1 j.1, Submodule.add_mem _ i.2 j.2⟩
  | smul c _ _ i =>
    simp only [map_smul]
    exact ⟨Submodule.smul_mem _ c i.1, Submodule.smul_mem _ c i.2⟩

private theorem sum_bound {n : ℕ} {s : Finset X} (h : φ ∈ budget V D k n s) :
    (∑ y ∈ s, ‖(occupiedAt V D y).toEuclideanLin φ‖ ^ 2) + (n : ℝ) * ‖φ‖ ^ 2 ≤
      (k : ℝ) * ‖φ‖ ^ 2 := by
  induction s using Finset.induction_on generalizing φ n with
  | empty =>
    rw [sum_empty, zero_add]
    by_cases hn : n ≤ k
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _)
    · have hz : φ = 0 := by simpa [budget, hn] using h
      simp [hz]
  | @insert x s hx ih =>
    obtain ⟨h₀, h₁⟩ := split_budget hx h
    have split (y : X) :
        ‖(occupiedAt V D y).toEuclideanLin φ‖ ^ 2 =
          ‖(occupiedAt V D y).toEuclideanLin ((uniformAt V D x).toEuclideanLin φ)‖ ^ 2 +
          ‖(occupiedAt V D y).toEuclideanLin ((occupiedAt V D x).toEuclideanLin φ)‖ ^ 2 := by
      rw [← toEuclideanLin_comm_apply (uniformAt_commute_occupiedAt x y),
        ← toEuclideanLin_comm_apply (occupiedAt_commute x y),
        norm_sq_uniformAt_add_norm_sq_occupiedAt]
    rw [sum_insert hx, sum_congr rfl (fun y _ => split y), sum_add_distrib,
      ← norm_sq_uniformAt_add_norm_sq_occupiedAt x φ]
    cast_linarith only [ih h₀, ih h₁]

/-- The total squared norm of the occupied components of a `k`-sparse vector is at most
`k` times its squared norm. -/
theorem sum_norm_sq_occupiedAt_le (h : Sparse k φ) :
    ∑ x, ‖(occupiedAt V D x).toEuclideanLin φ‖ ^ 2 ≤ (k : ℝ) * ‖φ‖ ^ 2 := by
  have hb : φ ∈ budget V D k 0 univ := by
    simpa only [budget, Sparse, univ_inter, add_zero] using h
  simpa using sum_bound hb

end Cslib.Quantum.PurifiedOracle
