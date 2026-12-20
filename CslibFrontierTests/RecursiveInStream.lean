/-
Copyright (c) 2026 Matthew Doty, viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, viniciusdepadua
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Computability.RecursiveInStreamFan

/-!
# Boundary and counterexample tests for oracle-relative and type-2 stream computability

Covers undefined-branch partial joins, discontinuity of the zero-sequence indicator on Baire space,
a continuous partial stream map (`nextNonzeroPos`) with a non-open `Gδ` domain, and the nontrivial
modulus lower bound for the identity map on Cantor space.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.RecursiveInStream

open Cslib.ForMathlib.Nat.RecursiveIn Cslib.ForMathlib.Nat.RecursiveIn.Code
open scoped Cslib.ForMathlib.Partrec Computability

-- Partial join preserves undefinedness on one branch while keeping the other branch defined.
private def noneO : ℕ →. ℕ := fun _ => Part.none
private def idO : ℕ →. ℕ := fun n => Part.some n

example : ¬((noneO ⊕ idO) (2 * 3)).Dom ∧ (noneO ⊕ idO) (2 * 3 + 1) = Part.some 7 := by
  constructor
  · rw [Cslib.ForMathlib.Partrec.Join.even]; simp [noneO]
  · rw [Cslib.ForMathlib.Partrec.Join.odd]; rfl

-- The zero-sequence indicator is discontinuous, hence not computable relative to any total oracle.
open Classical in
example : ¬ ∃ p : ℕ → ℕ,
    StreamComputableIn p (fun x _ => if x = 0 then 1 else 0 : (ℕ → ℕ) → ℕ → ℕ) := by
  rw [← continuous_iff_streamComputableIn, continuous_iff_forall_exists_cylinder]
  intro h
  obtain ⟨k, hk⟩ := h 0 0
  have := hk (Function.update 0 k 1) (PiNat.update_mem_cylinder _ _ _)
  simp at this

-- Partial map on sequences with infinitely many nonzero entries: non-open domain, yet continuous.
private def nextNonzeroPos : (ℕ → ℕ) →. (ℕ → ℕ) :=
  fun x => ⟨∀ k, ∃ m ≥ k, x m ≠ 0, fun hx n => Nat.find (hx n)⟩

example : ¬ IsOpen nextNonzeroPos.Dom := by
  intro hopen
  have hone : (fun _ => 1 : ℕ → ℕ) ∈ nextNonzeroPos.Dom := fun k => ⟨k, le_rfl, one_ne_zero⟩
  obtain ⟨_, ⟨z, k, rfl⟩, hz, hsub⟩ := (PiNat.isTopologicalBasis_cylinders fun _ : ℕ => ℕ)
    |>.exists_subset_of_mem_open hone hopen
  have hzero : (fun i => if i < k then 1 else 0 : ℕ → ℕ) ∈ nextNonzeroPos.Dom := by
    refine hsub ?_
    rw [← PiNat.mem_cylinder_iff_eq.1 hz]
    intro i hi
    simp [hi]
  obtain ⟨m, hm, hne⟩ := hzero k
  exact hne (by simp [Nat.not_lt.2 hm])

example : Continuous fun x : nextNonzeroPos.Dom => (nextNonzeroPos x).get x.property := by
  refine continuous_get_iff_forall_exists_cylinder.2 fun x y hy n => ?_
  obtain ⟨hx, rfl⟩ := hy
  refine ⟨Nat.find (hx n) + 1, fun x' hcyl y' hy' => ?_⟩
  obtain ⟨hx', rfl⟩ := hy'
  change Nat.find (hx' n) = Nat.find (hx n)
  have hspec := Nat.find_spec (hx n)
  refine (Nat.find_eq_iff (hx' n)).2 ⟨⟨hspec.1, ?_⟩, fun m hm => ?_⟩
  · rw [PiNat.mem_cylinder_iff.1 hcyl _ (Nat.lt_succ_self _)]
    exact hspec.2
  · rw [PiNat.mem_cylinder_iff.1 hcyl _ (Nat.lt_succ_of_lt hm)]
    exact Nat.find_min (hx n) hm

-- Every modulus of the identity map on Cantor space must read past entry `n`.
example (m : ℕ → ℕ) (hm : ∀ n, ∀ x ∈ cantorSpace, ∀ y ∈ cantorSpace,
    (∀ i < m n, x i = y i) → x n = y n) (n : ℕ) : n < m n := by
  by_contra h
  have := hm n 0 (mem_cantorSpace.2 fun _ => Nat.zero_le _) (fun i => if i = n then 1 else 0)
    (mem_cantorSpace.2 fun i => by split <;> omega) fun i hi => by
      simp only [Pi.zero_apply]; split <;> omega
  simp at this

end CslibFrontierTests.RecursiveInStream
