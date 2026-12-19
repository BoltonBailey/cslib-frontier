/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
public import CslibFrontier.Init
import Mathlib.Tactic.Linarith

/-!
# Shared Internal Helpers for Sharp RIP and Iterative Recovery

Privately imported norm, support-restriction, sparsity, and constant-sum helpers reused across the
submodules of `CslibFrontier.Foundations.Analysis.CompressedSensing.SharpRIPAndIterativeRecovery`.
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing.SharpRIPInternal

open Finset
open scoped BigOperators

/-- Restricting to `S` keeps coordinates inside `S`. -/
@[scoped grind =]
theorem restrictSupport_of_mem {N : ℕ} {S : Finset (Fin N)} {x : Fin N → ℝ} {j : Fin N}
    (hj : j ∈ S) : restrictSupport S x j = x j :=
  ite_eq_left hj

/-- Restricting to `S` zeroes coordinates outside `S`. -/
@[scoped grind =]
theorem restrictSupport_of_notMem {N : ℕ} {S : Finset (Fin N)} {x : Fin N → ℝ} {j : Fin N}
    (hj : j ∉ S) : restrictSupport S x j = 0 :=
  ite_eq_right hj

/-- Restricting to disjoint sets sums to restricting to their union. -/
theorem restrictSupport_union_of_disjoint {N : ℕ} {S T : Finset (Fin N)} (hST : Disjoint S T)
    (x : Fin N → ℝ) :
    restrictSupport S x + restrictSupport T x = restrictSupport (S ∪ T) x := funext fun j => by
  have hdisj : j ∈ S → j ∉ T := fun h => Finset.disjoint_left.mp hST h
  simp only [Pi.add_apply, restrictSupport, Finset.mem_union]
  split_ifs <;> grind

/-- Restricting to `S` and to `Sᶜ` decomposes any vector into an additive sum. -/
theorem restrictSupport_add_compl {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    restrictSupport S x + restrictSupport Sᶜ x = x := funext fun j => by
  by_cases hj : j ∈ S <;> grind [Pi.add_apply, Finset.mem_compl]

/-- Restricting a vector to a set of cardinality at most `s` yields an `s`-sparse vector. -/
theorem isSparse_restrictSupport {N s : ℕ} {S : Finset (Fin N)} (hS : S.card ≤ s)
    (x : Fin N → ℝ) : IsSparse s (restrictSupport S x) :=
  ⟨S, hS, fun _ hj => restrictSupport_of_notMem hj⟩

/-- The sum of two vectors vanishing outside a set `W` of size at most `K` is `K`-sparse. -/
theorem isSparse_add_of_vanish {N K : ℕ} {W : Finset (Fin N)} (hW : W.card ≤ K)
    {u v : Fin N → ℝ} (hu : ∀ j, j ∉ W → u j = 0) (hv : ∀ j, j ∉ W → v j = 0) :
    IsSparse K (u + v) :=
  ⟨W, hW, fun j hj => by simp only [Pi.add_apply, hu j hj, hv j hj, add_zero]⟩

/-- The difference of two vectors vanishing outside a set `W` of size at most `K` is `K`-sparse. -/
theorem isSparse_sub_of_vanish {N K : ℕ} {W : Finset (Fin N)} (hW : W.card ≤ K)
    {u v : Fin N → ℝ} (hu : ∀ j, j ∉ W → u j = 0) (hv : ∀ j, j ∉ W → v j = 0) :
    IsSparse K (u - v) :=
  ⟨W, hW, fun j hj => by simp only [Pi.sub_apply, hu j hj, hv j hj, sub_zero]⟩

/-- Coordinate Cauchy–Schwarz in non-absolute form. -/
theorem sum_mul_le_l2Norm {m : ℕ} (a b : Fin m → ℝ) :
    ∑ i : Fin m, a i * b i ≤ l2Norm a * l2Norm b :=
  (le_abs_self _).trans (abs_sum_mul_le_sqrt Finset.univ a b)

/-- Upper `ℓ₂` RIP bound for a `K`-sparse vector. -/
theorem l2Norm_mulVec_le_of_hasRIP {m N K : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A K δ) {x : Fin N → ℝ} (hx : IsSparse K x) :
    l2Norm (A.mulVec x) ≤ Real.sqrt (1 + δ) * l2Norm x := by
  have hδ := hrip.1
  rw [l2Norm, l2Norm, ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + δ)]
  exact Real.sqrt_le_sqrt (hrip.2 x hx).2

/-- A sum over `S` whose summands all equal `c` evaluates to `S.card * c`. -/
theorem sum_eq_card_mul {α : Type*} {S : Finset α} {f : α → ℝ} {c : ℝ}
    (h : ∀ j ∈ S, f j = c) : ∑ j ∈ S, f j = (S.card : ℝ) * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

end Cslib.CompressedSensing.SharpRIPInternal
