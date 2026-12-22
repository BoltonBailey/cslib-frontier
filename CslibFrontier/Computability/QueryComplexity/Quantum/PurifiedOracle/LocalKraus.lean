/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.TableRegister

/-!
# A single-cell query to a table

The address projectors split the device into orthogonal subspaces. On each subspace
the query can depend on one specified cell, or on no cell at all. The same condition
covers a classical read at a fixed address and a coherent XOR query.

## Main results

* `isLocalKraus_read` verifies the condition for a classical read.
* `IsLocalKraus.map` transports locality along a unital star algebra homomorphism.
* `IsLocalKraus.ctrl_eq_sum` splits a controlled operation into its address components.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset TableRegister

variable {X : Type*} [Fintype X] {V : X → Type*}

/-- A complete family of operations `Q r T` on a device `D`, with classical outcome `r`
and table `T`. Projectors `A` split the input by address. On `A (some x)` the action can
depend only on `T x`. On `A none` it must be independent of the table.

Locality constrains the input to the query. The operation may change the address
register. A coherent query has one outcome (`Rep = Unit`), whereas a classical read
at `x` has one outcome per value of `V x`. -/
structure IsLocalKraus {Rep : Type*} {D : Type*} [Fintype Rep] [Fintype D] [DecidableEq D]
    (Q : Rep → Table V → Matrix D D ℂ) (A : Option X → Matrix D D ℂ) : Prop where
  /-- The outcome operators form a complete family for each fixed table. -/
  complete : ∀ T, ∑ r, (Q r T)ᴴ * Q r T = 1
  /-- The address tests are self-adjoint. -/
  isHermitian : ∀ a, (A a).IsHermitian
  /-- Repeating the same test preserves the projected state. -/
  mul_self : ∀ a, A a * A a = A a
  /-- The address subspaces span the device space. -/
  sum_eq_one : ∑ a, A a = 1
  /-- On an enabled address only the selected table entry matters. -/
  local_some : ∀ r x (T T' : Table V), T x = T' x → Q r T * A (some x) = Q r T' * A (some x)
  /-- The disabled subspace is independent of the table. -/
  local_none : ∀ r (T T' : Table V), Q r T * A none = Q r T' * A none

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Applying a unital star algebra homomorphism to all operations and address
projectors preserves locality, including independence on the disabled subspace. -/
theorem IsLocalKraus.map {D' R : Type*} [Fintype D'] [DecidableEq D'] [Fintype R]
    {Q : R → Table V → Matrix D D ℂ} {A : Option X → Matrix D D ℂ}
    (h : IsLocalKraus Q A) (f : Matrix D D ℂ →⋆ₐ[ℂ] Matrix D' D' ℂ) :
    IsLocalKraus (fun r T => f (Q r T)) fun a => f (A a) where
  complete T := by
    simpa only [map_sum, map_mul, map_one, ← star_eq_conjTranspose, map_star] using
      congrArg f (h.complete T)
  isHermitian a := by
    simpa only [IsHermitian, ← star_eq_conjTranspose, map_star] using
      congrArg f (h.isHermitian a).eq
  mul_self a := by rw [← map_mul, h.mul_self]
  sum_eq_one := by rw [← map_sum, h.sum_eq_one, map_one]
  local_some r x T T' hT := by rw [← map_mul, ← map_mul, h.local_some r x T T' hT]
  local_none r T T' := by rw [← map_mul, ← map_mul, h.local_none r T T']

/-- A classical read is a local Kraus family: `Q_v(T) = [T x = v] · 1`, with
`A (some x) = 1`. Its controlled operators are the value projectors of register `x`. -/
theorem isLocalKraus_read [DecidableEq X] (x : X) [Fintype (V x)] [DecidableEq (V x)] :
    IsLocalKraus (D := D) (fun (v : V x) (T : Table V) => if T x = v then 1 else 0)
      (fun a => if a = some x then 1 else 0) where
  complete T := by
    simp only [apply_ite conjTranspose, conjTranspose_one, conjTranspose_zero, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  isHermitian a := by split_ifs <;> simp [IsHermitian]
  mul_self a := by split_ifs <;> simp
  sum_eq_one := by
    rw [Finset.sum_ite_eq']
    simp
  local_some r y T T' h := by
    by_cases hy : y = x
    · subst hy
      simp [h]
    · simp [hy]
  local_none r T T' := by simp

/-- A local Kraus element splits along the projectors `A a`:
`ctrl (Q r) = ∑ a, ctrl (fun T => Q r T * A a)`. -/
theorem IsLocalKraus.ctrl_eq_sum [∀ x, DecidableEq (V x)]
    {Rep : Type*} [Fintype Rep] {Q : Rep → Table V → Matrix D D ℂ}
    {A : Option X → Matrix D D ℂ} (hQ : IsLocalKraus Q A) (r : Rep) :
    ctrl (Q r) = ∑ a, ctrl fun T => Q r T * A a := by
  rw [← ctrl_sum univ fun a T => Q r T * A a]
  congr 1
  funext T
  rw [← Finset.mul_sum, hQ.sum_eq_one, Matrix.mul_one]

end Cslib.Quantum.PurifiedOracle
