/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity

/-!
# Parity boundary of a family of sets

XORing a collection of parity equations cancels every variable of even multiplicity.
The remaining variables form the parity boundary of the selected equations.

## Main definitions

* `Cslib.parityBoundary` collects elements of odd multiplicity in a subfamily.

## Main results

* `Cslib.parityBoundary_symmDiff` shows that taking the boundary preserves symmetric difference.
* `Cslib.parityOn_parityBoundary` evaluates the XOR of the selected equations.
-/

public section

namespace Cslib

open Finset
open scoped symmDiff

variable {ι α : Type*} [Fintype α] [DecidableEq α]

/-- Elements occurring an odd number of times among the sets indexed by `S`. -/
def parityBoundary (T : ι → Finset α) (S : Finset ι) : Finset α :=
  univ.filter fun v => parityOn S fun i => decide (v ∈ T i)

variable (T : ι → Finset α) (S U : Finset ι)

theorem mem_parityBoundary (v : α) :
    v ∈ parityBoundary T S ↔ (S.filter fun i => v ∈ T i).card % 2 = 1 := by
  simp [parityBoundary, parityOn]

@[simp] theorem parityBoundary_empty : parityBoundary T ∅ = ∅ := by
  simp [parityBoundary]

@[simp] theorem parityBoundary_singleton (i : ι) : parityBoundary T {i} = T i := by
  ext v
  simp [parityBoundary]

theorem parityBoundary_symmDiff [DecidableEq ι] :
    parityBoundary T (S ∆ U) = parityBoundary T S ∆ parityBoundary T U := by
  ext v
  simp only [parityBoundary, mem_filter, mem_univ, true_and, parityOn_symmDiff, mem_symmDiff]
  cases parityOn S (fun i => decide (v ∈ T i)) <;>
    cases parityOn U (fun i => decide (v ∈ T i)) <;> decide

/-- The parity of the boundary is the parity of all the selected equations. -/
theorem parityOn_parityBoundary (x : α → Bool) :
    parityOn (parityBoundary T S) x = parityOn S (fun i => parityOn (T i) x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hinsert : insert i S = {i} ∆ S := by
      rw [symmDiff_eq_union (disjoint_singleton_left.mpr hi), singleton_union]
    rw [parityOn_insert hi, hinsert, parityBoundary_symmDiff, parityBoundary_singleton,
      parityOn_symmDiff, ih]

end Cslib
