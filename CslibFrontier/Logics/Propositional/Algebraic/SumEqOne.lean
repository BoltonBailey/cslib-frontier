/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Tactic.TotalDegree

/-!
# Polynomial for a sum-to-one constraint

At an assignment `a : V → R`, `sumEqOnePoly s v` evaluates to zero exactly when
`∑ j ∈ s, a (v j) = 1`. Distinct indices with the same image under `v` contribute separately.
-/

public section

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial

variable {ι V R : Type*} [CommRing R]

/-- One minus the sum of the variables selected by `v` on `s`. -/
@[expose] noncomputable def sumEqOnePoly (s : Finset ι) (v : ι → V) : MvPolynomial V R :=
  1 - ∑ j ∈ s, X (v j)

/-- The sum-to-one polynomial on an empty index set is the constant one. -/
@[simp] theorem sumEqOnePoly_empty (v : ι → V) :
    sumEqOnePoly (R := R) ∅ v = 1 := by
  simp [sumEqOnePoly]

/-- Renaming the variables composes the coordinate map with the renaming. -/
@[simp] theorem rename_sumEqOnePoly {W : Type*} (f : V → W) (s : Finset ι) (v : ι → V) :
    rename f (sumEqOnePoly (R := R) s v) = sumEqOnePoly s (fun j => f (v j)) := by
  simp only [sumEqOnePoly, map_sub, map_one, map_sum, rename_X]

/-- Evaluating a sum-to-one polynomial subtracts the sum of the selected values from one. -/
@[simp] theorem eval_sumEqOnePoly (a : V → R) (s : Finset ι) (v : ι → V) :
    eval a (sumEqOnePoly s v) = 1 - ∑ j ∈ s, a (v j) := by
  simp only [sumEqOnePoly, map_sub, map_one, map_sum, eval_X]

/-- A sum-to-one polynomial has total degree at most one. -/
theorem totalDegree_sumEqOnePoly_le (s : Finset ι) (v : ι → V) :
    (sumEqOnePoly (R := R) s v).totalDegree ≤ 1 := by
  total_degree [sumEqOnePoly]

/-- Over a nontrivial commutative ring, a sum-to-one polynomial on a nonempty index set with
injective variable map has total degree `1`. -/
theorem totalDegree_sumEqOnePoly_eq_one [Nontrivial R] {s : Finset ι} {v : ι → V}
    (hs : s.Nonempty) (hv : Set.InjOn v s) :
    (sumEqOnePoly (R := R) s v).totalDegree = 1 := by
  classical
  refine le_antisymm (totalDegree_sumEqOnePoly_le s v) ?_
  obtain ⟨j₀, hj₀⟩ := hs
  have hcoeff : (sumEqOnePoly (R := R) s v).coeff (Finsupp.single (v j₀) 1) = -1 := by
    simp only [sumEqOnePoly, AddMonoidAlgebra.coeff_sub_apply, coeff_one, coeff_sum, coeff_X]
    have h0ne : (0 : V →₀ ℕ) ≠ Finsupp.single (v j₀) 1 := fun h0 => by
      have := congrArg (fun d : V →₀ ℕ => d (v j₀)) h0
      simp at this
    rw [ite_eq_right h0ne.symm, zero_sub]
    congr 1
    rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left rfl
    · intro j hj hne
      exact ite_eq_right fun heq =>
        hne (hv hj hj₀ (Finsupp.single_left_injective one_ne_zero heq.symm))
    · intro hnot
      exact absurd hj₀ hnot
  have hmem : Finsupp.single (v j₀) 1 ∈ (sumEqOnePoly (R := R) s v).support := by
    rw [mem_support_iff, hcoeff]
    exact neg_ne_zero.2 one_ne_zero
  simpa only [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem

end Cslib.Logic.PL.Algebraic
