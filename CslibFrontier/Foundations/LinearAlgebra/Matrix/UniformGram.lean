/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/DotProduct.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Families with a uniform Gram matrix

Vectors `v i ∈ K^κ` whose Gram matrix `(v i ⬝ᵥ v j)` is `(d - c) I + c J`, with `d` on the diagonal
and `c` off it, are linearly independent when `d ≠ c` and `d - c + m c ≠ 0`, where `m` is the
number of vectors: these are the two eigenvalues of `(d - c) I + c J`. So there are at most `|κ|`
such vectors. This is the linear algebra bound behind the oddtown theorem and Fisher's inequality
(`CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown`). The proof is direct: dotting a
vanishing combination `∑ g i • v i` with `v j` gives `c ∑ g + (d - c) g j = 0` for every `j`, and
summing over `j` forces `∑ g = 0`.

## Main results

* `Cslib.ForMathlib.linearIndependent_of_dotProduct_eq_ite`: linear independence for uniform
  diagonal `d`.
* `Cslib.ForMathlib.Fintype.card_le_of_dotProduct_eq_ite`: the resulting bound on the number of
  vectors.
* `Cslib.ForMathlib.linearIndependent_of_dotProduct_eq_ite_diag`: linear independence for
  nonuniform diagonal `d i > c ≥ 0` over a linearly ordered field (positive-definite Gram matrix).
* `Cslib.ForMathlib.Fintype.card_le_of_dotProduct_eq_ite_diag`: the resulting nonuniform rank
  bound.
-/

public section

open Finset

namespace Cslib.ForMathlib

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]

/-- Vectors whose Gram matrix is `(d - c) I + c J` are linearly independent when `d ≠ c` and
`d - c + |ι| c ≠ 0`. -/
theorem linearIndependent_of_dotProduct_eq_ite [DecidableEq ι] (v : ι → κ → K) (d c : K)
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then d else c) (hdc : d ≠ c)
    (hm : d - c + (Fintype.card ι : K) * c ≠ 0) : LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set S := ∑ i, g i with hS
  have hrow : ∀ j, S * c + g j * (d - c) = 0 := by
    intro j
    have h := congrArg (fun w => w ⬝ᵥ v j) hg
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, hv, zero_dotProduct] at h
    have key : ∀ i, g i * (if i = j then d else c) =
        g i * c + if i = j then g i * (d - c) else 0 := by
      intro i; split_ifs <;> ring
    rw [sum_congr rfl fun i _ => key i, sum_add_distrib, sum_ite_eq' univ j, ← sum_mul] at h
    simpa only [mem_univ, ite_true] using h
  have hS0 : S = 0 := by
    have h := sum_congr rfl fun j (_ : j ∈ (univ : Finset ι)) => hrow j
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← hS, sum_const_zero]
      at h
    have : S * (d - c + (Fintype.card ι : K) * c) = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_right hm
  intro j
  have h := hrow j
  rw [hS0, zero_mul, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hdc)

/-- The rank bound: a family of vectors in `K^κ` with Gram matrix `(d - c) I + c J`, `d ≠ c` and
`d - c + |ι| c ≠ 0`, has at most `|κ|` members. -/
theorem Fintype.card_le_of_dotProduct_eq_ite [DecidableEq ι] (v : ι → κ → K) (d c : K)
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then d else c) (hdc : d ≠ c)
    (hm : d - c + (Fintype.card ι : K) * c ≠ 0) : Fintype.card ι ≤ Fintype.card κ := by
  have h := (linearIndependent_of_dotProduct_eq_ite v d c hv hdc hm).fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card] at h

omit [Fintype ι] in
/-- Vectors over a linearly ordered field whose Gram matrix has diagonal entries `d i > c ≥ 0`
and constant off-diagonal entry `c` are linearly independent: any vanishing finite linear
combination `∑ i ∈ s, g i • v i = 0` satisfies
`∑ i ∈ s, (d i - c) * g i ^ 2 + c * (∑ i ∈ s, g i) ^ 2 = 0`. -/
theorem linearIndependent_of_dotProduct_eq_ite_diag [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq ι] (v : ι → κ → K) (d : ι → K) (c : K)
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then d i else c)
    (hc : 0 ≤ c) (hd : ∀ i, c < d i) : LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s g hg
  have hdot : (∑ i ∈ s, g i • v i) ⬝ᵥ (∑ j ∈ s, g j • v j) = 0 := by rw [hg, zero_dotProduct]
  have hquad : (∑ i ∈ s, g i • v i) ⬝ᵥ (∑ j ∈ s, g j • v j) =
      ∑ i ∈ s, (d i - c) * g i ^ 2 + c * (∑ i ∈ s, g i) ^ 2 := by
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv]
    have hsplit (j : ι) (hj : j ∈ s) :
        ∑ i ∈ s, g i * (if i = j then d i else c) = (d j - c) * g j + c * ∑ i ∈ s, g i := by
      have hterm (i : ι) : g i * (if i = j then d i else c) =
          (if i = j then (d j - c) * g j else 0) + c * g i := by
        split_ifs with h
        · subst h; ring
        · ring
      rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, sum_ite_eq' s j, ite_eq_left hj,
        ← mul_sum]
    calc ∑ j ∈ s, g j * ∑ i ∈ s, g i * (if i = j then d i else c)
        = ∑ j ∈ s, ((d j - c) * g j ^ 2 + g j * (c * ∑ i ∈ s, g i)) :=
          sum_congr rfl fun j hj => by rw [hsplit j hj]; ring
      _ = ∑ i ∈ s, (d i - c) * g i ^ 2 + c * (∑ i ∈ s, g i) ^ 2 := by
          rw [sum_add_distrib, ← sum_mul, sq]; ring
  have hterm_nn (i : ι) : 0 ≤ (d i - c) * g i ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hd i).le) (sq_nonneg _)
  have hsum0 : ∑ i ∈ s, (d i - c) * g i ^ 2 = 0 :=
    le_antisymm (by linarith [mul_nonneg hc (sq_nonneg (∑ i ∈ s, g i))])
      (sum_nonneg fun i _ => hterm_nn i)
  intro i hi
  have hi0 := (sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hsum0 i hi
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (sub_pos.mpr (hd i)).ne')

/-- The nonuniform Gram rank bound: a family of vectors in `K^κ` over a linearly ordered field with
Gram matrix diagonal `d i > c ≥ 0` and off-diagonal `c` has at most `|κ|` members. -/
theorem Fintype.card_le_of_dotProduct_eq_ite_diag [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq ι] (v : ι → κ → K) (d : ι → K) (c : K)
    (hv : ∀ i j, v i ⬝ᵥ v j = if i = j then d i else c)
    (hc : 0 ≤ c) (hd : ∀ i, c < d i) : Fintype.card ι ≤ Fintype.card κ := by
  have h := (linearIndependent_of_dotProduct_eq_ite_diag v d c hv hc hd).fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card] at h

end Cslib.ForMathlib

end
