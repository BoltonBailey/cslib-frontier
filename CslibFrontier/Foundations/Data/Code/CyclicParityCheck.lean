/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
public import CslibFrontier.Foundations.Data.Code.ParityCheck

/-!
# Parity checks for cyclic codes

Write a word in increasing coefficient order. If the check polynomial `h` has degree `k`,
the rows of `cyclicParityCheck` are the successive right shifts of its coefficients in
*decreasing* order. Multiplying by a word reads the coefficients of the product with `h`
from degree `k` through degree `n - 1`.

## Main results

* `rank_cyclicParityCheck` gives full row rank for every nonzero check polynomial.
* `parityCheckCode_cyclicParityCheck` identifies the kernel with the cyclic code.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §8.2, Proposition 8.3, p. 246][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial BerlekampMasseyBCHForney

variable {F : Type*} {n : ℕ}

/-- Row `i` places `hₖ, …, h₀` starting at column `i`, where `k = h.natDegree`.
Reversing both indices of the generator matrix preserves the row count even when
the constant coefficient of `h` vanishes. -/
noncomputable def cyclicParityCheck [Semiring F] (n : ℕ) (h : F[X]) :
    Matrix (Fin (n - h.natDegree)) (Fin n) F :=
  (cyclicGeneratorMatrix n h).submatrix Fin.revPerm Fin.revPerm

/-- An entry reads a descending coefficient, padded with zeros past the right edge. -/
theorem cyclicParityCheck_apply [Semiring F] (h : F[X]) (i : Fin (n - h.natDegree))
    (j : Fin n) : cyclicParityCheck n h i j =
      if j.val ≤ h.natDegree + i.val then h.coeff (h.natDegree + i.val - j.val) else 0 := by
  change (if i.rev.val ≤ j.rev.val then h.coeff (j.rev.val - i.rev.val) else 0) = _
  simp only [Fin.val_rev]
  rw [show n - (j.val + 1) - (n - h.natDegree - (i.val + 1)) = h.natDegree + i.val - j.val
    by omega]
  split_ifs <;> first | rfl | omega

/-- The syndrome reads the middle coefficients of the product with the check polynomial. -/
theorem syndrome_cyclicParityCheck [CommRing F] (h : F[X]) (x : Fin n → F)
    (i : Fin (n - h.natDegree)) :
    syndrome (cyclicParityCheck n h) x i = (h * wordToPolyF x).coeff (h.natDegree + i.val) := by
  rw [syndrome_eq, Matrix.mulVec, dotProduct, wordToPolyF, Finset.mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C]
  simp [cyclicParityCheck_apply, ite_mul]

/-- Reversing the rows and columns preserves the full row rank of the generator matrix. -/
theorem rank_cyclicParityCheck [CommRing F] [IsDomain F] (n : ℕ) {h : F[X]} (hh : h ≠ 0) :
    (cyclicParityCheck n h).rank = n - h.natDegree := by
  rw [cyclicParityCheck, Matrix.rank_submatrix, rank_cyclicGeneratorMatrix n h hh]

/-- Roth [Roth2006], Proposition 8.3, p. 246. For a cyclic code of positive length `n`
with generator `g`, the check polynomial `h` satisfies `g * h = X ^ n - 1`. Its degree
is the dimension `k` of the code. Over any field the displayed `(n - k) × n` matrix has
kernel exactly this code and has full row rank by `rank_cyclicParityCheck`.
Roth takes `g` monic. Scaling `g` scales the check matrix by the inverse factor and
preserves the kernel. At length zero both codes consist of the unique empty word. -/
theorem parityCheckCode_cyclicParityCheck [Field F] {g h : F[X]}
    (hgh : g * h = X ^ n - 1) :
    parityCheckCode (cyclicParityCheck n h) = cyclicCodeOfGen n g := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · exact Subsingleton.elim _ _
  have hne : g * h ≠ 0 := by simpa [hgh] using X_pow_sub_C_ne_zero hn (1 : F)
  have hg := left_ne_zero_of_mul hne
  have hh := right_ne_zero_of_mul hne
  have hd : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul hg hh, hgh]
    simpa using natDegree_X_pow_sub_C (n := n) (1 : F)
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    rw [← range_vecMulLinear_cyclicGeneratorMatrix] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [mem_parityCheckCode, ← syndrome_eq]
    funext i
    rw [syndrome_cyclicParityCheck, Matrix.vecMulLinear_apply,
      wordToPolyF_vecMul_cyclicGeneratorMatrix, mul_comm _ g, ← mul_assoc, mul_comm h g,
      hgh, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega),
      wordToPolyF_coeff, dite_eq_right (by omega), sub_zero, Pi.zero_apply]
  · have hr := finrank_parityCheckCode_add_rank (cyclicParityCheck n h)
    rw [rank_cyclicParityCheck n hh, Fintype.card_fin] at hr
    rw [finrank_cyclicCodeOfGen n g hg]
    omega

-- In the binary length-seven code with check polynomial X³ + X + 1, row one
-- distinguishes reversal from a forward shift and checks padding at both ends.
private example :
    let h : (ZMod 2)[X] := X ^ 3 + X + 1
    ∃ i : Fin (7 - h.natDegree), i.val = 1 ∧
      cyclicParityCheck 7 h i = ![0, 1, 0, 1, 1, 0, 0] := by
  intro h
  have hd : h.natDegree = 3 := by
    rw [show h = X ^ 3 + X + 1 from rfl, natDegree_add_one,
      natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  refine ⟨⟨1, by omega⟩, rfl, ?_⟩
  rw [funext_iff]
  simp only [cyclicParityCheck_apply, hd]
  simp only [h, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  decide

end Cslib.Code
