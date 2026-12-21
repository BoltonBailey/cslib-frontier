/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.WordRAM.Multiword
public import Mathlib.Algebra.Order.Field.Rat
import CslibFrontier.Tactic.LinarithCast
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharp `2 ^ r` No-Pivot M-Matrix Bareiss Elimination

This module proves the sharp `2 ^ r` intermediate magnitude and no-pivot bounds for fraction-free
Bareiss–Jordan elimination (`Cslib.LinearAlgebra.bareissElimCols`) on absorbing half-average Markov
M-matrix systems `[2I - A | b]`.

## Main definitions and results

* `IsHalfAvgAbsorbing`: `Prop`-valued structure characterizing absorbing half-average integer
  sub-transition matrices `A` (`0 ≤ A i j`, row sums `≤ 2`, no nonempty closed subset with full
  row sum `2`).
* `IsHalfAvgSystem`: `Prop`-valued structure bundling `IsHalfAvgAbsorbing A` with a nonnegative
  RHS `b` satisfying `∑ j, A i j + b i ≤ 2`.
* `halfAvgMMatrix`, `halfAvgMMatrixQ`, `halfAvgSystemTable`, `halfAvgSystemMatrix`,
  `halfAvgBareissSol`, `bareissLimbs`.
* `bareissMatrix_prefix_bounds`: stage-`k` pivot positivity, off-diagonal nonpositivity, RHS
  nonnegativity, and `2 ^ r` entry magnitude bounds (`BareissPrefixBounds`).
* `bareissElimCols_halfAvgSystemTable`: identification of `bareissElimCols` with the exact
  Bareiss prefix matrix (`BareissElimColsSpec`).
* `mmatrix_bareiss_nopivot_bound`: unified no-pivot M-matrix Bareiss theorem (`BareissNoPivotSpec`)
  giving stage-wise sign/magnitude invariants, `1 ≤ det (2I - A) ≤ 2 ^ r`, and exactness of the
  rational solution `halfAvgBareissSol A b ∈ [0, 1]^r`.
* `mmatrix_bareiss_multiword_digits`: half-word limb representation bridge to
  `Cslib.WordRAM.Multiword`.

## Implementation notes

* Multi-conjunct predicates (`IsHalfAvgAbsorbing`, `IsHalfAvgSystem`, `BareissPrefixBounds`,
  `BareissElimColsSpec`, `BareissStageBounds`, `BareissNoPivotSpec`) are expressed as `Prop`-valued
  structures with named fields rather than nested conjunctions or `let`-bound theorem statements.
* `halfAvgMMatrixQ_mulVec_apply` and `halfAvgSystemMatrix` entry lemmas serve as normal forms to
  keep matrix-vector and submatrix proofs concise across this module and its consumers.
* The stage-`k` Bareiss bounds proof is factored into explicit Cramer formulas for pivoted rows
  and Schur-complement determinant formulas for non-pivoted rows.

## References

* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986].
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009].
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset Matrix
open scoped BigOperators Matrix

/-! ## Absorbing half-average M-matrices and basic normal forms -/

/-- A square integer matrix `A` of order `r` represents an absorbing half-average Markov
sub-transition system: nonnegative entries, row sums at most `2`, and no nonempty closed subset
with full row sum `2`. -/
structure IsHalfAvgAbsorbing {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Prop where
  /-- Every entry of `A` is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ A i j
  /-- Every row sum of `A` is at most `2`. -/
  rowSum_le : ∀ i, ∑ j : Fin r, A i j ≤ 2
  /-- No nonempty subset `S` has full internal row sum `2` at every vertex of `S`. -/
  absorbing : ∀ S : Finset (Fin r), S.Nonempty → ∃ i ∈ S, ∑ j ∈ S, A i j < 2

/-- An absorbing half-average system `(A, b)` suitable for no-pivot M-matrix Bareiss elimination:
`A` is absorbing half-average, `b` is nonnegative, and each row satisfies
`∑ j, A i j + b i ≤ 2`. -/
structure IsHalfAvgSystem {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) : Prop where
  /-- The transition matrix `A` is absorbing half-average. -/
  absorbing : IsHalfAvgAbsorbing A
  /-- Every RHS entry is nonnegative. -/
  rhs_nonneg : ∀ i, 0 ≤ b i
  /-- Combined matrix row sum and RHS entry are at most `2`. -/
  rowSum_add_rhs_le : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2

/-- The integer M-matrix `2I - A` associated with an absorbing half-average system `A`. -/
@[expose] def halfAvgMMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  (2 : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) - A

/-- Rational cast of `halfAvgMMatrix A`. -/
@[expose] def halfAvgMMatrixQ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℚ :=
  (halfAvgMMatrix A).map (Int.cast : ℤ → ℚ)

/-- Row-major integer table `[2I - A | b]` of size `r × (r + 1)` passed to Bareiss–Jordan
elimination. -/
@[expose] def halfAvgSystemTable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) :
    Cslib.LinearAlgebra.IntTable :=
  Cslib.RowTable.tabulate r (r + 1) fun i j =>
    if hi : i < r then
      if hj : j < r then
        halfAvgMMatrix A ⟨i, hi⟩ ⟨j, hj⟩
      else
        b ⟨i, hi⟩
    else 0

/-- Augmented `r × (r + 1)` integer matrix `[2I - A | b]` for an absorbing half-average system. -/
@[expose] def halfAvgSystemMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) :
    Matrix (Fin r) (Fin (r + 1)) ℤ :=
  Matrix.of fun i j =>
    if hj : j.val < r then halfAvgMMatrix A i ⟨j.val, hj⟩ else b i

/-- Rational solution vector read off from the final Bareiss–Jordan state on `[2I - A | b]`. -/
@[expose] def halfAvgBareissSol {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ)
    (i : Fin r) : ℚ :=
  let st := Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r
  (st.table.entry i.val r : ℚ) / (st.pivotDet : ℚ)

/-- Number of half-word limbs of radix `2 ^ (w / 2)` needed to hold any signed integer bounded in
magnitude by `2 ^ r` (including sign/offset headroom `r + 2` bits). -/
@[expose] def bareissLimbs (r w : ℕ) : ℕ :=
  if w / 2 = 0 then r + 2 else (r + 2 + (w / 2 - 1)) / (w / 2)

/-- `bareissLimbs r w` is always at least `1`. -/
theorem bareissLimbs_pos (r w : ℕ) : 1 ≤ bareissLimbs r w := by
  unfold bareissLimbs
  split_ifs with h
  · omega
  · exact Nat.div_pos (by omega) (by omega)

/-- When the word width satisfies `2 * (r + 2) ≤ w`, a single half-word limb suffices. -/
theorem bareissLimbs_eq_one_of_le {r w : ℕ} (hw : 2 * (r + 2) ≤ w) :
    bareissLimbs r w = 1 := by
  simp only [bareissLimbs, show w / 2 ≠ 0 by omega, ↓reduceIte]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

private theorem two_pow_le_radix_pow_bareissLimbs {r w : ℕ} (hw : 2 ≤ w) :
    2 ^ (r + 2) ≤ (Cslib.WordRAM.Multiword.radix w) ^ bareissLimbs r w := by
  rw [Cslib.WordRAM.Multiword.radix, ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  simp only [bareissLimbs, show w / 2 ≠ 0 by omega, ↓reduceIte]
  have := Nat.div_add_mod (r + 2 + (w / 2 - 1)) (w / 2)
  have := Nat.mod_lt (r + 2 + (w / 2 - 1)) (show 0 < w / 2 by omega)
  omega

section HalfAvgNormalForms

variable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ)

/-- Entrywise expansion of `halfAvgMMatrix A = 2I - A`. -/
private theorem halfAvgMMatrix_apply (i j : Fin r) :
    halfAvgMMatrix A i j = (if i = j then (2 : ℤ) else 0) - A i j := by
  simp only [halfAvgMMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- Off-diagonal entry of `halfAvgMMatrix A = 2I - A` is `-A i j`. -/
theorem halfAvgMMatrix_apply_ne {i j : Fin r} (hij : i ≠ j) :
    halfAvgMMatrix A i j = -A i j := by
  rw [halfAvgMMatrix_apply, ite_eq_right hij, zero_sub]

/-- Entrywise expansion of `halfAvgMMatrixQ A`. -/
private theorem halfAvgMMatrixQ_apply (i j : Fin r) :
    halfAvgMMatrixQ A i j = (if i = j then (2 : ℚ) else 0) - (A i j : ℚ) := by
  rw [halfAvgMMatrixQ, Matrix.map_apply, halfAvgMMatrix_apply]
  split_ifs <;> push_cast <;> rfl

/-- Coordinate expansion of `halfAvgMMatrixQ A *ᵥ x`. -/
theorem halfAvgMMatrixQ_mulVec_apply (x : Fin r → ℚ) (i : Fin r) :
    (halfAvgMMatrixQ A *ᵥ x) i = 2 * x i - ∑ j : Fin r, (A i j : ℚ) * x j := by
  simp only [mulVec, dotProduct, halfAvgMMatrixQ_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp

/-- Action of `halfAvgMMatrixQ A` on the all-ones vector. -/
private theorem halfAvgMMatrixQ_mulVec_ones (i : Fin r) :
    (halfAvgMMatrixQ A *ᵥ fun _ => (1 : ℚ)) i = 2 - ∑ j : Fin r, (A i j : ℚ) := by
  rw [halfAvgMMatrixQ_mulVec_apply]
  simp

/-- Rational cast of the integer determinant of `halfAvgMMatrix A`. -/
private theorem cast_det_halfAvgMMatrix :
    ((halfAvgMMatrix A).det : ℚ) = (halfAvgMMatrixQ A).det :=
  RingHom.map_det (Int.castRingHom ℚ) (halfAvgMMatrix A)

/-- Entrywise agreement between `halfAvgSystemTable A b` and `halfAvgSystemMatrix A b`. -/
theorem halfAvgSystemTable_entry (i : Fin r) (j : Fin (r + 1)) :
    (halfAvgSystemTable A b).entry i.val j.val = halfAvgSystemMatrix A b i j := by
  rw [halfAvgSystemTable, Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt,
    dite_eq_left i.isLt]
  rfl

private theorem halfAvgSystemMatrix_apply_lt (i : Fin r) {j : Fin (r + 1)} (hj : j.val < r) :
    halfAvgSystemMatrix A b i j = halfAvgMMatrix A i ⟨j.val, hj⟩ := by
  simp [halfAvgSystemMatrix, hj]

private theorem halfAvgSystemMatrix_apply_castLE {k : ℕ} (hk : k ≤ r) (i : Fin r) (s : Fin k) :
    halfAvgSystemMatrix A b i (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)) s) =
      halfAvgMMatrix A i (Fin.castLE hk s) := by
  rw [halfAvgSystemMatrix_apply_lt A b i (Nat.lt_of_lt_of_le s.isLt hk)]
  rfl

end HalfAvgNormalForms

/-! ## M-matrix inverse positivity and determinant bounds for `IsHalfAvgAbsorbing` -/

namespace IsHalfAvgAbsorbing

section Properties

variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}

/-- Principal submatrices of an absorbing half-average matrix remain absorbing half-average. -/
private theorem submatrix_of_injective (hA : IsHalfAvgAbsorbing A) {k : ℕ} {f : Fin k → Fin r}
    (hf : Function.Injective f) :
    IsHalfAvgAbsorbing (A.submatrix f f) where
  nonneg i j := hA.nonneg (f i) (f j)
  rowSum_le i := by
    calc ∑ j : Fin k, A (f i) (f j)
        = ∑ x ∈ Finset.univ.image f, A (f i) x :=
          (Finset.sum_image fun a _ b _ hab => hf hab).symm
      _ ≤ ∑ x : Fin r, A (f i) x :=
          Finset.sum_le_univ_sum_of_nonneg fun x => hA.nonneg (f i) x
      _ ≤ 2 := hA.rowSum_le (f i)
  absorbing S hS := by
    obtain ⟨y, hy, hlt⟩ := hA.absorbing (S.image f) (hS.image f)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨i, hi, ?_⟩
    simpa only [Matrix.submatrix_apply,
      Finset.sum_image (f := fun x => A (f i) x) (fun a _ b _ hab => hf hab)] using hlt

/-- Inverse-positivity (M-matrix maximum principle): if `(2I - A) x ≥ 0` entrywise, then `x ≥ 0`. -/
theorem nonneg_of_mulVec_nonneg (hA : IsHalfAvgAbsorbing A) {x : Fin r → ℚ}
    (hx : ∀ i, 0 ≤ (halfAvgMMatrixQ A *ᵥ x) i) : ∀ i, 0 ≤ x i := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image univ x ⟨i₀, mem_univ i₀⟩
  have hm_neg : x i₁ < 0 := lt_of_le_of_lt (hi₁ i₀ (mem_univ _)) hi₀
  let S : Finset (Fin r) := univ.filter fun i => x i = x i₁
  obtain ⟨i, hiS, hsumS⟩ := hA.absorbing S ⟨i₁, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hge_row : 0 ≤ 2 * x i₁ - ∑ j : Fin r, (A i j : ℚ) * x j := by
    rw [← (mem_filter.mp hiS).2, ← halfAvgMMatrixQ_mulVec_apply]
    exact hx i
  have hA_nn : ∀ j, (0 : ℚ) ≤ (A i j : ℚ) := fun j => by exact_mod_cast hA.nonneg i j
  have hlt_2m : 2 * x i₁ < ∑ j : Fin r, (A i j : ℚ) * x j := by
    by_cases hcompl : ∃ j ∈ Sᶜ, 0 < (A i j : ℚ)
    · obtain ⟨j₀, hj₀, hpos⟩ := hcompl
      have hxj₀ : x i₁ < x j₀ := lt_of_le_of_ne (hi₁ j₀ (mem_univ _)) fun heq =>
        (mem_compl.mp hj₀) (mem_filter.mpr ⟨mem_univ _, heq.symm⟩)
      have hstrict : (∑ j : Fin r, (A i j : ℚ)) * x i₁ < ∑ j : Fin r, (A i j : ℚ) * x j := by
        rw [Finset.sum_mul]
        exact Finset.sum_lt_sum
          (fun j _ => mul_le_mul_of_nonneg_left (hi₁ j (mem_univ _)) (hA_nn j))
          ⟨j₀, mem_univ j₀, mul_lt_mul_of_pos_left hxj₀ hpos⟩
      exact (mul_le_mul_of_nonpos_right
        (by exact_mod_cast hA.rowSum_le i) hm_neg.le).trans_lt hstrict
    · push Not at hcompl
      have hsum_eq : ∑ j : Fin r, (A i j : ℚ) * x j = (∑ j ∈ S, (A i j : ℚ)) * x i₁ := by
        rw [Finset.sum_mul, ← Finset.sum_subset (subset_univ S) fun j _ hjS => by
          simp [le_antisymm (hcompl j (mem_compl.mpr hjS)) (hA_nn j)]]
        exact Finset.sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      exact hsum_eq.symm ▸ mul_lt_mul_of_neg_right (by exact_mod_cast hsumS) hm_neg
  linarith

/-- Every absorbing half-average M-matrix `2I - A` is nonsingular over `ℚ`. -/
theorem det_ne_zero_rat (hA : IsHalfAvgAbsorbing A) : (halfAvgMMatrixQ A).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hA.nonneg_of_mulVec_nonneg (x := x) fun i => by simp [hMx]
  have hneg := hA.nonneg_of_mulVec_nonneg (x := -x) fun i => by simp [Matrix.mulVec_neg, hMx]
  exact hx0 <| funext fun i => le_antisymm (neg_nonneg.mp (hneg i)) (hpos i)

/-- The inverse `(2I - A)⁻¹` has nonnegative entries over `ℚ`. -/
theorem inv_apply_nonneg (hA : IsHalfAvgAbsorbing A) (i j : Fin r) :
    0 ≤ (halfAvgMMatrixQ A)⁻¹ i j := by
  refine hA.nonneg_of_mulVec_nonneg (x := fun t => (halfAvgMMatrixQ A)⁻¹ t j) (fun k => ?_) i
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (halfAvgMMatrixQ A)
    (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat)) k) j
  have hcol : (halfAvgMMatrixQ A *ᵥ fun t => (halfAvgMMatrixQ A)⁻¹ t j) k =
      if k = j then 1 else 0 := by
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply] using hmul
  rw [hcol]
  split_ifs <;> norm_num

/-- Solutions to `(2I - A) x = y` with `0 ≤ y ≤ (2I - A) 1` lie in `[0, 1]^r`. -/
theorem inv_mulVec_mem_Icc (hA : IsHalfAvgAbsorbing A) {y : Fin r → ℚ}
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 2 - ∑ j : Fin r, (A i j : ℚ)) :
    ∀ i, 0 ≤ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) i ∧ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) i ≤ 1 := by
  have hMy : halfAvgMMatrixQ A *ᵥ ((halfAvgMMatrixQ A)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat),
      Matrix.one_mulVec]
  exact fun i =>
    ⟨hA.nonneg_of_mulVec_nonneg (fun k => by rw [hMy]; exact hy0 k) i,
     sub_nonneg.mp (hA.nonneg_of_mulVec_nonneg (x := (fun _ => 1) - (halfAvgMMatrixQ A)⁻¹ *ᵥ y)
       (fun k => by
         rw [Matrix.mulVec_sub, Pi.sub_apply, hMy, halfAvgMMatrixQ_mulVec_ones]
         linarith [hy1 k]) i)⟩

end Properties

private def finSumUnitEquiv (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last k
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv := by rintro (i | ⟨⟩) <;> simp
  right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i

private theorem det_border_halfAvg {k : ℕ} {A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ}
    (hA : IsHalfAvgAbsorbing A) :
    (halfAvgMMatrixQ A).det =
      (halfAvgMMatrixQ (A.submatrix Fin.castSucc Fin.castSucc)).det *
        ((2 - (A (Fin.last k) (Fin.last k) : ℚ)) -
          (fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ (A.submatrix Fin.castSucc Fin.castSucc))⁻¹ *ᵥ
              fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ))) := by
  let A₀ := A.submatrix Fin.castSucc Fin.castSucc
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castSucc_injective k)
  let e := finSumUnitEquiv k
  have hre : (halfAvgMMatrixQ A).submatrix e e =
      Matrix.border (halfAvgMMatrixQ A₀)
        (fun i : Fin k => -(A i.castSucc (Fin.last k) : ℚ))
        (fun j : Fin k => -(A (Fin.last k) j.castSucc : ℚ))
        (2 - (A (Fin.last k) (Fin.last k) : ℚ)) := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
      simp [e, finSumUnitEquiv, Matrix.border, halfAvgMMatrixQ_apply, A₀,
        Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
  rw [← Matrix.det_submatrix_equiv_self e, hre, Matrix.det_border hA₀.det_ne_zero_rat]
  congr 1
  change _ - (-(fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ))) ⬝ᵥ
    ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ -(fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ))) = _
  rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- Every absorbing half-average M-matrix `2I - A` satisfies `1 ≤ det (2I - A) ≤ 2 ^ r`. -/
private theorem det_pos_and_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) :
    1 ≤ (halfAvgMMatrix A).det ∧ (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ r := by
  induction r with
  | zero => simp [halfAvgMMatrix]
  | succ k ih =>
    let A₀ := A.submatrix Fin.castSucc Fin.castSucc
    have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castSucc_injective k)
    obtain ⟨hpos₀, hle₀⟩ := ih hA₀
    have hdetQ := det_border_halfAvg hA
    have hrow : ∀ i : Fin (k + 1),
        ∑ j : Fin k, (A i j.castSucc : ℚ) + (A i (Fin.last k) : ℚ) ≤ 2 := fun i => by
      have h := hA.rowSum_le i
      rw [Fin.sum_univ_castSucc] at h
      exact_mod_cast h
    have hsol := hA₀.inv_mulVec_mem_Icc (y := fun i => (A i.castSucc (Fin.last k) : ℚ))
      (fun i => by exact_mod_cast hA.nonneg i.castSucc (Fin.last k))
      (fun i => by
        dsimp only [A₀, Matrix.submatrix_apply]
        linarith [hrow i.castSucc])
    let d := (fun j : Fin k => (A (Fin.last k) j.castSucc : ℚ)) ⬝ᵥ
      ((halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun i : Fin k => (A i.castSucc (Fin.last k) : ℚ))
    have hc_nn : ∀ j : Fin k, (0 : ℚ) ≤ (A (Fin.last k) j.castSucc : ℚ) := fun j => by
      exact_mod_cast hA.nonneg (Fin.last k) j.castSucc
    have hd_nn : 0 ≤ d := Finset.sum_nonneg fun j _ => mul_nonneg (hc_nn j) (hsol j).1
    have hd_le : d ≤ ∑ j : Fin k, (A (Fin.last k) j.castSucc : ℚ) :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hc_nn j) (hsol j).2
    set s : ℚ := (2 - (A (Fin.last k) (Fin.last k) : ℚ)) - d
    have hs_pos : 0 < s := lt_of_le_of_ne (by linarith [hrow (Fin.last k)]) fun hs0 =>
      hA.det_ne_zero_rat (by rw [hdetQ, ← hs0, mul_zero])
    have hs_le : s ≤ 2 := by cast_linarith [hA.nonneg (Fin.last k) (Fin.last k)]
    rw [← cast_det_halfAvgMMatrix, ← cast_det_halfAvgMMatrix] at hdetQ
    have hdetZ_pos : (0 : ℤ) < (halfAvgMMatrix A).det := by
      exact_mod_cast (hdetQ.symm ▸ mul_pos (by exact_mod_cast hpos₀) hs_pos :
        (0 : ℚ) < ((halfAvgMMatrix A).det : ℚ))
    have hdetZ_le : (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ (k + 1) := by
      have hle₀Q : ((halfAvgMMatrix A₀).det : ℚ) ≤ ((2 : ℤ) ^ k : ℚ) := by exact_mod_cast hle₀
      have hpow : ((2 : ℤ) ^ k : ℚ) * 2 = ((2 : ℤ) ^ (k + 1) : ℚ) := by
        exact_mod_cast (pow_succ (2 : ℤ) k).symm
      exact_mod_cast (hdetQ.symm ▸
        (mul_le_mul hle₀Q hs_le hs_pos.le (by positivity)).trans_eq hpow :
        ((halfAvgMMatrix A).det : ℚ) ≤ ((2 : ℤ) ^ (k + 1) : ℚ))
    exact ⟨by omega, hdetZ_le⟩

end IsHalfAvgAbsorbing

/-! ## Stage-by-stage no-pivot Bareiss–Jordan bounds for `[2I - A | b]` -/

/-- Stage-`k` sign, pivot-positivity, and `2 ^ r` magnitude invariants for the prefix Bareiss
matrix `Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk) (Fin.castLE _)`. -/
structure BareissPrefixBounds {r k : ℕ} (hk : k ≤ r) (A : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℤ) : Prop where
  /-- Leading `k × k` pivot determinant is at least `1`. -/
  pivotDet_pos :
    1 ≤ Matrix.pivotDet (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)))
  /-- Leading `k × k` pivot determinant is at most `2 ^ k`. -/
  pivotDet_le :
    Matrix.pivotDet (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) ≤ (2 : ℤ) ^ k
  /-- Every unpivoted diagonal entry `i ≥ k` is strictly positive (`≥ 1`). -/
  diag_pos : ∀ i : Fin r, k ≤ i.val →
    1 ≤ Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)))
      i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  /-- Every off-diagonal matrix entry is nonpositive (`≤ 0`). -/
  offDiag_nonpos : ∀ i j : Fin r, i ≠ j →
    Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)))
      i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≤ 0
  /-- Every RHS entry is nonnegative. -/
  rhs_nonneg : ∀ i : Fin r,
    0 ≤ Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i (Fin.last r)
  /-- Every entry of the stage-`k` Bareiss table has magnitude at most `2 ^ r`. -/
  abs_le : ∀ (i : Fin r) (j : Fin (r + 1)),
    |Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j| ≤ (2 : ℤ) ^ r

/-- Identification of a `BareissState` with stage `k` of prefix Bareiss elimination on
`halfAvgSystemMatrix A b`. -/
structure BareissElimColsSpec {r k : ℕ} (hk : k ≤ r) (A : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ℤ) (st : Cslib.LinearAlgebra.BareissState) : Prop where
  /-- Table row count is `r`. -/
  numRows_eq : st.table.numRows = r
  /-- Table column count is `r + 1`. -/
  numCols_eq : st.table.numCols = r + 1
  /-- Pivoted rows are `0, 1, ..., k - 1` (no row swaps). -/
  pivotRows_eq : st.pivotRows = List.range k
  /-- Pivoted columns are `0, 1, ..., k - 1`. -/
  pivotCols_eq : st.pivotCols = List.range k
  /-- Running pivot determinant matches the `k × k` leading principal minor. -/
  pivotDet_eq : st.pivotDet = Matrix.pivotDet (halfAvgSystemMatrix A b)
    (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r)))
  /-- Every table cell matches the corresponding `Matrix.bareissMatrix` determinant. -/
  entry_eq : ∀ (i : Fin r) (j : Fin (r + 1)),
    st.table.entry i.val j.val = Matrix.bareissMatrix (halfAvgSystemMatrix A b)
      (Fin.castLE hk) (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j

/-- Stage-`k` invariants of `Cslib.LinearAlgebra.bareissElimCols` on an absorbing half-average
system of order `r`. -/
structure BareissStageBounds (r k : ℕ) (st : Cslib.LinearAlgebra.BareissState) : Prop where
  /-- Pivoted rows are `0, 1, ..., k - 1`. -/
  pivotRows_eq : st.pivotRows = List.range k
  /-- Pivoted columns are `0, 1, ..., k - 1`. -/
  pivotCols_eq : st.pivotCols = List.range k
  /-- Running pivot determinant is at least `1`. -/
  pivotDet_pos : 1 ≤ st.pivotDet
  /-- Running pivot determinant is at most `2 ^ k`. -/
  pivotDet_le : st.pivotDet ≤ (2 : ℤ) ^ k
  /-- Every remaining diagonal entry `i ≥ k` is at least `1`. -/
  diag_pos : ∀ i : Fin r, k ≤ i.val → 1 ≤ st.table.entry i.val i.val
  /-- Every off-diagonal matrix entry is nonpositive. -/
  offDiag_nonpos : ∀ i j : Fin r, i ≠ j → st.table.entry i.val j.val ≤ 0
  /-- Every RHS entry is nonnegative. -/
  rhs_nonneg : ∀ i : Fin r, 0 ≤ st.table.entry i.val r
  /-- Every entry of the table has absolute value at most `2 ^ r`. -/
  abs_le : ∀ (i : Fin r) (j : Fin (r + 1)), |st.table.entry i.val j.val| ≤ (2 : ℤ) ^ r

/-- Full specification of no-pivot M-matrix Bareiss–Jordan elimination on `[2I - A | b]`. -/
structure BareissNoPivotSpec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (b : Fin r → ℤ) : Prop where
  /-- Stage-wise no-pivot sign and `2 ^ r` magnitude bounds for every `k ≤ r`. -/
  stage : ∀ k, k ≤ r →
    BareissStageBounds r k (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k)
  /-- Full determinant is strictly positive (`≥ 1`). -/
  det_pos : 1 ≤ (halfAvgMMatrix A).det
  /-- Full determinant is at most `2 ^ r`. -/
  det_le : (halfAvgMMatrix A).det ≤ (2 : ℤ) ^ r
  /-- Final pivot determinant equals `det (2I - A)`. -/
  final_pivotDet_eq :
    (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r).pivotDet =
      (halfAvgMMatrix A).det
  /-- The rational vector `halfAvgBareissSol A b` solves `(2I - A) x = b`. -/
  mulVec_sol : halfAvgMMatrixQ A *ᵥ halfAvgBareissSol A b = fun i => (b i : ℚ)
  /-- Every coordinate of `halfAvgBareissSol A b` lies in `[0, 1]`. -/
  sol_mem_Icc : ∀ i : Fin r, 0 ≤ halfAvgBareissSol A b i ∧ halfAvgBareissSol A b i ≤ 1

section PrefixBareissHelpers

private theorem snoc_prefixFin {r k : ℕ} (hk : k < r) :
    Fin.snoc (Fin.castLE (Nat.le_of_lt hk)) (⟨k, hk⟩ : Fin r) =
      Fin.castLE (Nat.succ_le_of_lt hk) := by
  ext a
  exact Fin.lastCases (by simp) (fun b => by simp) a

private theorem det_snoc_border_eq {k : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin k) (Fin k) K) (col row : Fin k → K) (d : K) :
    (Matrix.of fun (i j : Fin (k + 1)) =>
      Fin.lastCases (Fin.lastCases d row j)
        (fun a => Fin.lastCases (col a) (fun b => M a b) j) i).det =
      (Matrix.border M col row d).det := by
  rw [← Matrix.det_submatrix_equiv_self (IsHalfAvgAbsorbing.finSumUnitEquiv k)]
  congr 1
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [IsHalfAvgAbsorbing.finSumUnitEquiv, Matrix.border]

private theorem cramer_updateCol_rat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ)
    (hM : M.det ≠ 0) (v : Fin k → ℚ) (a : Fin k) :
    (M.updateCol a v).det = M.det * (M⁻¹ *ᵥ v) a := by
  rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer M v
    (isUnit_iff_ne_zero.mpr hM)]
  rfl

variable {r k : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {b : Fin r → ℤ}

private theorem prefix_submatrix_eq (hk : k ≤ r) :
    (halfAvgSystemMatrix A b).submatrix (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) =
      halfAvgMMatrix (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
  ext a b'
  simp [halfAvgSystemMatrix_apply_castLE A b hk, halfAvgMMatrix_apply, Fin.ext_iff]

private theorem castLE_ne_of_ge (hk : k ≤ r) {i : Fin r} (hi : k ≤ i.val) (a : Fin k) :
    Fin.castLE hk a ≠ i := fun ha => by
  have : a.val = i.val := congrArg Fin.val ha
  omega

private theorem notMem_image_castLE (hk : k ≤ r) {j : Fin r} (hj : k ≤ j.val) :
    j ∉ Finset.univ.image (Fin.castLE hk) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun a => castLE_ne_of_ge hk hj a

private theorem bareissMatrix_prefix_pivot_eq (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    (a : Fin k) (j : Fin (r + 1)) :
    ((Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) (Fin.castLE hk a) j : ℤ) : ℚ) =
      (halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
          fun t : Fin k => (halfAvgSystemMatrix A b (Fin.castLE hk t) j : ℚ)) a := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  have hS_inj : Function.Injective S := Fin.castLE_injective hk
  rw [Matrix.bareissMatrix_pivot M hS_inj C a j]
  change (Int.castRingHom ℚ) (M.submatrix S (Function.update C a j)).det = _
  rw [RingHom.map_det (Int.castRingHom ℚ)]
  have hupd : (Int.castRingHom ℚ).mapMatrix (M.submatrix S (Function.update C a j)) =
      (halfAvgMMatrixQ (A.submatrix S S)).updateCol a (fun t : Fin k => (M (S t) j : ℚ)) := by
    ext t s
    by_cases hsa : s = a
    · subst hsa
      simp [RingHom.mapMatrix_apply, Matrix.updateCol_self]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Function.update_of_ne hsa, Matrix.updateCol_ne hsa, M, C,
        halfAvgSystemMatrix_apply_castLE A b hk, halfAvgMMatrix_apply, halfAvgMMatrixQ_apply]
      simp [S, Fin.ext_iff]
  rw [hupd, cramer_updateCol_rat _ (hA.submatrix_of_injective hS_inj).det_ne_zero_rat]

private theorem bareissMatrix_prefix_nonPivot_eq (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {i : Fin r} (hi : k ≤ i.val) (j : Fin (r + 1)) :
    ((Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j : ℤ) : ℚ) =
      (halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk))).det *
        ((halfAvgSystemMatrix A b i j : ℚ) +
          (fun s : Fin k => (A i (Fin.castLE hk s) : ℚ)) ⬝ᵥ
            ((halfAvgMMatrixQ (A.submatrix (Fin.castLE hk) (Fin.castLE hk)))⁻¹ *ᵥ
              fun t : Fin k => (halfAvgSystemMatrix A b (Fin.castLE hk t) j : ℚ))) := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  have hA₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  rw [Matrix.bareissMatrix_nonPivot M C (castLE_ne_of_ge hk hi) j]
  change (Int.castRingHom ℚ) (M.submatrix (Fin.snoc S i) (Fin.snoc C j)).det = _
  rw [RingHom.map_det (Int.castRingHom ℚ)]
  have hmat : (Int.castRingHom ℚ).mapMatrix (M.submatrix (Fin.snoc S i) (Fin.snoc C j)) =
      Matrix.of fun (p q : Fin (k + 1)) =>
        Fin.lastCases
          (Fin.lastCases (M i j : ℚ) (fun s : Fin k => -(A i (S s) : ℚ)) q)
          (fun t : Fin k =>
            Fin.lastCases (M (S t) j : ℚ)
              (fun s : Fin k => halfAvgMMatrixQ (A.submatrix S S) t s) q) p := by
    ext p q
    refine Fin.lastCases ?_ (fun t => ?_) p <;> refine Fin.lastCases ?_ (fun s => ?_) q
    · simp [RingHom.mapMatrix_apply]
    · simp [RingHom.mapMatrix_apply, M, C, S, halfAvgSystemMatrix_apply_castLE A b hk,
        halfAvgMMatrix_apply_ne A (castLE_ne_of_ge hk hi s).symm]
    · simp [RingHom.mapMatrix_apply]
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
        Fin.snoc_castSucc, Matrix.of_apply, Fin.lastCases_castSucc, M, C,
        halfAvgSystemMatrix_apply_castLE A b hk, halfAvgMMatrix_apply, halfAvgMMatrixQ_apply]
      simp [S, Fin.ext_iff]
  rw [hmat, det_snoc_border_eq, Matrix.det_border hA₀.det_ne_zero_rat]
  congr 1
  change (M i j : ℚ) - (-(fun s : Fin k => (A i (S s) : ℚ))) ⬝ᵥ _ = _
  rw [neg_dotProduct, sub_neg_eq_add]

private theorem bareissMatrix_prefix_nonPivot_diag_bounds (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {i : Fin r} (hi : k ≤ i.val) :
    1 ≤ Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ∧
      Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
        (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤
        (2 : ℤ) ^ (k + 1) := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  have hsnoc_inj : Function.Injective (Fin.snoc S i) := fun p q => by
    refine Fin.lastCases ?_ (fun a => ?_) p <;> refine Fin.lastCases ?_ (fun b' => ?_) q <;>
      intro hpq
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hpq
      exact absurd hpq.symm (castLE_ne_of_ge hk hi b')
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hpq
      exact absurd hpq (castLE_ne_of_ge hk hi a)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hpq
      exact congrArg Fin.castSucc (Fin.castLE_injective hk hpq)
  have hEq : Matrix.bareissMatrix M S C i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
      (halfAvgMMatrix (A.submatrix (Fin.snoc S i) (Fin.snoc S i))).det := by
    rw [Matrix.bareissMatrix_nonPivot M C (castLE_ne_of_ge hk hi) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩]
    congr 1
    ext p q
    refine Fin.lastCases ?_ (fun t => ?_) p <;> refine Fin.lastCases ?_ (fun s => ?_) q
    · simp [M, halfAvgSystemMatrix, i.isLt, halfAvgMMatrix_apply]
    · simp [M, C, S, halfAvgSystemMatrix_apply_castLE A b hk,
        halfAvgMMatrix_apply_ne A (castLE_ne_of_ge hk hi s).symm,
        halfAvgMMatrix_apply_ne _ (Fin.castSucc_ne_last s).symm]
    · simp [M, S, halfAvgSystemMatrix, i.isLt,
        halfAvgMMatrix_apply_ne A (castLE_ne_of_ge hk hi t),
        halfAvgMMatrix_apply_ne _ (Fin.castSucc_ne_last t)]
    · simp [M, C, S, halfAvgSystemMatrix_apply_castLE A b hk, halfAvgMMatrix_apply, Fin.ext_iff]
  rw [hEq]
  exact (hA.submatrix_of_injective hsnoc_inj).det_pos_and_le

private theorem bareissMatrix_prefix_signed_bounds (hk : k ≤ r) (hA : IsHalfAvgAbsorbing A)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {v : Fin r → ℤ} (hv0 : ∀ t, 0 ≤ v t)
    (hv2 : ∀ t, ∑ u : Fin k, A t (Fin.castLE hk u) + v t ≤ 2)
    (i : Fin r) (j : Fin (r + 1))
    (hcol : ∀ t : Fin k, halfAvgSystemMatrix A b (Fin.castLE hk t) j = s * v (Fin.castLE hk t))
    (hrow : k ≤ i.val → halfAvgSystemMatrix A b i j = s * v i) :
    0 ≤ s * Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
          (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j ∧
      s * Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
          (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j ≤ (2 : ℤ) ^ r := by
  suffices
      0 ≤ ((s * Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
            (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j : ℤ) : ℚ) ∧
        ((s * Matrix.bareissMatrix (halfAvgSystemMatrix A b) (Fin.castLE hk)
            (Fin.castLE (Nat.le_trans hk (Nat.le_succ r))) i j : ℤ) : ℚ) ≤ ((2 : ℤ) ^ r : ℚ) from
    ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  let S : Fin k → Fin r := Fin.castLE hk
  let A₀ := A.submatrix S S
  have hA₀ : IsHalfAvgAbsorbing A₀ := hA.submatrix_of_injective (Fin.castLE_injective hk)
  obtain ⟨hd_pos, hd_le⟩ := hA₀.det_pos_and_le
  have hd0 : (0 : ℚ) < (halfAvgMMatrixQ A₀).det :=
    cast_det_halfAvgMMatrix A₀ ▸ (by exact_mod_cast lt_of_lt_of_le zero_lt_one hd_pos)
  have hmul_s : ∀ q : ℚ, (s : ℚ) * ((s : ℚ) * q) = q := fun q => by
    rcases hs with rfl | rfl <;> simp
  let y : Fin k → ℚ := (halfAvgMMatrixQ A₀)⁻¹ *ᵥ fun t => (v (S t) : ℚ)
  have hy : ∀ a, 0 ≤ y a ∧ y a ≤ 1 := hA₀.inv_mulVec_mem_Icc
    (fun t => by exact_mod_cast hv0 (S t)) fun t => by
      dsimp only [A₀, Matrix.submatrix_apply]
      cast_linarith [hv2 (S t)]
  have hcolQ : (fun t : Fin k => (halfAvgSystemMatrix A b (S t) j : ℚ)) =
      (s : ℚ) • fun t => (v (S t) : ℚ) := funext fun t => by
    simpa [S] using congrArg (Int.cast : ℤ → ℚ) (hcol t)
  rw [Int.cast_mul]
  by_cases hi : i.val < k
  · rw [show i = S ⟨i.val, hi⟩ from Fin.ext rfl]
    have hEq := bareissMatrix_prefix_pivot_eq (b := b) hk hA ⟨i.val, hi⟩ j
    rw [hcolQ, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hEq
    rw [hEq, mul_left_comm (s : ℚ) (halfAvgMMatrixQ A₀).det, hmul_s]
    have hd_le_r : (halfAvgMMatrixQ A₀).det ≤ ((2 : ℤ) ^ r : ℚ) :=
      cast_det_halfAvgMMatrix A₀ ▸
        (by exact_mod_cast hd_le.trans (pow_le_pow_right₀ (by norm_num) hk))
    exact ⟨mul_nonneg hd0.le (hy ⟨i.val, hi⟩).1,
      (mul_le_of_le_one_right hd0.le (hy ⟨i.val, hi⟩).2).trans hd_le_r⟩
  · have hi' : k ≤ i.val := Nat.le_of_not_lt hi
    have hEq := bareissMatrix_prefix_nonPivot_eq (b := b) hk hA hi' j
    rw [hcolQ, hrow hi', Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Int.cast_mul, ← mul_add]
      at hEq
    rw [hEq, mul_left_comm (s : ℚ) (halfAvgMMatrixQ A₀).det, hmul_s]
    have h2dQ : (halfAvgMMatrixQ A₀).det * 2 ≤ ((2 : ℤ) ^ r : ℚ) := by
      rw [← cast_det_halfAvgMMatrix]
      exact_mod_cast (mul_le_mul_of_nonneg_right hd_le zero_le_two).trans
        ((pow_succ (2 : ℤ) k).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    have hA_nn : ∀ t, (0 : ℚ) ≤ (A i (S t) : ℚ) := fun t => by exact_mod_cast hA.nonneg i (S t)
    have hdot0 : 0 ≤ (fun t => (A i (S t) : ℚ)) ⬝ᵥ y :=
      Finset.sum_nonneg fun t _ => mul_nonneg (hA_nn t) (hy t).1
    have hdot_le : (fun t => (A i (S t) : ℚ)) ⬝ᵥ y ≤ ∑ t, (A i (S t) : ℚ) :=
      Finset.sum_le_sum fun t _ => mul_le_of_le_one_right (hA_nn t) (hy t).2
    have hv_i2 : (v i : ℚ) + (fun t => (A i (S t) : ℚ)) ⬝ᵥ y ≤ 2 := by cast_linarith [hv2 i]
    exact ⟨mul_nonneg hd0.le (add_nonneg (by exact_mod_cast hv0 i) hdot0),
      (mul_le_mul_of_nonneg_left hv_i2 hd0.le).trans h2dQ⟩

end PrefixBareissHelpers

/-- Stage-`k` Bareiss–Jordan sign, pivot-positivity, and `2 ^ r` magnitude bounds for the initial
`k`-prefix elimination of `[2I - A | b]`. -/
theorem bareissMatrix_prefix_bounds {r k : ℕ} (hk : k ≤ r)
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsHalfAvgAbsorbing A)
    {b : Fin r → ℤ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) :
    BareissPrefixBounds hk A b := by
  let M := halfAvgSystemMatrix A b
  let S : Fin k → Fin r := Fin.castLE hk
  let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk (Nat.le_succ r))
  have hS_inj : Function.Injective S := Fin.castLE_injective hk
  have hpdet_eq : Matrix.pivotDet M S C = (halfAvgMMatrix (A.submatrix S S)).det :=
    congrArg Matrix.det (prefix_submatrix_eq hk)
  obtain ⟨hd_pos, hd_le⟩ := (hA.submatrix_of_injective hS_inj).det_pos_and_le
  have hsum_img : ∀ t, ∑ s : Fin k, A t (S s) = ∑ x ∈ Finset.univ.image S, A t x :=
    fun t => (Finset.sum_image fun a _ b' _ hab => hS_inj hab).symm
  have hOff : ∀ (i j : Fin r), i ≠ j →
      -((2 : ℤ) ^ r) ≤ Matrix.bareissMatrix M S C i j.castSucc ∧
        Matrix.bareissMatrix M S C i j.castSucc ≤ 0 := fun i j hij => by
    by_cases hj : j.val < k
    · have h0 : Matrix.bareissMatrix M S C i j.castSucc = 0 := by
        rw [show j.castSucc = C ⟨j.val, hj⟩ from Fin.ext rfl]
        by_cases hi : i.val < k
        · exact (show i = S ⟨i.val, hi⟩ from Fin.ext rfl) ▸
            Matrix.bareissMatrix_pivot_col_ne M hS_inj C fun h =>
              hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        · exact Matrix.bareissMatrix_nonPivot_col M C (castLE_ne_of_ge hk (Nat.le_of_not_lt hi)) _
      exact ⟨h0.symm ▸ neg_nonpos.mpr (by positivity), h0.le⟩
    · have hj' := Nat.le_of_not_lt hj
      have hb := bareissMatrix_prefix_signed_bounds (b := b) hk hA (Or.inr rfl)
        (fun t => hA.nonneg t j) (fun t => by
          rw [hsum_img t, add_comm, ← Finset.sum_insert (notMem_image_castLE hk hj')]
          exact (Finset.sum_le_univ_sum_of_nonneg fun x => hA.nonneg t x).trans (hA.rowSum_le t))
        i j.castSucc
        (fun t => by
          simp [halfAvgSystemMatrix, j.isLt, halfAvgMMatrix_apply_ne A (castLE_ne_of_ge hk hj' t)])
        (fun _ => by simp [halfAvgSystemMatrix, j.isLt, halfAvgMMatrix_apply_ne A hij])
      exact ⟨by linarith, by linarith⟩
  have hRhs : ∀ i : Fin r, 0 ≤ Matrix.bareissMatrix M S C i (Fin.last r) ∧
      Matrix.bareissMatrix M S C i (Fin.last r) ≤ (2 : ℤ) ^ r := fun i => by
    simpa only [one_mul] using bareissMatrix_prefix_signed_bounds (b := b) hk hA (Or.inl rfl) hb0
      (fun t => (add_le_add (hsum_img t ▸
        Finset.sum_le_univ_sum_of_nonneg fun x => hA.nonneg t x) le_rfl).trans (hb1 t))
      i (Fin.last r) (fun _ => by simp [halfAvgSystemMatrix])
      (fun _ => by simp [halfAvgSystemMatrix])
  refine ⟨hpdet_eq ▸ hd_pos, hpdet_eq ▸ hd_le,
    fun i hi => (bareissMatrix_prefix_nonPivot_diag_bounds hk hA hi).1,
    fun i j hij => (hOff i j hij).2, fun i => (hRhs i).1, fun i j => ?_⟩
  by_cases hjl : j.val < r
  · by_cases hij : i = ⟨j.val, hjl⟩
    · rw [show j = i.castSucc from Fin.ext (congrArg Fin.val hij).symm]
      by_cases hi : i.val < k
      · rw [show i = S ⟨i.val, hi⟩ from Fin.ext rfl,
          show (S ⟨i.val, hi⟩).castSucc = C ⟨i.val, hi⟩ from Fin.ext rfl,
          Matrix.bareissMatrix_pivot_col_self M hS_inj C ⟨i.val, hi⟩, hpdet_eq,
          abs_of_nonneg (by omega)]
        exact hd_le.trans (pow_le_pow_right₀ (by norm_num) hk)
      · obtain ⟨h1, h2⟩ :=
          bareissMatrix_prefix_nonPivot_diag_bounds (b := b) hk hA (Nat.le_of_not_lt hi)
        exact (abs_of_nonneg (le_trans zero_le_one h1)).symm ▸
          h2.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    · exact abs_le.mpr ⟨(hOff i ⟨j.val, hjl⟩ hij).1,
        (hOff i ⟨j.val, hjl⟩ hij).2.trans (by positivity)⟩
  · rw [show j = Fin.last r from Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt hjl) j.isLt),
      abs_of_nonneg (hRhs i).1]
    exact (hRhs i).2

/-- When the first `k` rows are already pivoted and entry `(k, k)` is nonzero, `findPivotRow`
selects row `k` without pivoting. -/
theorem findPivotRow_range_eq_some {st : Cslib.LinearAlgebra.BareissState} {k : ℕ}
    (hk : k < st.table.numRows) (hrows : st.pivotRows = List.range k)
    (hnz : st.table.entry k k ≠ 0) :
    Cslib.LinearAlgebra.findPivotRow st k = some k := by
  unfold Cslib.LinearAlgebra.findPivotRow
  rw [hrows, List.find?_eq_some_iff_append]
  refine ⟨by simp [hnz], List.range k, (List.range (st.table.numRows - (k + 1))).map (· + (k + 1)),
    ?_, fun x hx => by simp [hx]⟩
  conv_lhs => rw [← show k + 1 + (st.table.numRows - (k + 1)) = st.table.numRows by omega,
    List.range_add, List.range_succ]
  simp [List.append_assoc, Nat.add_comm]

/-- Stage-by-stage identification of `bareissElimCols (halfAvgSystemTable A b) k` with the prefix
Bareiss matrix `Matrix.bareissMatrix (halfAvgSystemMatrix A b)`. -/
theorem bareissElimCols_halfAvgSystemTable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {b : Fin r → ℤ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) {k : ℕ} (hk : k ≤ r) :
    BareissElimColsSpec hk A b
      (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k) := by
  let T := halfAvgSystemTable A b
  let M := halfAvgSystemMatrix A b
  induction k with
  | zero =>
    exact
      { numRows_eq := rfl, numCols_eq := rfl, pivotRows_eq := rfl, pivotCols_eq := rfl
        pivotDet_eq := (Matrix.pivotDet_zero M _ _).symm
        entry_eq := fun i j => by
          rw [Matrix.bareissMatrix_zero]
          exact halfAvgSystemTable_entry A b i j }
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_succ_le hk
    have hih := ih hk_le
    set st := Cslib.LinearAlgebra.bareissElimCols T k
    let S : Fin k → Fin r := Fin.castLE hk_le
    let C : Fin k → Fin (r + 1) := Fin.castLE (Nat.le_trans hk_le (Nat.le_succ r))
    have hbnd := bareissMatrix_prefix_bounds hk_le hA hb0 hb1
    have hΔ : Matrix.pivotDet M S C ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hbnd.pivotDet_pos)
    have hΔ' : Matrix.bareissMatrix M S C ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩ ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (hbnd.diag_pos ⟨k, hk⟩ le_rfl))
    have hfind : Cslib.LinearAlgebra.findPivotRow st k = some k :=
      findPivotRow_range_eq_some (hih.numRows_eq.symm ▸ hk) hih.pivotRows_eq
        (hih.entry_eq ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩ ▸ hΔ')
    have hp_notMem : ∀ a : Fin k, S a ≠ ⟨k, hk⟩ := castLE_ne_of_ge hk_le le_rfl
    rw [show Cslib.LinearAlgebra.bareissElimCols T (k + 1) =
      Cslib.LinearAlgebra.bareissStep st k by
        simp [Cslib.LinearAlgebra.bareissElimCols, st, List.range_succ]]
    refine
      { numRows_eq := by simp [Cslib.LinearAlgebra.bareissStep, hfind, hih.numRows_eq]
        numCols_eq := by simp [Cslib.LinearAlgebra.bareissStep, hfind, hih.numCols_eq]
        pivotRows_eq := by
          simp [Cslib.LinearAlgebra.bareissStep, hfind, hih.pivotRows_eq, List.range_succ]
        pivotCols_eq := by
          simp [Cslib.LinearAlgebra.bareissStep, hfind, hih.pivotCols_eq, List.range_succ]
        pivotDet_eq := ?_
        entry_eq := fun i j => ?_ }
    · simp only [Cslib.LinearAlgebra.bareissStep, hfind]
      rw [hih.entry_eq ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩,
        Matrix.bareissMatrix_nonPivot M C hp_notMem ⟨k, Nat.lt_succ_of_lt hk⟩,
        ← snoc_prefixFin hk, ← snoc_prefixFin (Nat.lt_succ_of_lt hk)]
      rfl
    · simp only [Cslib.LinearAlgebra.bareissStep, hfind, hih.numRows_eq, hih.numCols_eq]
      rw [Cslib.RowTable.entry_tabulate_of_lt _ i.isLt j.isLt,
        ← snoc_prefixFin hk, ← snoc_prefixFin (Nat.lt_succ_of_lt hk)]
      by_cases hik : i.val = k
      · rw [ite_eq_left hik, show i = ⟨k, hk⟩ from Fin.ext hik, hih.entry_eq ⟨k, hk⟩ j]
        exact ((Matrix.pivotDet_mul_bareissMatrix_snoc_int M hΔ hp_notMem
          ⟨k, Nat.lt_succ_of_lt hk⟩ hΔ' ⟨k, hk⟩ j).1 rfl).symm
      · rw [ite_eq_right hik, hih.entry_eq ⟨k, hk⟩ ⟨k, Nat.lt_succ_of_lt hk⟩, hih.entry_eq i j,
          hih.entry_eq i ⟨k, Nat.lt_succ_of_lt hk⟩, hih.entry_eq ⟨k, hk⟩ j, hih.pivotDet_eq]
        exact Matrix.bareissStep_ediv_eq_int M hΔ hp_notMem ⟨k, Nat.lt_succ_of_lt hk⟩ hΔ'
          (fun h => hik (congrArg Fin.val h)) j

/-- **Sharp `2 ^ r` no-pivot M-matrix Bareiss theorem**: for every absorbing `r × r` half-average
Markov matrix `A` and valid RHS `b`, fraction-free Bareiss–Jordan elimination
(`Cslib.LinearAlgebra.bareissElimCols`) on `[2I - A | b]` requires zero row pivoting, preserves
M-matrix off-diagonal signs, satisfies `1 ≤ det (2I - A) ≤ 2 ^ r`, keeps every entry at every
stage `k ≤ r` bounded in absolute value by `2 ^ r`, and returns the exact unique solution
`halfAvgBareissSol A b ∈ [0, 1]^r` of `(2I - A) x = b`. -/
theorem mmatrix_bareiss_nopivot_bound {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsHalfAvgAbsorbing A) {b : Fin r → ℤ}
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2) :
    BareissNoPivotSpec A b := by
  have hspec_r := bareissElimCols_halfAvgSystemTable hA hb0 hb1 le_rfl
  have hpdet_final :
      (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r).pivotDet =
        (halfAvgMMatrix A).det :=
    hspec_r.pivotDet_eq.trans <| congrArg Matrix.det <|
      Matrix.ext fun i j => by simp [halfAvgSystemMatrix, j.isLt]
  have hx_eq : halfAvgBareissSol A b = (halfAvgMMatrixQ A)⁻¹ *ᵥ (fun i => (b i : ℚ)) :=
    funext fun i => by
      have hB :
          ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r).table.entry
            i.val r : ℚ) =
            (halfAvgMMatrixQ A).det * ((halfAvgMMatrixQ A)⁻¹ *ᵥ fun t => (b t : ℚ)) i := by
        rw [show (Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) r).table.entry
            i.val r = _ from by simpa only [Fin.val_last] using hspec_r.entry_eq i (Fin.last r)]
        simpa [halfAvgSystemMatrix] using
          bareissMatrix_prefix_pivot_eq (b := b) (le_refl r) hA i (Fin.last r)
      dsimp only [halfAvgBareissSol]
      rw [hB, hpdet_final, cast_det_halfAvgMMatrix, mul_div_cancel_left₀ _ hA.det_ne_zero_rat]
  obtain ⟨hd1, hd2⟩ := hA.det_pos_and_le
  refine
    { stage := fun k hk =>
        let hspec := bareissElimCols_halfAvgSystemTable hA hb0 hb1 hk
        let hbnd := bareissMatrix_prefix_bounds hk hA hb0 hb1
        { pivotRows_eq := hspec.pivotRows_eq
          pivotCols_eq := hspec.pivotCols_eq
          pivotDet_pos := hspec.pivotDet_eq ▸ hbnd.pivotDet_pos
          pivotDet_le := hspec.pivotDet_eq ▸ hbnd.pivotDet_le
          diag_pos := fun i hi =>
            hspec.entry_eq i ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ▸ hbnd.diag_pos i hi
          offDiag_nonpos := fun i j hij =>
            hspec.entry_eq i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ▸ hbnd.offDiag_nonpos i j hij
          rhs_nonneg := fun i => by
            simpa only [Fin.val_last] using hspec.entry_eq i (Fin.last r) ▸ hbnd.rhs_nonneg i
          abs_le := fun i j => hspec.entry_eq i j ▸ hbnd.abs_le i j }
      det_pos := hd1
      det_le := hd2
      final_pivotDet_eq := hpdet_final
      mulVec_sol := by
        rw [hx_eq, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero_rat), Matrix.one_mulVec]
      sol_mem_Icc := hx_eq ▸ hA.inv_mulVec_mem_Icc
        (fun i => by exact_mod_cast hb0 i) fun i => by cast_linarith [hb1 i] }

/-- **Multiword limb representation bridge**: at any word width `w ≥ 2`, every intermediate integer
entry produced by Bareiss–Jordan elimination on an absorbing half-average system `[2I - A | b]`
has magnitude representable in `bareissLimbs r w` half-word digits of radix
`Cslib.WordRAM.Multiword.radix w`. -/
theorem mmatrix_bareiss_multiword_digits {r w : ℕ} (hw : 2 ≤ w)
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : IsHalfAvgAbsorbing A)
    {b : Fin r → ℤ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, ∑ j : Fin r, A i j + b i ≤ 2)
    (k : ℕ) (hk : k ≤ r) (i : Fin r) (j : Fin (r + 1)) :
    ∃ digits : Fin (bareissLimbs r w) → ℕ,
      (∀ t, digits t < Cslib.WordRAM.Multiword.radix w) ∧
      Nat.ofDigits (Cslib.WordRAM.Multiword.radix w) (List.ofFn digits) =
        ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k).table.entry
          i.val j.val).natAbs := by
  have hle := ((mmatrix_bareiss_nopivot_bound hA hb0 hb1).stage k hk).abs_le i j
  have hnat : ((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k).table.entry
      i.val j.val).natAbs ≤ 2 ^ r := by
    exact_mod_cast (by simpa [Int.natCast_natAbs] using hle :
      (((Cslib.LinearAlgebra.bareissElimCols (halfAvgSystemTable A b) k).table.entry
        i.val j.val).natAbs : ℤ) ≤ ((2 ^ r : ℕ) : ℤ))
  exact Nat.exists_ofDigits_ofFn <| lt_of_le_of_lt hnat <| lt_of_lt_of_le
    (Nat.pow_lt_pow_right (by decide) (by omega : r < r + 2))
    (two_pow_le_radix_pow_bareissLimbs hw)

end Cslib.Algorithms.WordRAM.StochasticGame
