/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRankUpper

/-!
# Set-multilinear formulas, unbounded fan-in `SPFormula`, and relative rank

Covers `SPFormula` product-depths/node counts/set-multilinearity (positive and negative `x₀ * x₀`),
`relRank` on the inner product and tight imbalance (`1 / √2`), and LST Claims 16–17 upper bounds.
-/

namespace CslibFrontierTests.ArithmeticRelativeRank

open Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Two blocks of `n` variables -/

/-- The inner product `∑ i, x_i y_i`, with `x_i = (0, i)` and `y_i = (1, i)`. -/
private noncomputable def innerProduct (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin 2 × Fin n) K :=
  ∑ i, X (0, i) * X (1, i)

/-- The choice of the `k`-th variable in block `b`. -/
private def pick {n : ℕ} (b : Fin 2) (k : Fin n) :
    BlockChoice (Prod.fst : Fin 2 × Fin n → Fin 2) {b} :=
  fun i => ⟨(i, k), rfl⟩

private theorem blockMonomial_pick {n : ℕ} (b : Fin 2) (k : Fin n) :
    blockMonomial Prod.fst {b} (pick b k) = Finsupp.single (b, k) 1 := by
  classical
  ext v
  rw [blockMonomial_apply, Finsupp.single_apply]
  by_cases hv : v.1 = b
  · obtain ⟨v₁, v₂⟩ := v
    simp only at hv
    subst hv
    simp [pick, eq_comm]
  · simp only [Finset.mem_singleton, hv, dite_false]
    exact (ite_eq_right fun h => hv (by rw [h])).symm

private theorem card_block (n : ℕ) (b : Fin 2) :
    Fintype.card {x : Fin 2 × Fin n // x.1 = b} = n :=
  (Fintype.card_congr
    { toFun := fun x => x.val.2
      invFun := fun k => ⟨(b, k), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext x.property.symm rfl)
      right_inv := fun _ => rfl }).trans (Fintype.card_fin n)

private theorem card_blockChoice_singleton (n : ℕ) (b : Fin 2) :
    Fintype.card (BlockChoice (Prod.fst : Fin 2 × Fin n → Fin 2) {b}) = n := by
  rw [card_blockChoice, Finset.prod_singleton, card_block]

private theorem coeff_innerProduct {K : Type*} [CommSemiring K] {n : ℕ} (i j : Fin n) :
    (innerProduct K n).coeff (Finsupp.single (0, i) 1 + Finsupp.single (1, j) 1) =
      if i = j then 1 else 0 := by
  classical
  simp only [innerProduct, coeff_sum, X, monomial_mul_monomial, one_mul, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp [Finsupp.single_left_inj, eq_comm]
  · intro k _ hk
    simp [Finsupp.single_add_single_eq_single_add_single, Ne.symm hk]
  · simp

/-- The relative-rank matrix of the inner product contains the identity matrix. -/
private theorem relMatrix_innerProduct_submatrix {K : Type*} [Field K] (n : ℕ) :
    (relMatrix Prod.fst {0} {1} (innerProduct K n)).submatrix (pick 0) (pick 1) = 1 := by
  ext i j
  rw [Matrix.submatrix_apply, relMatrix_apply, blockMonomial_pick, blockMonomial_pick,
    coeff_innerProduct, Matrix.one_apply]

/-- **Full rank**: the inner product has relative rank `1`. -/
theorem relRank_innerProduct {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) :
    relRank Prod.fst {0} {1} (innerProduct K n) = 1 := by
  have hrank : (relMatrix Prod.fst {0} {1} (innerProduct K n)).rank = n := by
    refine le_antisymm ?_ ?_
    · exact (Matrix.rank_le_card_height _).trans (card_blockChoice_singleton n 0).le
    · calc n = (1 : Matrix (Fin n) (Fin n) K).rank := by simp
        _ ≤ _ := by
          rw [← relMatrix_innerProduct_submatrix]
          exact Matrix.rank_submatrix_le_of_finite_width _ _ _
  rw [relRank, hrank, card_blockChoice_singleton, card_blockChoice_singleton, Nat.cast_mul,
    Real.sqrt_mul_self (Nat.cast_nonneg n), div_self (by exact_mod_cast hn.ne')]

/-- The inner product is set-multilinear on both blocks. -/
example {K : Type*} [CommSemiring K] (n : ℕ) :
    IsSetMultilinear Prod.fst {0, 1} (innerProduct K n) := by
  refine Finset.sum_induction _ _ (fun f g => IsSetMultilinear.add) IsSetMultilinear.zero ?_
  intro i _
  exact (isSetMultilinear_X Prod.fst (0, i)).mul (isSetMultilinear_X Prod.fst (1, i))
    (by simp)

/-- A square is not set-multilinear: its variable has exponent two. -/
example (v : Fin 2 × Fin 3) : ¬ IsSetMultilinear Prod.fst {v.1} (X v * X v : MvPolynomial _ ℚ) := by
  classical
  intro h
  obtain ⟨x, hx⟩ := h (Finsupp.single v 2) (by simp [X, coeff_monomial, ← Finsupp.single_add])
  have hv := congrArg (· v) hx
  simp only [blockMonomial_apply, Finsupp.single_eq_same] at hv
  split_ifs at hv
  omega

private theorem card_blockChoice_empty (n : ℕ) :
    Fintype.card (BlockChoice (Prod.fst : Fin 2 × Fin n → Fin 2) ∅) = 1 := by
  rw [card_blockChoice, Finset.prod_empty]

/-- **Multiplicativity** with imbalance gives an evaluated bound: each factor of a term `x_i y_i`
of the inner product lives on one block, so its relative rank is at most `√(1 / n)` by imbalance,
and the term has relative rank at most `1 / n`. -/
example {K : Type*} [Field K] {n : ℕ} (i : Fin n) :
    relRank Prod.fst {0} {1} (X (0, i) * X (1, i) : MvPolynomial (Fin 2 × Fin n) K) ≤ 1 / n := by
  have h := relRank_mul_le (blk := (Prod.fst : Fin 2 × Fin n → Fin 2)) (A := {0}) (B := {1})
    (S := {0}) (T := {1}) (isSetMultilinear_X (K := K) Prod.fst (0, i))
    (isSetMultilinear_X (K := K) Prod.fst (1, i)) (by decide) (by decide) (by decide)
  have e₀ : ({0} ∩ {0} : Finset (Fin 2)) = {0} := by decide
  have e₁ : ({1} ∩ {0} : Finset (Fin 2)) = ∅ := by decide
  have e₂ : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
  have e₃ : ({1} ∩ {1} : Finset (Fin 2)) = {1} := by decide
  rw [e₀, e₁, e₂, e₃] at h
  have h₁ := relRank_le_sqrt_cols_div_rows Prod.fst {0} ∅
    (X (0, i) : MvPolynomial (Fin 2 × Fin n) K)
  have h₂ := relRank_le_sqrt_rows_div_cols Prod.fst ∅ {1}
    (X (1, i) : MvPolynomial (Fin 2 × Fin n) K)
  rw [card_blockChoice_singleton, card_blockChoice_empty, Nat.cast_one] at h₁ h₂
  calc _ ≤ _ := h
    _ ≤ √(1 / (n : ℝ)) * √(1 / (n : ℝ)) :=
      mul_le_mul h₁ h₂ (relRank_nonneg _ _ _ _) (Real.sqrt_nonneg _)
    _ = 1 / n := Real.mul_self_sqrt (by positivity)

/-- **Multiplicativity for finite products**: `x_k y_k`, as a product over the two blocks, has
relative rank at most the product of the relative ranks of its factors on their blocks. -/
example {K : Type*} [Field K] {n : ℕ} (k : Fin n) :
    relRank Prod.fst {0} {1} (∏ b : Fin 2, X (b, k) : MvPolynomial (Fin 2 × Fin n) K) ≤
      ∏ b : Fin 2, relRank Prod.fst ({0} ∩ {b}) ({1} ∩ {b})
        (X (b, k) : MvPolynomial (Fin 2 × Fin n) K) :=
  relRank_prod_le Finset.univ (T := fun b => {b})
    (fun _ _ _ _ hbc => Finset.disjoint_singleton.2 hbc)
    (fun b _ => isSetMultilinear_X Prod.fst (b, k)) (by decide) (by decide)

/-- **Subadditivity**: the full-rank inner product of length two is the sum of its two terms. -/
example {K : Type*} [Field K] :
    (1 : ℝ) ≤ relRank Prod.fst {0} {1} (X (0, 0) * X (1, 0) : MvPolynomial (Fin 2 × Fin 2) K) +
      relRank Prod.fst {0} {1} (X (0, 1) * X (1, 1) : MvPolynomial (Fin 2 × Fin 2) K) := by
  rw [← relRank_innerProduct (K := K) (by decide : 0 < 2)]
  refine (le_of_eq ?_).trans (relRank_add_le _ _ _ _ _)
  simp [innerProduct, Fin.sum_univ_two]

/-- Scaling by a nonzero constant keeps full rank. -/
example {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {c : K} (hc : c ≠ 0) :
    relRank Prod.fst {0} {1} (c • innerProduct K n) = 1 := by
  rw [relRank_smul _ _ _ hc, relRank_innerProduct hn]

/-! ### Tight imbalance: one row variable and two column variables -/

/-- Block `0` holds variable `0`; block `1` holds variables `1` and `2`. -/
private def blk3 : Fin 3 → Fin 2 := ![0, 1, 1]

/-- **Tight imbalance**: `x y` has a nonzero `1 × 2` matrix, so its relative rank `1 / √2` equals
the imbalance bound `√(rows / columns)`. -/
example : relRank blk3 {0} {1} (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) =
    √((Fintype.card (BlockChoice blk3 {0}) : ℝ) / Fintype.card (BlockChoice blk3 {1})) := by
  have hrows : Fintype.card (BlockChoice blk3 {0}) = 1 := by
    rw [card_blockChoice]
    decide
  have hcols : Fintype.card (BlockChoice blk3 {1}) = 2 := by
    rw [card_blockChoice]
    decide
  let r : BlockChoice blk3 {0} := fun i => ⟨0, by
    obtain ⟨i, hi⟩ := i
    obtain rfl := Finset.mem_singleton.mp hi
    rfl⟩
  let c : BlockChoice blk3 {1} := fun i => ⟨1, by
    obtain ⟨i, hi⟩ := i
    obtain rfl := Finset.mem_singleton.mp hi
    rfl⟩
  have hentry : relMatrix blk3 {0} {1} (X 0 * X 1 : MvPolynomial (Fin 3) ℚ) r c = 1 := by
    classical
    have hr : blockMonomial blk3 {0} r = Finsupp.single 0 1 := by
      ext v
      rw [blockMonomial_apply, Finsupp.single_apply]
      fin_cases v <;> simp [blk3, r]
    have hc : blockMonomial blk3 {1} c = Finsupp.single 1 1 := by
      ext v
      rw [blockMonomial_apply, Finsupp.single_apply]
      fin_cases v <;> simp [blk3, c]
    rw [relMatrix_apply, hr, hc]
    simp [X, coeff_monomial]
  have hrank : (relMatrix blk3 {0} {1} (X 0 * X 1 : MvPolynomial (Fin 3) ℚ)).rank = 1 := by
    refine le_antisymm ((Matrix.rank_le_card_height _).trans hrows.le) ?_
    have hsub : (relMatrix blk3 {0} {1} (X 0 * X 1 : MvPolynomial (Fin 3) ℚ)).submatrix
        (fun _ : Fin 1 => r) (fun _ : Fin 1 => c) = 1 := by
      ext i j
      rw [Matrix.submatrix_apply, hentry, Subsingleton.elim i j, Matrix.one_apply_eq]
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) ℚ).rank := by simp
      _ ≤ _ := by
        rw [← hsub]
        exact Matrix.rank_submatrix_le_of_finite_width _ _ _
  rw [relRank, hrank, hrows, hcols]
  norm_num [Real.sqrt_div', Real.sqrt_one]

section SigmaPiAndSetMultilinear

open Cslib.Circuits

private noncomputable def fSP : SPFormula ℚ 3 :=
  .mul ![.input 0, .add ![2, 3] ![.input 1, .input 2]]

private noncomputable def gSP : SPFormula ℚ 3 :=
  .mul ![.add ![1, 1] ![.mul ![.input 0, .input 1], .input 2], .const 5]

private noncomputable def sqSP : SPFormula ℚ 1 :=
  .mul ![.input 0, .input 0]

private noncomputable def sum4 : SPFormula ℚ 4 :=
  .add ![1, 1, 1, 1] ![.input 0, .input 1, .input 2, .input 3]

example : fSP.productDepth = 1 ∧ gSP.productDepth = 2 ∧ sum4.productDepth = 0 := by
  simp [fSP, gSP, sum4, Fin.univ_succ]

example : fSP.nodeCount = 5 ∧ gSP.nodeCount = 7 ∧ sum4.nodeCount = 5 := by
  simp [fSP, gSP, sum4, Fin.sum_univ_succ]

example : fSP.polynomial = X 0 * (C 2 * X 1 + C 3 * X 2) ∧
    gSP.polynomial = (X 0 * X 1 + X 2) * C 5 ∧
    sum4.polynomial = X 0 + X 1 + X 2 + X 3 := by
  simp [fSP, gSP, sum4, Fin.sum_univ_succ, Fin.prod_univ_succ, add_assoc]

example : fSP.eval (sigmaPiInterpretation ℚ) ![1, 2, 3] = 13 := by
  rw [← SPFormula.eval_polynomial]
  norm_num [fSP, Fin.sum_univ_succ, Fin.prod_univ_succ]

private theorem fSP_isSetMultilinear : fSP.IsSetMultilinear blk3 Finset.univ := by
  rw [fSP, SPFormula.isSetMultilinear_mul_iff]
  refine ⟨![{0}, {1}], ?_, fun j => ?_, by decide⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  fin_cases j
  · exact .input 0
  · refine SPFormula.isSetMultilinear_add_iff.2 fun k => ?_
    fin_cases k
    · exact .input 1
    · exact .input 2

example : fSP.polynomial.IsHomogeneous 2 := by
  simpa using fSP_isSetMultilinear.isHomogeneous

/-- The square `x₀ * x₀` is not set-multilinear on any set of blocks. -/
example (S : Finset (Fin 1)) : ¬ sqSP.IsSetMultilinear (fun _ => 0) S := by
  rw [sqSP, SPFormula.isSetMultilinear_mul_iff]
  rintro ⟨T, hT, hF, -⟩
  have h₀ := SPFormula.isSetMultilinear_input_iff.1 (hF 0)
  have h₁ := SPFormula.isSetMultilinear_input_iff.1 (hF 1)
  have := hT (show (0 : Fin 2) ≠ 1 by decide)
  simp_all [Function.onFun]

/-- `x₀ x₂ - x₁ x₂` is set-multilinear for the blocks `{x₀, x₁}` and `{x₂}`. -/
private noncomputable def fDiff : SPFormula ℚ 3 :=
  .add ![1, -1] ![.mul ![.input 0, .input 2], .mul ![.input 1, .input 2]]

private def blkDiff : Fin 3 → Fin 2 := ![0, 0, 1]

private theorem fDiff_isSetMultilinear : fDiff.IsSetMultilinear blkDiff Finset.univ := by
  refine SPFormula.isSetMultilinear_add_iff.2 fun j => ?_
  fin_cases j
  · refine SPFormula.isSetMultilinear_mul_iff.2 ⟨![{0}, {1}], ?_, fun k => ?_, by decide⟩
    · intro i k hik
      fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | decide
    fin_cases k
    · exact .input 0
    · exact .input 2
  · refine SPFormula.isSetMultilinear_mul_iff.2 ⟨![{0}, {1}], ?_, fun k => ?_, by decide⟩
    · intro i k hik
      fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | decide
    fin_cases k
    · exact .input 1
    · exact .input 2

example : (X 0 * X 2 - X 1 * X 2 : MvPolynomial (Fin 3) ℚ).IsSetMultilinear blkDiff
    Finset.univ := by
  have h := fDiff_isSetMultilinear.isSetMultilinear_polynomial
  simpa [fDiff, Fin.sum_univ_succ, Fin.prod_univ_succ, sub_eq_add_neg] using h

example : (∏ i : Fin 3, X i : MvPolynomial (Fin 3) ℚ).IsSetMultilinear id Finset.univ := by
  have h := MvPolynomial.IsSetMultilinear.prod (blk := id) (K := ℚ) Finset.univ
    (f := fun i : Fin 3 => X i) (T := fun i => {i})
    (fun i _ j _ hij => Finset.disjoint_singleton.2 hij)
    fun i _ => isSetMultilinear_X id i
  rwa [Finset.biUnion_singleton_eq_self] at h

end SigmaPiAndSetMultilinear

section RelativeRankUpper

open Cslib.Circuits

/-- Claim 17 fails at `a = b = 0`, which its statement excludes. -/
example : ¬ (1 / (4 * |((0 : ℤ) : ℝ) / √2| + 2) ≤ |((0 : ℤ) : ℝ) / √2 - ((0 : ℤ) : ℝ)|) := by
  norm_num

private theorem floor_ten_div_sqrt_two : ⌊(10 : ℝ) / √2⌋ = 7 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h0 := Real.sqrt_nonneg 2
  have hpos : 0 < √2 := by positivity
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hpos]
    push_cast
    nlinarith
  · rw [div_lt_iff₀ hpos]
    push_cast
    nlinarith

private def blk7 : Fin 128 → Fin 1 := fun _ => 0
private def w7 : Fin 1 → ℤ := fun _ => 7

private theorem hblk7 (i : Fin 1) :
    Fintype.card {x : Fin 128 // blk7 x = i} = 2 ^ (w7 i).natAbs := by
  rw [Fintype.card_subtype, Subsingleton.elim i 0]
  simp [blk7, w7]

private theorem hw7 (i : Fin 1) : w7 i = ⌊((10 : ℕ) : ℝ) / √2⌋ ∨ w7 i = -((10 : ℕ) : ℤ) := by
  left
  rw [Nat.cast_ofNat, floor_ten_div_sqrt_two]
  rfl

/-- **LST Claim 16** for the variable `x₀`, a set-multilinear formula of one node on block `0`. -/
example : relRank blk7 (wordPos w7 ∩ {0}) (wordNeg w7 ∩ {0})
    (X 0 : MvPolynomial (Fin 128) ℚ) ≤ 2 ^ (-(1 / 2 : ℝ)) := by
  have h := SPFormula.IsSetMultilinear.relRank_polynomial_le (K := ℚ) (k := 10) hblk7
    (by norm_num) hw7 le_rfl (SPFormula.IsSetMultilinear.input 0) (Nat.zero_le 1)
  refine h.trans_eq ?_
  rw [Formula.nodeCount_input, Finset.card_singleton]
  norm_num

/-- The formula `0` on two blocks computes `0` via Claim 16's base case. -/
example : (SPFormula.zero : SPFormula ℚ 2).polynomial = 0 :=
  SPFormula.isSetMultilinear_zero (blk := fun i : Fin 2 => i) Finset.univ
    |>.card_le_one_or_polynomial_eq_zero SPFormula.productDepth_zero
    |>.resolve_left (by decide)

end RelativeRankUpper

end CslibFrontierTests.ArithmeticRelativeRank
