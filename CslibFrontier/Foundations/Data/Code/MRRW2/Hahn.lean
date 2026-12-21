/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.ThreeTermOrthogonal
import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Hahn polynomials, three-term recurrence, and Christoffel–Darboux identity

Develops the Johnson-scheme Hahn polynomials `hahnQNorm` and `hahnQ` for `J(n, w)`
[Delsarte1973] [McElieceRodemichRumseyWelch1977]: the Johnson adjacency difference operator
`johnsonDiffOp` and its eigenvalues `johnsonEigenval`, discrete orthogonality against the sphere
cardinalities `hahnWeight`, the three-term recurrence (`hahnA`, `hahnB`, `hahnC`), squared norms
`sum_hahnWeight_mul_hahnQNorm_sq`, the `DiscreteThreeTermFamily` bundle `hahnFamily`, and the
Christoffel–Darboux identity `hahn_christoffel_darboux`.

## Main definitions

* `Cslib.Code.johnsonEigenval`, `Cslib.Code.johnsonDiffOp`: Johnson-scheme adjacency difference
  operator and eigenvalues.
* `Cslib.Code.hahnWeight`, `Cslib.Code.hahnMult`: sphere cardinalities and eigenspace
  multiplicities.
* `Cslib.Code.hahnQNorm`, `Cslib.Code.hahnQ`: normalized and unnormalized Hahn polynomials.
* `Cslib.Code.hahnA`, `Cslib.Code.hahnB`, `Cslib.Code.hahnC`: three-term recurrence coefficients.
* `Cslib.Code.hahnFamily`: bundled `Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily`.

## Main results

* `Cslib.Code.sum_hahnWeight_mul_hahnQNorm_ne`,
  `Cslib.Code.sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero`: discrete orthogonality.
* `Cslib.Code.sum_hahnWeight_mul_hahnQNorm_sq`: discrete squared norm identity.
* `Cslib.Code.hahn_christoffel_darboux`: Christoffel–Darboux identity.

## References

* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte--MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
-/

public section

namespace Cslib.Code

open Finset Polynomial

/-! ### Falling-factorial basis and the Johnson difference operator -/

section JohnsonDifferenceOperator

/-- The Johnson-scheme adjacency difference operator on `ℝ[X]`:
`L(p)(X) = X² p(X - 1) + X(n - 2X) p(X) + (w - X)(n - w - X) p(X + 1)`. -/
noncomputable def johnsonDiffOp (n w : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  X ^ 2 * p.comp (X - 1) + X * (C (n : ℝ) - 2 * X) * p +
    (C (w : ℝ) - X) * (C ((n - w : ℕ) : ℝ) - X) * p.comp (X + 1)

/-- Pointwise evaluation of `johnsonDiffOp n w p` at a real argument `x` when `w ≤ n`. -/
theorem johnsonDiffOp_eval {n w : ℕ} (hw : w ≤ n) (p : Polynomial ℝ) (x : ℝ) :
    (johnsonDiffOp n w p).eval x =
      x ^ 2 * p.eval (x - 1) + x * ((n : ℝ) - 2 * x) * p.eval x +
        ((w : ℝ) - x) * ((n : ℝ) - (w : ℝ) - x) * p.eval (x + 1) := by
  simp [johnsonDiffOp, Nat.cast_sub hw]

private theorem johnsonDiffOp_C_mul (n w : ℕ) (c : ℝ) (p : Polynomial ℝ) :
    johnsonDiffOp n w (C c * p) = C c * johnsonDiffOp n w p := by
  simp only [johnsonDiffOp, mul_comp, C_comp]; ring

/-- The Johnson eigenvalue `λ_k(n, w) = (w - k)(n - w - k) - k`. -/
@[expose] noncomputable def johnsonEigenval (n w k : ℕ) : ℝ :=
  ((w : ℝ) - (k : ℝ)) * (((n : ℝ) - (w : ℝ)) - (k : ℝ)) - (k : ℝ)

/-- Distinct indices `k, ℓ` with `k + ℓ ≤ n` have distinct Johnson eigenvalues. -/
theorem johnsonEigenval_sub_ne_zero {n w k ℓ : ℕ} (hkℓ : k + ℓ ≤ n) (hne : k ≠ ℓ) :
    johnsonEigenval n w k - johnsonEigenval n w ℓ ≠ 0 := by
  rw [show johnsonEigenval n w k - johnsonEigenval n w ℓ =
    ((ℓ : ℝ) - k) * ((n : ℝ) + 1 - k - ℓ) by simp only [johnsonEigenval]; ring]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm)) (by cast_linarith)

private theorem johnsonDiffOp_binomPoly (n w j : ℕ) (hw : w ≤ n) :
    johnsonDiffOp n w (binomPoly ℝ j) =
      C (johnsonEigenval n w j) * binomPoly ℝ j +
        if j = 0 then 0 else
          C (((w : ℝ) - ((j - 1 : ℕ) : ℝ)) * (((n : ℝ) - (w : ℝ)) - ((j - 1 : ℕ) : ℝ))) *
            binomPoly ℝ (j - 1) := by
  rcases j with _ | j
  · simp only [binomPoly_zero, johnsonDiffOp, one_comp, mul_one, johnsonEigenval,
      Nat.cast_zero, sub_zero, ↓reduceIte, add_zero, Nat.cast_sub hw, C_sub, C_mul]; ring
  · have h1 := X_mul_binomPoly_comp_sub_one (K := ℝ) (j + 1)
    have h2 := X_mul_binomPoly (K := ℝ) (j + 1)
    have h3 := X_mul_binomPoly (K := ℝ) j
    have h4 := binomPoly_comp_add_one (K := ℝ) j
    simp only [johnsonDiffOp, johnsonEigenval, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, add_tsub_cancel_right, Nat.cast_sub hw]
    push_cast at h1 h2 h3 ⊢
    simp only [C_add, C_sub, C_mul, C_1] at h1 h2 h3 ⊢
    linear_combination X * h1 - X * h2 + (X - C (n : ℝ) + C (j : ℝ)) * h3 +
      (C (w : ℝ) - X) * (C (n : ℝ) - C (w : ℝ) - X) * h4

end JohnsonDifferenceOperator

/-! ### Hahn polynomials, orthogonality, three-term recurrence, and Christoffel–Darboux -/

section HahnPolynomials

/-- The sphere cardinality `v_i(n, w) = C(w, i) · C(n - w, i)` at Johnson distance `i`. -/
@[expose] noncomputable def hahnWeight (n w i : ℕ) : ℝ :=
  (w.choose i : ℝ) * ((n - w).choose i : ℝ)

/-- At distance `0`, the sphere cardinality is `1`. -/
@[simp]
theorem hahnWeight_zero (n w : ℕ) : hahnWeight n w 0 = 1 := by
  simp [hahnWeight]

/-- Sphere cardinalities `hahnWeight n w i` are always nonnegative. -/
theorem hahnWeight_nonneg (n w i : ℕ) : 0 ≤ hahnWeight n w i :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

scoped grind_pattern hahnWeight_nonneg => hahnWeight n w i

/-- Sphere cardinalities `hahnWeight n w i` are strictly positive for `i ≤ w` and `i ≤ n - w`. -/
theorem hahnWeight_pos {n w i : ℕ} (hi : i ≤ w) (hi' : i ≤ n - w) : 0 < hahnWeight n w i :=
  mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) (Nat.cast_pos.mpr (Nat.choose_pos hi'))

scoped grind_pattern hahnWeight_pos => hahnWeight n w i

/-- The Johnson-scheme eigenspace multiplicity `μ_k(n) = C(n, k) - C(n, k - 1)`. -/
@[expose] noncomputable def hahnMult (n k : ℕ) : ℝ :=
  if k = 0 then 1 else (n.choose k : ℝ) - (n.choose (k - 1) : ℝ)

/-- The `0`-th Johnson-scheme eigenspace multiplicity is `1`. -/
@[simp]
theorem hahnMult_zero (n : ℕ) : hahnMult n 0 = 1 := rfl

private theorem nat_choose_succ_div {m j : ℕ} (hjm : j ≤ m) :
    (m.choose (j + 1) : ℝ) = ((m : ℝ) - j) / ((j : ℝ) + 1) * (m.choose j : ℝ) := by
  have h : (m.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (m.choose j : ℝ) * ((m : ℝ) - j) := by
    simpa [Nat.cast_sub hjm] using congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m j)
  field_simp
  linarith

private theorem nat_choose_succ_succ_div (m j : ℕ) :
    ((m + 1).choose (j + 1) : ℝ) = ((m : ℝ) + 1) / ((j : ℝ) + 1) * (m.choose j : ℝ) := by
  have h : ((m : ℝ) + 1) * (m.choose j : ℝ) = ((m + 1).choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
    simpa using congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq m j)
  field_simp
  linarith

private theorem nat_choose_pred_succ_div {m j : ℕ} (hjm : j < m) :
    ((m - 1).choose (j + 1) : ℝ) =
      ((m : ℝ) - 1 - j) * ((m : ℝ) - j) / ((m : ℝ) * ((j : ℝ) + 1)) * (m.choose j : ℝ) := by
  have h1 := nat_choose_succ_div (m := m - 1) (j := j) (by omega)
  have h2 := nat_choose_succ_succ_div (m - 1) j
  have h3 := nat_choose_succ_div (m := m) (j := j) hjm.le
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h2
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1 h2
  have _ : (0 : ℝ) < m := by cast_linarith
  rw [h1]
  field_simp at h2 h3 ⊢
  linear_combination ((m : ℝ) - 1 - j) * (h3 - h2)

private lemma choose_cast_pos {a b : ℕ} (h : b ≤ a) : (0 : ℝ) < (a.choose b : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos h)

/-- Closed-form ratio expressing `hahnMult n k` in terms of `n.choose k` for `k ≤ n`. -/
theorem hahnMult_eq_choose {n k : ℕ} (hkn : k ≤ n) :
    hahnMult n k = ((n : ℝ) + 1 - 2 * (k : ℝ)) / ((n : ℝ) + 1 - (k : ℝ)) * (n.choose k : ℝ) := by
  rcases k with _ | k
  · simp [div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
  · rw [hahnMult, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
      nat_choose_succ_div (by omega : k ≤ n)]
    have hne : (n : ℝ) + 1 - ((k : ℝ) + 1) ≠ 0 := by cast_linarith
    push_cast
    field_simp [hne]
    ring

/-- The eigenspace multiplicity `hahnMult n k` is strictly positive whenever `2 * k ≤ n`. -/
theorem hahnMult_pos {n k : ℕ} (hk : 2 * k ≤ n) : 0 < hahnMult n k := by
  rw [hahnMult_eq_choose (by omega)]
  exact mul_pos (div_pos (by cast_linarith) (by cast_linarith)) (choose_cast_pos (by omega))

scoped grind_pattern hahnMult_pos => hahnMult n k

/-- The multiplicities `hahnMult n k` for `k ≤ w` telescope to `C(n, w)`. -/
theorem sum_hahnMult (n w : ℕ) : ∑ k ∈ range (w + 1), hahnMult n k = (n.choose w : ℝ) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, ih]
    simp [hahnMult]

/-- Coefficient of `binomPoly ℝ j` in `hahnQNorm n w k`. -/
private noncomputable def hahnQCoeff (n w k j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * ((k.choose j : ℝ) * ((n + 1 - k).choose j : ℝ)) /
    ((w.choose j : ℝ) * ((n - w).choose j : ℝ))

/-- Normalized Hahn polynomial `q_k(X; n, w)` of degree `k` (`q_k(0) = 1`) for the Johnson scheme
`J(n, w)` [Delsarte1973] [McElieceRodemichRumseyWelch1977]. -/
noncomputable def hahnQNorm (n w k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ range (k + 1), C (hahnQCoeff n w k j) * binomPoly ℝ j

/-- Unnormalized Hahn polynomial `Q_k(X; n, w) = μ_k(n) q_k(X; n, w)` (`Q_k(0) = μ_k(n)`). -/
noncomputable def hahnQ (n w k : ℕ) : Polynomial ℝ :=
  C (hahnMult n k) * hahnQNorm n w k

/-- Pointwise evaluation of `hahnQ n w k` factors out `hahnMult n k`. -/
theorem hahnQ_eval (n w k : ℕ) (x : ℝ) :
    (hahnQ n w k).eval x = hahnMult n k * (hahnQNorm n w k).eval x := by
  simp [hahnQ]

/-- The `0`-th normalized Hahn polynomial is the constant polynomial `1`. -/
@[simp]
theorem hahnQNorm_zero (n w : ℕ) : hahnQNorm n w 0 = 1 := by
  simp [hahnQNorm, hahnQCoeff]

private theorem eval_range_sum (m : ℕ) (f : ℕ → Polynomial ℝ) (x : ℝ) :
    (∑ j ∈ range m, f j).eval x = ∑ j ∈ range m, (f j).eval x :=
  map_sum (evalRingHom x) f (range m)

/-- Evaluation of a `hahnQNorm` linear combination pushes inside the sum. -/
theorem eval_sum_hahnQNorm (n w m : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    (∑ k ∈ range m, C (c k) * hahnQNorm n w k).eval x =
      ∑ k ∈ range m, c k * (hahnQNorm n w k).eval x := by
  simp [eval_range_sum]

/-- Every normalized Hahn polynomial evaluates to `1` at `0`. -/
@[simp]
theorem hahnQNorm_eval_zero (n w k : ℕ) : (hahnQNorm n w k).eval 0 = 1 := by
  rw [hahnQNorm, eval_range_sum, sum_eq_single 0] <;>
    simp +contextual [hahnQCoeff, eval_binomPoly_zero]

/-- The unnormalized Hahn polynomial `hahnQ n w k` evaluates to `hahnMult n k` at `0`. -/
@[simp]
theorem hahnQ_eval_zero (n w k : ℕ) : (hahnQ n w k).eval 0 = hahnMult n k := by
  simp [hahnQ_eval]

/-- Explicit binomial expansion of `(hahnQNorm n w k).eval (i : ℝ)` at a natural number `i`. -/
theorem hahnQNorm_eval_natCast (n w k i : ℕ) :
    (hahnQNorm n w k).eval (i : ℝ) =
      ∑ j ∈ range (k + 1),
        (-1 : ℝ) ^ j * ((k.choose j : ℝ) * ((n + 1 - k).choose j : ℝ)) /
          ((w.choose j : ℝ) * ((n - w).choose j : ℝ)) * (i.choose j : ℝ) := by
  simp [hahnQNorm, eval_range_sum, hahnQCoeff, eval_binomPoly_natCast_of_charZero]

/-- Closed form of `(hahnQNorm n w k).eval 1` for `k ≤ n + 1` and `w ≤ n`. -/
theorem hahnQNorm_eval_one {n w k : ℕ} (hk : k ≤ n + 1) (hw : w ≤ n) :
    (hahnQNorm n w k).eval 1 =
      1 - (k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) / ((w : ℝ) * ((n : ℝ) - (w : ℝ))) := by
  rcases k with _ | k
  · simp
  · rw [hahnQNorm, eval_range_sum, sum_range_succ', sum_range_succ',
      sum_eq_zero fun _ _ => by simp [eval_binomPoly_one]]
    simp only [zero_add, eval_mul, eval_C, eval_binomPoly_one, le_refl, zero_le, ↓reduceIte,
      mul_one, hahnQCoeff, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, div_one, Nat.cast_sub (show k + 1 ≤ n + 1 by omega), Nat.cast_sub hw,
      Nat.cast_add]; ring

private theorem natDegree_and_leadingCoeff_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).natDegree = k ∧
      (hahnQNorm n w k).leadingCoeff = hahnQCoeff n w k k / (k.factorial : ℝ) := by
  have hcoeff : (hahnQNorm n w k).coeff k = hahnQCoeff n w k k / (k.factorial : ℝ) := by
    rw [hahnQNorm, ← lcoeff_apply, map_sum, sum_eq_single k]
    · rw [lcoeff_apply, coeff_C_mul, coeff_binomPoly_self, div_eq_mul_inv]
    · intro j hj hjk
      rw [lcoeff_apply, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        ((natDegree_binomPoly_le ℝ j).trans_lt
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjk)), mul_zero]
    · simp
  have hne : (hahnQNorm n w k).coeff k ≠ 0 := by
    rw [hcoeff, hahnQCoeff, Nat.choose_self, Nat.cast_one, one_mul]
    have _ := choose_cast_pos (show k ≤ n + 1 - k by omega)
    have _ := choose_cast_pos hk
    have _ := choose_cast_pos (show k ≤ n - w by omega)
    positivity
  have hdeg : (hahnQNorm n w k).natDegree = k := le_antisymm
    (natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans
      ((natDegree_binomPoly_le ℝ j).trans (Nat.lt_succ_iff.mp (mem_range.mp hj))))
    (le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcoeff]⟩

/-- For `k ≤ w` and `2 * w ≤ n`, `hahnQNorm n w k` has exact degree `k`. -/
@[scoped grind =]
theorem natDegree_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).natDegree = k :=
  (natDegree_and_leadingCoeff_hahnQNorm hk hw).1

/-- Leading coefficient of `hahnQNorm n w k` for `k ≤ w` and `2 * w ≤ n`. -/
theorem leadingCoeff_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).leadingCoeff =
      (-1 : ℝ) ^ k * ((n + 1 - k).choose k : ℝ) /
        ((w.choose k : ℝ) * ((n - w).choose k : ℝ) * (k.factorial : ℝ)) := by
  rw [(natDegree_and_leadingCoeff_hahnQNorm hk hw).2, hahnQCoeff, Nat.choose_self, Nat.cast_one,
    one_mul]
  ring

/-- For `k ≤ w` and `2 * w ≤ n`, `hahnQNorm n w k` is nonzero. -/
theorem hahnQNorm_ne_zero {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnQNorm n w k ≠ 0 := by
  rcases k with _ | k
  · simp
  · exact fun h => by simpa [h] using natDegree_hahnQNorm hk hw

private lemma hahnQCoeff_eq_zero {n w k j : ℕ} (h : k < j) : hahnQCoeff n w k j = 0 := by
  simp [hahnQCoeff, Nat.choose_eq_zero_of_lt h]

private lemma hahnQCoeff_zero_right (n w k : ℕ) : hahnQCoeff n w k 0 = 1 := by
  simp [hahnQCoeff]

private theorem hahnQCoeff_succ_r {n w k r : ℕ} (hk : k ≤ w) (hrk : r ≤ k) (hrw : r < w)
    (hw : 2 * w ≤ n) :
    hahnQCoeff n w k (r + 1) =
      -(((k : ℝ) - r) * ((n : ℝ) + 1 - k - r)) / (((w : ℝ) - r) * ((n : ℝ) - w - r)) *
        hahnQCoeff n w k r := by
  have _ : (w : ℝ) - r ≠ 0 := by cast_linarith
  have _ : (n : ℝ) - w - r ≠ 0 := by cast_linarith
  have _ := choose_cast_pos hrw.le
  have _ := choose_cast_pos (show r ≤ n - w by omega)
  rw [hahnQCoeff, hahnQCoeff, pow_succ, nat_choose_succ_div hrk,
    nat_choose_succ_div (show r ≤ n + 1 - k by omega), nat_choose_succ_div hrw.le,
    nat_choose_succ_div (show r ≤ n - w by omega), Nat.cast_sub (by omega : k ≤ n + 1),
    Nat.cast_sub (by omega : w ≤ n)]
  push_cast
  field_simp

private theorem johnsonDiffOp_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    johnsonDiffOp n w (hahnQNorm n w k) = C (johnsonEigenval n w k) * hahnQNorm n w k := by
  let step (j : ℕ) : Polynomial ℝ :=
    C (hahnQCoeff n w k (j + 1) * (((w : ℝ) - j) * ((n : ℝ) - w - j))) * binomPoly ℝ j
  rw [hahnQNorm, show johnsonDiffOp n w
        (∑ j ∈ range (k + 1), C (hahnQCoeff n w k j) * binomPoly ℝ j) =
        (∑ j ∈ range (k + 1), C (hahnQCoeff n w k j * johnsonEigenval n w j) * binomPoly ℝ j) +
        ∑ j ∈ range (k + 1), (if j = 0 then 0 else step (j - 1)) by
      rw [← sum_add_distrib]
      trans ∑ j ∈ range (k + 1), johnsonDiffOp n w (C (hahnQCoeff n w k j) * binomPoly ℝ j)
      · simp only [johnsonDiffOp, Polynomial.sum_comp]
        sum_ring
      · refine sum_congr rfl fun j _ => ?_
        rw [johnsonDiffOp_C_mul, johnsonDiffOp_binomPoly n w j (by omega),
          mul_add, ← mul_assoc, ← C_mul]
        rcases j with _ | j <;> simp [step, ← mul_assoc],
    show ∑ j ∈ range (k + 1), (if j = 0 then (0 : Polynomial ℝ) else step (j - 1)) =
        ∑ j ∈ range (k + 1), step j by
      rw [sum_range_succ', ite_eq_left rfl, add_zero, sum_range_succ]
      simp [step, hahnQCoeff_eq_zero (Nat.lt_succ_self k)],
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [← add_mul, ← C_add, ← mul_assoc (C _), ← C_mul]
  congr 2
  rcases hjk.eq_or_lt with rfl | hjlt
  · simp [hahnQCoeff_eq_zero (Nat.lt_succ_self j), mul_comm]
  · have h1 : (w : ℝ) - j ≠ 0 := by cast_linarith
    have h2 : (n : ℝ) - w - j ≠ 0 := by cast_linarith
    rw [hahnQCoeff_succ_r hk hjk (by omega) hw]
    simp only [johnsonEigenval]
    field_simp [h1, h2]
    ring

/-- The unnormalized Hahn polynomial `hahnQ n w k` is an eigenfunction of `johnsonDiffOp n w` with
eigenvalue `johnsonEigenval n w k`. -/
theorem johnsonDiffOp_hahnQ {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    johnsonDiffOp n w (hahnQ n w k) = C (johnsonEigenval n w k) * hahnQ n w k := by
  rw [hahnQ, johnsonDiffOp_C_mul, johnsonDiffOp_hahnQNorm hk hw]
  ring

private theorem johnsonDiffOp_selfAdjoint (n w : ℕ) (hw : 2 * w ≤ n) (f g : Polynomial ℝ) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * f.eval (i : ℝ) * (johnsonDiffOp n w g).eval (i : ℝ) =
      ∑ i ∈ range (w + 1),
        hahnWeight n w i * (johnsonDiffOp n w f).eval (i : ℝ) * g.eval (i : ℝ) := by
  let S (p q : Polynomial ℝ) : ℝ := ∑ i ∈ range (w + 1), hahnWeight n w i * p.eval (i : ℝ) *
    (((w : ℝ) - i) * ((n : ℝ) - w - i) * q.eval ((i : ℝ) + 1))
  let T (p q : Polynomial ℝ) : ℝ := ∑ i ∈ range (w + 1), hahnWeight n w i *
    ((i : ℝ) ^ 2 * p.eval ((i : ℝ) - 1)) * q.eval (i : ℝ)
  have hcross (p q : Polynomial ℝ) : S p q = T p q := by
    dsimp only [S, T]
    rw [sum_range_succ, sum_range_succ']
    simp only [sub_self, zero_mul, mul_zero, add_zero, Nat.cast_zero, zero_pow two_ne_zero]
    refine sum_congr rfl fun i hi => ?_
    have hiw : i < w := mem_range.mp hi
    rw [Nat.cast_succ, add_sub_cancel_right, hahnWeight, hahnWeight, nat_choose_succ_div hiw.le,
      nat_choose_succ_div (show i ≤ n - w by omega), Nat.cast_sub (by omega : w ≤ n)]
    field_simp
  have hdiff : (∑ i ∈ range (w + 1),
        hahnWeight n w i * f.eval (i : ℝ) * (johnsonDiffOp n w g).eval (i : ℝ)) -
      (∑ i ∈ range (w + 1),
        hahnWeight n w i * (johnsonDiffOp n w f).eval (i : ℝ) * g.eval (i : ℝ)) =
      (S f g - T f g) - (S g f - T g f) := by
    sum_ring [S, T, johnsonDiffOp_eval (by omega : w ≤ n)]
  linear_combination hdiff + hcross f g - hcross g f

/-- Distinct normalized Hahn polynomials `q_k, q_ℓ` (`k, ℓ ≤ w`, `2 * w ≤ n`) are orthogonal with
respect to `hahnWeight n w`. -/
theorem sum_hahnWeight_mul_hahnQNorm_ne {n w k ℓ : ℕ} (hk : k ≤ w) (hℓ : ℓ ≤ w) (hw : 2 * w ≤ n)
    (hne : k ≠ ℓ) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w ℓ).eval (i : ℝ) = 0 := by
  have hsym := johnsonDiffOp_selfAdjoint n w hw (hahnQNorm n w k) (hahnQNorm n w ℓ)
  rw [johnsonDiffOp_hahnQNorm hk hw, johnsonDiffOp_hahnQNorm hℓ hw] at hsym
  refine (mul_eq_zero.mp
    (?_ : (johnsonEigenval n w ℓ - johnsonEigenval n w k) * _ = 0)).resolve_left
    (johnsonEigenval_sub_ne_zero (by omega) hne.symm)
  rw [← sub_eq_zero.mpr hsym]
  sum_ring [eval_mul, eval_C]

private theorem natDegree_sub_leading_le {p q : Polynomial ℝ} {m : ℕ}
    (hp : p.natDegree ≤ m + 1) (hq : q.natDegree = m + 1) (hq_ne : q ≠ 0) :
    (p - C (p.coeff (m + 1) / q.leadingCoeff) * q).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rcases eq_or_lt_of_le (show m + 1 ≤ N by omega) with rfl | hgt
  · simp [show q.coeff (m + 1) = q.leadingCoeff by rw [leadingCoeff, hq],
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq_ne)]
  · simp [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
      coeff_eq_zero_of_natDegree_lt (hq.symm ▸ hgt)]

/-- Every real polynomial of degree at most `m ≤ w` is a linear combination of
`hahnQNorm n w 0, …, hahnQNorm n w m`. -/
theorem exists_hahnQNorm_linear_comb {n w : ℕ} (hw : 2 * w ≤ n) :
    ∀ (m : ℕ), m ≤ w → ∀ P : Polynomial ℝ, P.natDegree ≤ m →
      ∃ c : ℕ → ℝ, P = ∑ k ∈ range (m + 1), C (c k) * hahnQNorm n w k
  | 0, _, P, hP =>
      ⟨fun _ => P.coeff 0, by simpa using eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)⟩
  | m + 1, hm, P, hP => by
      let a := P.coeff (m + 1) / (hahnQNorm n w (m + 1)).leadingCoeff
      obtain ⟨c, hc⟩ := exists_hahnQNorm_linear_comb hw m (by omega)
        (P - C a * hahnQNorm n w (m + 1))
        (natDegree_sub_leading_le hP (natDegree_hahnQNorm hm hw) (hahnQNorm_ne_zero hm hw))
      refine ⟨Function.update c (m + 1) a, ?_⟩
      rw [sum_range_succ, Function.update_self,
        sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_range.mp hk).ne], ← hc]
      ring

/-- Every `hahnQNorm n w k` (`k ≤ w`, `2 * w ≤ n`) is orthogonal to all polynomials of degree
strictly less than `k`. -/
theorem sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n)
    {P : Polynomial ℝ} (hP : P.natDegree < k) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * P.eval (i : ℝ) = 0 := by
  rcases k with _ | k
  · omega
  · obtain ⟨c, hc⟩ := exists_hahnQNorm_linear_comb hw k (by omega) P (by omega)
    rw [show ∑ i ∈ range (w + 1), hahnWeight n w i * (hahnQNorm n w (k + 1)).eval (i : ℝ) *
          P.eval (i : ℝ) = ∑ r ∈ range (k + 1), c r * ∑ i ∈ range (w + 1), hahnWeight n w i *
            (hahnQNorm n w (k + 1)).eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) by
        sum_ring [hc, eval_sum_hahnQNorm]]
    exact sum_eq_zero fun r hr => by
      rw [sum_hahnWeight_mul_hahnQNorm_ne hk (by have := mem_range.mp hr; omega) hw
        (mem_range.mp hr).ne', mul_zero]

/-- Forward step coefficient `A_k` in the normalized Hahn three-term recurrence
`x q_k(x) = A_k q_{k + 1}(x) + B_k q_k(x) + C_k q_{k - 1}(x)`. -/
@[expose] noncomputable def hahnA (n w k : ℕ) : ℝ :=
  -(((n : ℝ) + 1 - (k : ℝ)) * ((w : ℝ) - (k : ℝ)) * ((n : ℝ) - (w : ℝ) - (k : ℝ))) /
    (((n : ℝ) + 1 - 2 * (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ)))

/-- Backward step coefficient `C_k` in the normalized Hahn three-term recurrence. -/
@[expose] noncomputable def hahnC (n w k : ℕ) : ℝ :=
  if k = 0 then 0 else
    -((k : ℝ) * ((w : ℝ) - (k : ℝ) + 1) * ((n : ℝ) - (w : ℝ) - (k : ℝ) + 1)) /
      (((n : ℝ) + 2 - 2 * (k : ℝ)) * ((n : ℝ) + 1 - 2 * (k : ℝ)))

/-- At `k = 0`, the backward recurrence coefficient `hahnC n w 0` vanishes. -/
@[simp]
theorem hahnC_zero (n w : ℕ) : hahnC n w 0 = 0 := rfl

/-- Diagonal coefficient `B_k = -A_k - C_k` in the normalized Hahn three-term recurrence. -/
@[expose] noncomputable def hahnB (n w k : ℕ) : ℝ :=
  -hahnA n w k - hahnC n w k

/-- The forward step coefficient `hahnA n w k` is strictly negative for `k < w` and `2 * w ≤ n`. -/
theorem hahnA_neg {n w k : ℕ} (hk : k < w) (hw : 2 * w ≤ n) : hahnA n w k < 0 := by
  rw [hahnA, neg_div, neg_lt_zero]
  exact div_pos (mul_pos (mul_pos (by cast_linarith) (by cast_linarith)) (by cast_linarith))
    (mul_pos (by cast_linarith) (by cast_linarith))

scoped grind_pattern hahnA_neg => hahnA n w k

private theorem hahnC_neg {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnC n w k < 0 := by
  rw [hahnC, ite_eq_right (by omega), neg_div, neg_lt_zero]
  exact div_pos (mul_pos (mul_pos (by cast_linarith) (by cast_linarith)) (by cast_linarith))
    (mul_pos (by cast_linarith) (by cast_linarith))

private theorem hahnQCoeff_three_term {n w k r : ℕ} (hk : k ≤ w) (hrk : r ≤ k) (hrw : r < w)
    (hw : 2 * w ≤ n) :
    ((r : ℝ) + 1) * (hahnQCoeff n w k r + hahnQCoeff n w k (r + 1)) =
      hahnA n w k * hahnQCoeff n w (k + 1) (r + 1) +
        hahnB n w k * hahnQCoeff n w k (r + 1) +
        hahnC n w k * hahnQCoeff n w (k - 1) (r + 1) := by
  have hwr : (w : ℝ) - r ≠ 0 := by cast_linarith
  have hnwr : (n : ℝ) - w - r ≠ 0 := by cast_linarith
  have hn1k : (n : ℝ) + 1 - k ≠ 0 := by cast_linarith
  have hd1 : (n : ℝ) + 1 - (k : ℝ) * 2 ≠ 0 := by cast_linarith
  have _ := choose_cast_pos hrw.le
  have _ := choose_cast_pos (show r ≤ n - w by omega)
  have hW : (w.choose (r + 1) : ℝ) * ((n - w).choose (r + 1) : ℝ) =
      ((w : ℝ) - r) * ((n : ℝ) - w - r) * ((w.choose r : ℝ) * ((n - w).choose r : ℝ)) /
        ((r : ℝ) + 1) ^ 2 := by
    rw [nat_choose_succ_div hrw.le, nat_choose_succ_div (show r ≤ n - w by omega),
      Nat.cast_sub (by omega : w ≤ n)]
    field_simp
  have hA_sub (hklt : k < w) : hahnQCoeff n w (k + 1) (r + 1) =
      -(((k : ℝ) + 1) * ((n : ℝ) - k - r) * ((n : ℝ) + 1 - k - r)) /
        (((n : ℝ) + 1 - k) * ((w : ℝ) - r) * ((n : ℝ) - w - r)) * hahnQCoeff n w k r := by
    rw [hahnQCoeff, hahnQCoeff, pow_succ, hW, nat_choose_succ_succ_div k r,
      show n + 1 - (k + 1) = (n + 1 - k) - 1 by omega,
      nat_choose_pred_succ_div (show r < n + 1 - k by omega), Nat.cast_sub (by omega : k ≤ n + 1)]
    push_cast
    field_simp [hn1k, hwr, hnwr]
    ring
  rcases hrk.eq_or_lt with rfl | hrlt
  · have hd2 : (n : ℝ) - (r : ℝ) * 2 ≠ 0 := by cast_linarith
    rw [hahnQCoeff_eq_zero (Nat.lt_succ_self r), hahnQCoeff_eq_zero (show r - 1 < r + 1 by omega),
      hA_sub hrw, hahnA]
    field_simp [hwr, hnwr, hn1k, hd1, hd2]
    ring
  · have hk0 : (k : ℝ) ≠ 0 := by cast_linarith
    have hd3 : (n : ℝ) + 2 - (k : ℝ) * 2 ≠ 0 := by cast_linarith
    have hC_sub : hahnQCoeff n w (k - 1) (r + 1) =
        -(((k : ℝ) - 1 - r) * ((k : ℝ) - r) * ((n : ℝ) + 2 - k)) /
          ((k : ℝ) * ((w : ℝ) - r) * ((n : ℝ) - w - r)) * hahnQCoeff n w k r := by
      rw [hahnQCoeff, hahnQCoeff, pow_succ, hW, nat_choose_pred_succ_div hrlt,
        show n + 1 - (k - 1) = (n + 1 - k) + 1 by omega, nat_choose_succ_succ_div (n + 1 - k) r,
        Nat.cast_sub (by omega : k ≤ n + 1)]
      push_cast
      field_simp [hk0, hwr, hnwr]
      ring
    rw [hahnQCoeff_succ_r hk hrlt.le hrw hw, hC_sub, hahnB, hahnC, ite_eq_right (by omega : k ≠ 0)]
    rcases hk.eq_or_lt with rfl | hklt
    · simp only [hahnA, sub_self, mul_zero, zero_mul, neg_zero, zero_div]
      field_simp [hk0, hwr, hnwr, hd1, hd3]
      ring
    · have hd2 : (n : ℝ) - (k : ℝ) * 2 ≠ 0 := by cast_linarith
      rw [hA_sub hklt, hahnA]
      field_simp [hk0, hn1k, hwr, hnwr, hd1, hd2, hd3]
      ring

private theorem hahnQNorm_X_mul_eq {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    X * hahnQNorm n w k =
      (if k < w then C (hahnA n w k) * hahnQNorm n w (k + 1)
       else C (((w : ℝ) + 1) * hahnQCoeff n w w w) * binomPoly ℝ (w + 1)) +
        C (hahnB n w k) * hahnQNorm n w k +
        C (hahnC n w k) * hahnQNorm n w (k - 1) := by
  have htop : (if k < w then C (hahnA n w k) * hahnQNorm n w (k + 1)
        else C (((w : ℝ) + 1) * hahnQCoeff n w w w) * binomPoly ℝ (w + 1)) =
      C (((k : ℝ) + 1) * hahnQCoeff n w k k) * binomPoly ℝ (k + 1) +
        ∑ j ∈ range (k + 1), C (hahnA n w k * hahnQCoeff n w (k + 1) j) * binomPoly ℝ j := by
    split_ifs with hlt
    · have h := hahnQCoeff_three_term hk le_rfl hlt hw
      rw [hahnQCoeff_eq_zero (Nat.lt_succ_self k),
        hahnQCoeff_eq_zero (show k - 1 < k + 1 by omega)] at h
      rw [hahnQNorm, sum_range_succ, mul_add, mul_sum, add_comm, ← mul_assoc, ← C_mul]
      exact congrArg₂ (· + ·) (congrArg (· * _) (congrArg C (by linarith)))
        (sum_congr rfl fun _ _ => by rw [← mul_assoc, ← C_mul])
    · obtain rfl : k = w := by omega
      simp [hahnA]
  have hL : X * hahnQNorm n w k =
      C (((k : ℝ) + 1) * hahnQCoeff n w k k) * binomPoly ℝ (k + 1) +
        ∑ r ∈ range k,
          C (((r : ℝ) + 1) * (hahnQCoeff n w k r + hahnQCoeff n w k (r + 1))) *
            binomPoly ℝ (r + 1) := by
    rw [hahnQNorm, mul_sum,
      sum_congr rfl fun j _ => show X * (C (hahnQCoeff n w k j) * binomPoly ℝ j) =
          C (((j : ℝ) + 1) * hahnQCoeff n w k j) * binomPoly ℝ (j + 1) +
          C ((j : ℝ) * hahnQCoeff n w k j) * binomPoly ℝ j by
        rw [mul_left_comm, X_mul_binomPoly]
        simp only [C_mul]
        ring,
      sum_add_distrib, sum_range_succ, sum_range_succ', Nat.cast_zero, zero_mul, C_0, zero_mul,
      add_zero, add_comm _ (C _ * binomPoly ℝ (k + 1)), add_assoc, ← sum_add_distrib]
    exact congrArg _ <| sum_congr rfl fun r _ => by
      push_cast
      simp only [C_add, C_mul]
      ring
  rw [hL, htop, show hahnQNorm n w (k - 1) =
        ∑ j ∈ range (k + 1), C (hahnQCoeff n w (k - 1) j) * binomPoly ℝ j from
      sum_subset (range_mono (by omega)) fun j _ hj => by
        rw [hahnQCoeff_eq_zero (Nat.lt_of_not_ge fun h => hj (mem_range.mpr (by omega))),
          C_0, zero_mul],
    hahnQNorm, mul_sum, mul_sum, add_assoc, add_assoc, ← sum_add_distrib, ← sum_add_distrib,
    sum_range_succ']
  congr 1
  simp only [hahnQCoeff_zero_right, binomPoly_zero, C_1, mul_one, ← C_add,
    show hahnA n w k + (hahnB n w k + hahnC n w k) = 0 by simp only [hahnB]; ring, C_0, add_zero]
  exact sum_congr rfl fun r hr => by
    simp only [← mul_assoc, ← C_mul, ← add_mul, ← C_add, ← add_assoc,
      hahnQCoeff_three_term hk (mem_range.mp hr).le ((mem_range.mp hr).trans_le hk) hw]

private theorem sum_hahnWeight (n w : ℕ) (hw : w ≤ n) :
    ∑ i ∈ range (w + 1), hahnWeight n w i = (n.choose w : ℝ) := by
  have hvan := Nat.add_choose_eq (n - w) w w
  rw [Nat.sub_add_cancel hw, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvan
  have hnat : ∑ i ∈ range (w + 1), w.choose i * (n - w).choose i = n.choose w :=
    (sum_congr rfl fun i hi => by
      rw [Nat.mul_comm, Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hi))]).trans hvan.symm
  simpa only [hahnWeight, Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) hnat

private theorem hahnMult_succ_mul_hahnC {n w k : ℕ} (hk : k < w) (hw : 2 * w ≤ n) :
    hahnMult n (k + 1) * hahnC n w (k + 1) = hahnMult n k * hahnA n w k := by
  have hnk : (n : ℝ) - k ≠ 0 := by cast_linarith
  have hn1k : (n : ℝ) + 1 - k ≠ 0 := by cast_linarith
  have hd1 : (n : ℝ) + 1 - (k : ℝ) * 2 ≠ 0 := by cast_linarith
  have hd2 : (n : ℝ) - (k : ℝ) * 2 ≠ 0 := by cast_linarith
  have hd3 : (n : ℝ) - 1 - (k : ℝ) * 2 ≠ 0 := by cast_linarith
  rw [hahnMult_eq_choose (by omega : k + 1 ≤ n), hahnMult_eq_choose (by omega : k ≤ n),
    nat_choose_succ_div (by omega : k ≤ n), hahnC, ite_eq_right (Nat.succ_ne_zero k), hahnA]
  push_cast
  rw [show (n : ℝ) + 2 - 2 * ((k : ℝ) + 1) = (n : ℝ) - (k : ℝ) * 2 by ring,
    show (n : ℝ) + 1 - 2 * ((k : ℝ) + 1) = (n : ℝ) - 1 - (k : ℝ) * 2 by ring,
    show (n : ℝ) + 1 - ((k : ℝ) + 1) = (n : ℝ) - k by ring]
  field_simp [hnk, hn1k, hd1, hd2, hd3]
  ring

/-- Discrete squared norm of `hahnQNorm n w k`:
`∑_{i ≤ w} v_i(n, w) q_k(i; n, w)² = C(n, w) / μ_k(n)`. -/
theorem sum_hahnWeight_mul_hahnQNorm_sq {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2 =
      (n.choose w : ℝ) / hahnMult n k := by
  induction k with
  | zero => simp [sum_hahnWeight n w (by omega)]
  | succ k ih =>
      let ip (p q : Polynomial ℝ) : ℝ :=
        ∑ i ∈ range (w + 1), hahnWeight n w i * p.eval (i : ℝ) * q.eval (i : ℝ)
      have horth (a b : ℕ) (ha : a ≤ w) (hb : b ≤ w) (hab : a ≠ b) :
          ip (hahnQNorm n w a) (hahnQNorm n w b) = 0 :=
        sum_hahnWeight_mul_hahnQNorm_ne ha hb hw hab
      have hlin (p₁ p₂ p₃ q : Polynomial ℝ) (b c : ℝ) :
          ip (p₁ + C b * p₂ + C c * p₃) q = ip p₁ q + b * ip p₂ q + c * ip p₃ q := by
        sum_ring [ip, eval_add, eval_mul, eval_C]
      have hC (a : ℝ) (p q : Polynomial ℝ) : ip (C a * p) q = a * ip p q := by
        sum_ring [ip, eval_mul, eval_C]
      have hR : ip (X * hahnQNorm n w (k + 1)) (hahnQNorm n w k) =
          hahnC n w (k + 1) * ((n.choose w : ℝ) / hahnMult n k) := by
        rw [hahnQNorm_X_mul_eq hk hw, Nat.add_sub_cancel, hlin,
          horth (k + 1) k hk (by omega) (by omega),
          (by sum_ring [ip] : ip (hahnQNorm n w k) (hahnQNorm n w k) = _).trans (ih (by omega)),
          show ip (if k + 1 < w then C (hahnA n w (k + 1)) * hahnQNorm n w (k + 1 + 1)
              else C (((w : ℝ) + 1) * hahnQCoeff n w w w) * binomPoly ℝ (w + 1))
              (hahnQNorm n w k) = 0 by
            split_ifs with hlt
            · rw [hC, horth (k + 2) k hlt (by omega) (by omega), mul_zero]
            · rw [hC, show ip (binomPoly ℝ (w + 1)) (hahnQNorm n w k) = 0 from
                sum_eq_zero fun i hi => by
                  simp [eval_binomPoly_natCast_of_charZero,
                    Nat.choose_eq_zero_of_lt (mem_range.mp hi)], mul_zero]]
        ring
      have hsq : ip (X * hahnQNorm n w k) (hahnQNorm n w (k + 1)) =
          ip (X * hahnQNorm n w (k + 1)) (hahnQNorm n w k) := by sum_ring [ip, eval_mul, eval_X]
      rw [hahnQNorm_X_mul_eq (by omega) hw, ite_eq_left (by omega : k < w), hlin, hC,
        horth k (k + 1) (by omega) hk (by omega), horth (k - 1) (k + 1) (by omega) hk (by omega),
        hR] at hsq
      have hm_ne : hahnMult n k ≠ 0 := by grind
      have _ : hahnMult n (k + 1) ≠ 0 := by grind
      rw [show ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2 =
        ip (hahnQNorm n w (k + 1)) (hahnQNorm n w (k + 1)) by sum_ring [ip]]
      field_simp at hsq ⊢
      refine mul_right_cancel₀ (mul_ne_zero (by grind : hahnA n w k ≠ 0) hm_ne) ?_
      linear_combination hahnMult n (k + 1) * hsq +
        (n.choose w : ℝ) * hahnMult_succ_mul_hahnC (by omega : k < w) hw

/-- Normalized Hahn polynomials bundled as a `DiscreteThreeTermFamily w`. -/
noncomputable def hahnFamily {n w : ℕ} (hw : 2 * w ≤ n) :
    Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily w where
  poly := hahnQNorm n w
  a := hahnA n w
  b := hahnB n w
  c := hahnC n w
  weight := hahnWeight n w
  dualWeight := hahnMult n
  poly_zero := hahnQNorm_zero n w
  natDegree_poly := fun _ hk => by grind
  eval_zero_pos := fun k _ => by simp
  weight_nonneg := fun _ _ => by grind
  weight_zero_pos := by simp
  orth_poly := fun hk hQ => sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero hk hw hQ
  dualWeight_zero := hahnMult_zero n
  dualWeight_pos := fun _ hk => by grind
  a_neg := fun _ hk => by grind
  c_neg := fun _ hk1 hk => hahnC_neg hk1 hk hw
  three_term_zero := fun hw1 => by
    simpa [show 0 < w by omega] using hahnQNorm_X_mul_eq (Nat.zero_le w) hw
  three_term := fun _ _ hk => by simpa [hk] using hahnQNorm_X_mul_eq hk.le hw
  dualWeight_mul_c := fun _ hk => hahnMult_succ_mul_hahnC hk hw

/-- The polynomial sequence of `hahnFamily hw` is `hahnQNorm n w`. -/
@[simp]
theorem hahnFamily_poly {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).poly = hahnQNorm n w := by rfl

/-- The upper recurrence coefficient of `hahnFamily hw` is `hahnA n w`. -/
@[simp]
theorem hahnFamily_a {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).a = hahnA n w := by rfl

/-- The diagonal recurrence coefficient of `hahnFamily hw` is `hahnB n w`. -/
@[simp]
theorem hahnFamily_b {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).b = hahnB n w := by rfl

/-- The lower recurrence coefficient of `hahnFamily hw` is `hahnC n w`. -/
@[simp]
theorem hahnFamily_c {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).c = hahnC n w := by rfl

/-- The dual weight of `hahnFamily hw` is `hahnMult n`. -/
@[simp]
theorem hahnFamily_dualWeight {n w : ℕ} (hw : 2 * w ≤ n) :
    (hahnFamily hw).dualWeight = hahnMult n := by rfl

/-- **Christoffel–Darboux identity** for normalized Hahn polynomials `hahnQNorm n w`. -/
theorem hahn_christoffel_darboux {n w t : ℕ} (ht : t < w) (hw : 2 * w ≤ n) (x a : ℝ) :
    (-hahnA n w t) * hahnMult n t *
        ((hahnQNorm n w (t + 1)).eval x * (hahnQNorm n w t).eval a -
          (hahnQNorm n w t).eval x * (hahnQNorm n w (t + 1)).eval a) =
      (a - x) * ∑ k ∈ range (t + 1),
        hahnMult n k * (hahnQNorm n w k).eval x * (hahnQNorm n w k).eval a := by
  simpa only [hahnFamily_poly, hahnFamily_a, hahnFamily_dualWeight] using
    (hahnFamily hw).christoffel_darboux ht x a

end HahnPolynomials

end Cslib.Code
