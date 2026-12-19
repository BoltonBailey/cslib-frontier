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
import CslibFrontier.Tactic.NatDegree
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
  simp only [johnsonDiffOp, eval_add, eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_ofNat,
    eval_one, eval_comp, Nat.cast_sub hw]

private theorem johnsonDiffOp_add (n w : ℕ) (p q : Polynomial ℝ) :
    johnsonDiffOp n w (p + q) = johnsonDiffOp n w p + johnsonDiffOp n w q := by
  simp only [johnsonDiffOp, add_comp, mul_add]
  ring

private theorem johnsonDiffOp_C_mul (n w : ℕ) (c : ℝ) (p : Polynomial ℝ) :
    johnsonDiffOp n w (C c * p) = C c * johnsonDiffOp n w p := by
  simp only [johnsonDiffOp, mul_comp, C_comp]
  ring

private theorem johnsonDiffOp_sum {α : Type*} (n w : ℕ) (s : Finset α) (f : α → Polynomial ℝ) :
    johnsonDiffOp n w (∑ a ∈ s, f a) = ∑ a ∈ s, johnsonDiffOp n w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [johnsonDiffOp]
  | insert a s ha ih => rw [sum_insert ha, johnsonDiffOp_add, ih, sum_insert ha]

/-- The Johnson eigenvalue `λ_k(n, w) = (w - k)(n - w - k) - k`. -/
@[expose] noncomputable def johnsonEigenval (n w k : ℕ) : ℝ :=
  ((w : ℝ) - (k : ℝ)) * (((n : ℝ) - (w : ℝ)) - (k : ℝ)) - (k : ℝ)

/-- Distinct indices `k, ℓ` with `k + ℓ ≤ n` have distinct Johnson eigenvalues. -/
theorem johnsonEigenval_sub_ne_zero {n w k ℓ : ℕ} (hkℓ : k + ℓ ≤ n) (hne : k ≠ ℓ) :
    johnsonEigenval n w k - johnsonEigenval n w ℓ ≠ 0 := by
  have hfac : johnsonEigenval n w k - johnsonEigenval n w ℓ =
      ((ℓ : ℝ) - (k : ℝ)) * ((n : ℝ) + 1 - (k : ℝ) - (ℓ : ℝ)) := by
    simp only [johnsonEigenval]
    ring
  rw [hfac]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne.symm)) (by cast_linarith)

private theorem johnsonDiffOp_binomPoly (n w j : ℕ) (hw : w ≤ n) :
    johnsonDiffOp n w (binomPoly ℝ j) =
      C (johnsonEigenval n w j) * binomPoly ℝ j +
        if j = 0 then 0 else
          C (((w : ℝ) - ((j - 1 : ℕ) : ℝ)) * (((n : ℝ) - (w : ℝ)) - ((j - 1 : ℕ) : ℝ))) *
            binomPoly ℝ (j - 1) := by
  rcases j with _ | j
  · simp only [binomPoly_zero, johnsonDiffOp, one_comp, mul_one, johnsonEigenval,
      Nat.cast_zero, sub_zero, ↓reduceIte, add_zero, Nat.cast_sub hw, C_sub, C_mul]
    ring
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
theorem hahnWeight_nonneg (n w i : ℕ) : 0 ≤ hahnWeight n w i := by
  unfold hahnWeight
  positivity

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

private theorem nat_choose_succ_cast (m j : ℕ) (hjm : j < m) :
    ((m.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) = ((m : ℝ) - (j : ℝ)) * (m.choose j : ℝ) := by
  have hcast : ((m.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((m.choose j * (m - j) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq m j
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hjm.le] at hcast
  linarith

private theorem nat_choose_succ_left_cast (m j : ℕ) (hjm : j ≤ m) :
    (((m : ℝ) + 1 - (j : ℝ)) * ((m + 1).choose j : ℝ)) =
      ((m : ℝ) + 1) * (m.choose j : ℝ) := by
  have hcast : (((m + 1 - j) * (m + 1).choose j : ℕ) : ℝ) = (((m + 1) * m.choose j : ℕ) : ℝ) := by
    have h := Nat.add_one_mul_choose_eq m (m - j)
    rw [show m - j + 1 = m + 1 - j by omega, Nat.choose_symm hjm,
      Nat.choose_symm (by omega : j ≤ m + 1)] at h
    exact_mod_cast (Nat.mul_comm _ _).trans h.symm
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ m + 1), Nat.cast_add,
    Nat.cast_one] at hcast

private lemma choose_cast_pos {a b : ℕ} (h : b ≤ a) : (0 : ℝ) < (a.choose b : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos h)

/-- Closed-form ratio expressing `hahnMult n k` in terms of `n.choose k` for `k ≤ n`. -/
theorem hahnMult_eq_choose {n k : ℕ} (hkn : k ≤ n) :
    hahnMult n k = ((n : ℝ) + 1 - 2 * (k : ℝ)) / ((n : ℝ) + 1 - (k : ℝ)) * (n.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [div_self this]
  · have hcast := nat_choose_succ_cast n (k - 1) (by omega)
    rw [Nat.sub_add_cancel hkpos, Nat.cast_sub hkpos, Nat.cast_one] at hcast
    have hn1k : (n : ℝ) + 1 - (k : ℝ) ≠ 0 := by cast_linarith
    rw [hahnMult, ite_eq_right (by omega : k ≠ 0)]
    field_simp [hn1k]
    linear_combination hcast

/-- The eigenspace multiplicity `hahnMult n k` is strictly positive whenever `2 * k ≤ n`. -/
theorem hahnMult_pos {n k : ℕ} (hk : 2 * k ≤ n) : 0 < hahnMult n k := by
  rw [hahnMult_eq_choose (by omega)]
  exact mul_pos (div_pos (by cast_linarith) (by cast_linarith))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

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
  rw [hahnQNorm, eval_range_sum, sum_eq_single 0]
  · simp [hahnQCoeff]
  · intro j _ hj
    simp [eval_binomPoly_zero, hj]
  · exact fun h => absurd (mem_range.mpr (Nat.succ_pos k)) h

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
  · simp [hahnQNorm, hahnQCoeff]
  · rw [hahnQNorm, eval_range_sum, sum_range_succ', sum_range_succ']
    have hrest : ∑ x ∈ range k,
        (C (hahnQCoeff n w (k + 1) (x + 2)) * binomPoly ℝ (x + 2)).eval 1 = 0 :=
      sum_eq_zero fun x _ => by simp [eval_binomPoly_one]
    rw [hrest, zero_add]
    simp [hahnQCoeff, Nat.cast_sub (show k ≤ n by omega), Nat.cast_sub hw]
    ring

private theorem natDegree_and_leadingCoeff_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).natDegree = k ∧
      (hahnQNorm n w k).leadingCoeff = hahnQCoeff n w k k / (k.factorial : ℝ) := by
  have hck : hahnQCoeff n w k k ≠ 0 := by
    rw [hahnQCoeff, Nat.choose_self, Nat.cast_one, one_mul]
    exact div_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (choose_cast_pos (by omega)).ne')
      (mul_ne_zero (choose_cast_pos hk).ne' (choose_cast_pos (by omega)).ne')
  have htop_deg : (C (hahnQCoeff n w k k) * binomPoly ℝ k).natDegree = k := by
    rw [natDegree_C_mul hck, natDegree_binomPoly]
  have htop_lc : (C (hahnQCoeff n w k k) * binomPoly ℝ k).leadingCoeff =
      hahnQCoeff n w k k / (k.factorial : ℝ) := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_binomPoly, div_eq_mul_inv]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [hahnQCoeff]
  · have hlt : (∑ j ∈ range k, C (hahnQCoeff n w k j) * binomPoly ℝ j).natDegree <
        (C (hahnQCoeff n w k k) * binomPoly ℝ k).natDegree := by
      rw [htop_deg]
      refine (natDegree_sum_le (range k) _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨hkpos, fun j hj => ?_⟩
      dsimp only [Function.comp_apply]
      have := natDegree_binomPoly (K := ℝ) j
      have := mem_range.mp hj
      nat_degree
    rw [hahnQNorm, sum_range_succ]
    exact ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt, htop_deg],
      by rw [leadingCoeff_add_of_degree_lt (degree_lt_degree hlt), htop_lc]⟩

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
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · intro h
    have hdeg := natDegree_hahnQNorm hk hw
    rw [h, natDegree_zero] at hdeg
    omega

private theorem hahnQCoeff_step {n w k j : ℕ} (hj : j < k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnQCoeff n w k (j + 1) * (((w : ℝ) - (j : ℝ)) * (((n : ℝ) - (w : ℝ)) - (j : ℝ))) =
      -hahnQCoeff n w k j * (((k : ℝ) - (j : ℝ)) * (((n : ℝ) + 1 - (k : ℝ)) - (j : ℝ))) := by
  have h1 := nat_choose_succ_cast k j hj
  have h2 := nat_choose_succ_cast (n + 1 - k) j (by omega)
  have h3 := nat_choose_succ_cast w j (by omega)
  have h4 := nat_choose_succ_cast (n - w) j (by omega)
  rw [Nat.cast_sub (by omega : k ≤ n + 1)] at h2
  rw [Nat.cast_sub (by omega : w ≤ n)] at h4
  push_cast at h2 h4
  have _ : (w.choose j : ℝ) ≠ 0 := (choose_cast_pos (by omega)).ne'
  have _ : ((n - w).choose j : ℝ) ≠ 0 := (choose_cast_pos (by omega)).ne'
  have _ : (w.choose (j + 1) : ℝ) ≠ 0 := (choose_cast_pos (by omega)).ne'
  have _ : ((n - w).choose (j + 1) : ℝ) ≠ 0 := (choose_cast_pos (by omega)).ne'
  rw [hahnQCoeff, hahnQCoeff, pow_succ]
  field_simp
  refine mul_right_cancel₀ (pow_ne_zero 2 (by positivity : (j : ℝ) + 1 ≠ 0)) ?_
  linear_combination
    -((n + 1 - k).choose (j + 1) : ℝ) * ((j : ℝ) + 1) * ((w : ℝ) - j) *
      ((n : ℝ) - w - j) * (w.choose j : ℝ) * ((n - w).choose j : ℝ) * h1 -
    ((k : ℝ) - j) * (k.choose j : ℝ) * ((w : ℝ) - j) * ((n : ℝ) - w - j) *
      (w.choose j : ℝ) * ((n - w).choose j : ℝ) * h2 +
    ((k : ℝ) - j) * (k.choose j : ℝ) * ((n : ℝ) + 1 - k - j) *
      ((n + 1 - k).choose j : ℝ) * ((n : ℝ) - w - j) * ((n - w).choose j : ℝ) * h3 +
    ((k : ℝ) - j) * (k.choose j : ℝ) * ((n : ℝ) + 1 - k - j) *
      ((n + 1 - k).choose j : ℝ) * (w.choose (j + 1) : ℝ) * ((j : ℝ) + 1) * h4

private theorem johnsonDiffOp_hahnQNorm {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    johnsonDiffOp n w (hahnQNorm n w k) = C (johnsonEigenval n w k) * hahnQNorm n w k := by
  have hwn : w ≤ n := by omega
  let step : ℕ → Polynomial ℝ := fun j =>
    C (hahnQCoeff n w k (j + 1) * (((w : ℝ) - (j : ℝ)) * (((n : ℝ) - (w : ℝ)) - (j : ℝ)))) *
      binomPoly ℝ j
  rw [hahnQNorm, johnsonDiffOp_sum]
  have hterm : ∑ j ∈ range (k + 1), johnsonDiffOp n w (C (hahnQCoeff n w k j) * binomPoly ℝ j) =
      (∑ j ∈ range (k + 1), C (hahnQCoeff n w k j * johnsonEigenval n w j) * binomPoly ℝ j) +
      ∑ j ∈ range (k + 1), if j = 0 then (0 : Polynomial ℝ) else step (j - 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [johnsonDiffOp_C_mul, johnsonDiffOp_binomPoly n w j hwn, mul_add]
    congr 1
    · rw [← mul_assoc, ← C_mul]
    · rcases j with _ | j
      · simp
      · simp [step, ← mul_assoc]
  have hshift : ∑ j ∈ range (k + 1), (if j = 0 then (0 : Polynomial ℝ) else step (j - 1)) =
      ∑ j ∈ range (k + 1), if j < k then step j else 0 := by
    rw [sum_range_succ', ite_eq_left rfl, add_zero, sum_range_succ, ite_eq_right (lt_irrefl k),
      add_zero]
    exact sum_congr rfl fun j hj => by simp [mem_range.mp hj]
  rw [hterm, hshift, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj)) with rfl | hjlt
  · rw [ite_eq_right (lt_irrefl j), add_zero, ← mul_assoc, ← C_mul,
      mul_comm (johnsonEigenval n w j)]
  · rw [ite_eq_left hjlt, ← add_mul, ← C_add]
    have hcoeff : hahnQCoeff n w k j * johnsonEigenval n w j +
        hahnQCoeff n w k (j + 1) * (((w : ℝ) - j) * ((n : ℝ) - w - j)) =
        johnsonEigenval n w k * hahnQCoeff n w k j := by
      rw [hahnQCoeff_step hjlt hk hw]
      simp only [johnsonEigenval]
      ring
    rw [hcoeff, C_mul, mul_assoc]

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
  have hweight : ∀ i < w,
      hahnWeight n w i * (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ))) =
        hahnWeight n w (i + 1) * ((i : ℝ) + 1) ^ 2 := fun i hi => by
    have h1 := nat_choose_succ_cast w i hi
    have h2 := nat_choose_succ_cast (n - w) i (by omega)
    rw [Nat.cast_sub (by omega : w ≤ n)] at h2
    rw [hahnWeight, hahnWeight]
    linear_combination
      ((n - w).choose i : ℝ) * ((n : ℝ) - w - i) * (-h1) -
        (w.choose (i + 1) : ℝ) * ((i : ℝ) + 1) * h2
  let S (p q : Polynomial ℝ) : ℝ := ∑ i ∈ range (w + 1), hahnWeight n w i * p.eval (i : ℝ) *
    (((w : ℝ) - (i : ℝ)) * ((n : ℝ) - (w : ℝ) - (i : ℝ)) * q.eval ((i : ℝ) + 1))
  let T (p q : Polynomial ℝ) : ℝ := ∑ i ∈ range (w + 1), hahnWeight n w i *
    ((i : ℝ) ^ 2 * p.eval ((i : ℝ) - 1)) * q.eval (i : ℝ)
  have hcross : ∀ p q : Polynomial ℝ, S p q = T p q := fun p q => by
    dsimp only [S, T]
    rw [sum_range_succ, sum_range_succ']
    simp only [sub_self, zero_mul, mul_zero, add_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    refine sum_congr rfl fun i hi => ?_
    push_cast
    rw [show (i : ℝ) + 1 - 1 = (i : ℝ) by ring]
    linear_combination p.eval (i : ℝ) * q.eval ((i : ℝ) + 1) * hweight i (mem_range.mp hi)
  have hdiff :
      (∑ i ∈ range (w + 1),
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
  have hmul : (johnsonEigenval n w ℓ - johnsonEigenval n w k) *
      ∑ i ∈ range (w + 1), hahnWeight n w i *
        (hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w ℓ).eval (i : ℝ) = 0 := by
    have hdiff : ∑ i ∈ range (w + 1), hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
          (C (johnsonEigenval n w ℓ) * hahnQNorm n w ℓ).eval (i : ℝ) -
        ∑ i ∈ range (w + 1), hahnWeight n w i *
          (C (johnsonEigenval n w k) * hahnQNorm n w k).eval (i : ℝ) *
            (hahnQNorm n w ℓ).eval (i : ℝ) = 0 := sub_eq_zero.mpr hsym
    rw [← hdiff]
    sum_ring [eval_mul, eval_C]
  exact (mul_eq_zero.mp hmul).resolve_left (johnsonEigenval_sub_ne_zero (by omega) hne.symm)

private theorem natDegree_sub_leading_le {p q : Polynomial ℝ} {m : ℕ}
    (hp : p.natDegree ≤ m + 1) (hq : q.natDegree = m + 1) (hq_ne : q ≠ 0) :
    (p - C (p.coeff (m + 1) / q.leadingCoeff) * q).natDegree ≤ m := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hgt
  · have htop : q.coeff (m + 1) = q.leadingCoeff := by rw [leadingCoeff, hq]
    simp only [coeff_sub, coeff_C_mul, htop, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq_ne),
      sub_self]
  · have hgt' : m + 1 < N := hgt
    simp [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt'),
      coeff_eq_zero_of_natDegree_lt (hq.symm ▸ hgt')]

/-- Every real polynomial of degree at most `m ≤ w` is a linear combination of
`hahnQNorm n w 0, …, hahnQNorm n w m`. -/
theorem exists_hahnQNorm_linear_comb {n w : ℕ} (hw : 2 * w ≤ n) :
    ∀ (m : ℕ), m ≤ w → ∀ P : Polynomial ℝ, P.natDegree ≤ m →
      ∃ c : ℕ → ℝ, P = ∑ k ∈ range (m + 1), C (c k) * hahnQNorm n w k
  | 0, _, P, hP =>
      ⟨fun _ => P.coeff 0, by simpa using eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hP)⟩
  | m + 1, hm, P, hP => by
      let a : ℝ := P.coeff (m + 1) / (hahnQNorm n w (m + 1)).leadingCoeff
      let R : Polynomial ℝ := P - C a * hahnQNorm n w (m + 1)
      have hR_deg : R.natDegree ≤ m :=
        natDegree_sub_leading_le hP (natDegree_hahnQNorm hm hw) (hahnQNorm_ne_zero hm hw)
      obtain ⟨c, hc⟩ := exists_hahnQNorm_linear_comb hw m (by omega) R hR_deg
      refine ⟨fun k => if k = m + 1 then a else c k, ?_⟩
      rw [sum_range_succ]
      simp only [↓reduceIte]
      have hsum : ∑ k ∈ range (m + 1), C (if k = m + 1 then a else c k) * hahnQNorm n w k = R := by
        rw [hc]
        exact sum_congr rfl fun k hk => by simp [(mem_range.mp hk).ne]
      rw [hsum]
      dsimp only [R]
      ring

/-- Every `hahnQNorm n w k` (`k ≤ w`, `2 * w ≤ n`) is orthogonal to all polynomials of degree
strictly less than `k`. -/
theorem sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n)
    {P : Polynomial ℝ} (hP : P.natDegree < k) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * P.eval (i : ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  · obtain ⟨c, hc⟩ := exists_hahnQNorm_linear_comb hw (k - 1) (by omega) P (by omega)
    rw [hc, Nat.sub_add_cancel hkpos]
    calc ∑ i ∈ range (w + 1), hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
            (∑ r ∈ range k, C (c r) * hahnQNorm n w r).eval (i : ℝ)
        = ∑ r ∈ range k, c r * ∑ i ∈ range (w + 1),
            hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) := by
          sum_ring [eval_sum_hahnQNorm]
      _ = 0 := sum_eq_zero fun r hr => by
          have hrk := mem_range.mp hr
          rw [sum_hahnWeight_mul_hahnQNorm_ne hk (by omega) hw hrk.ne', mul_zero]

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

private theorem sum_hahnWeight_mul_hahnQNorm_sq_pos (n w k : ℕ) :
    0 < ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2 := by
  have h0 : 0 < hahnWeight n w 0 * ((hahnQNorm n w k).eval ((0 : ℕ) : ℝ)) ^ 2 := by simp
  exact h0.trans_le (single_le_sum
    (f := fun i => hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2)
    (fun i _ => mul_nonneg (hahnWeight_nonneg n w i) (sq_nonneg _))
    (mem_range.mpr (Nat.succ_pos w)))

private theorem hahnQNorm_three_term_zero {n w : ℕ} (hw1 : 1 ≤ w) (hw : 2 * w ≤ n) :
    X * hahnQNorm n w 0 =
      C (hahnA n w 0) * hahnQNorm n w 1 + C (hahnB n w 0) * hahnQNorm n w 0 := by
  have h1 : hahnQNorm n w 1 = 1 - C ((n : ℝ) / ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) * X := by
    rw [hahnQNorm, sum_range_succ, sum_range_one]
    simp only [hahnQCoeff, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, div_one,
      mul_one, pow_one, Nat.choose_one_right, show n + 1 - 1 = n by omega, neg_mul, binomPoly_zero,
      binomPoly_one, C_1, Nat.cast_sub (by omega : w ≤ n), neg_div, map_neg]
    ring
  have hc : hahnA n w 0 * ((n : ℝ) / ((w : ℝ) * ((n : ℝ) - (w : ℝ)))) = -1 := by
    have _ : (0 : ℝ) < w := by cast_linarith
    have _ : (0 : ℝ) < (n : ℝ) - w := by cast_linarith
    have _ : (0 : ℝ) < n := by cast_linarith
    simp only [hahnA, Nat.cast_zero, sub_zero, mul_zero]
    field_simp
  rw [hahnQNorm_zero, mul_one, h1, hahnB, hahnC_zero, sub_zero, mul_sub, mul_one,
    ← mul_assoc, ← C_mul, hc]
  simp only [map_neg, C_1]
  ring

private theorem hahnQNorm_eval_one_sub_prev {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1 =
      ((n : ℝ) + 2 - 2 * (k : ℝ)) / ((w : ℝ) * ((n : ℝ) - (w : ℝ))) := by
  have hwn : (w : ℝ) ≠ 0 := by cast_linarith
  have hnw : (n : ℝ) - (w : ℝ) ≠ 0 := by cast_linarith
  rw [hahnQNorm_eval_one (by omega) (by omega), hahnQNorm_eval_one (by omega) (by omega),
    Nat.cast_sub hk1, Nat.cast_one]
  field_simp [hwn, hnw]
  ring

private theorem hahnQNorm_eval_one_diff_ne_zero {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1 ≠ 0 := by
  rw [hahnQNorm_eval_one_sub_prev hk1 hk hw]
  exact div_ne_zero (by cast_linarith) (mul_ne_zero (by cast_linarith) (by cast_linarith))

private theorem hahnA_self (n w : ℕ) : hahnA n w w = 0 := by
  simp [hahnA]

private theorem hahnQNorm_eval_one_recurrence {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).eval 1 =
      hahnA n w k * ((hahnQNorm n w (k + 1)).eval 1 - (hahnQNorm n w k).eval 1) +
        hahnC n w k * ((hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1) := by
  have _ : (0 : ℝ) < w := by cast_linarith
  have _ : (0 : ℝ) < (n : ℝ) - w := by cast_linarith
  rw [hahnQNorm_eval_one_sub_prev hk1 hk hw, hahnC, ite_eq_right (by omega)]
  rcases hk.eq_or_lt with rfl | hklt
  · rw [hahnA_self, zero_mul, zero_add, hahnQNorm_eval_one (by omega) (by omega)]
    set d1 : ℝ := (n : ℝ) + 1 - 2 * k
    set d3 : ℝ := (n : ℝ) + 2 - 2 * k
    have _ : 0 < d1 := by cast_linarith
    have _ : 0 < d3 := by cast_linarith
    field_simp
    dsimp only [d1, d3]
    ring
  · have hdiff1 : (hahnQNorm n w (k + 1)).eval 1 - (hahnQNorm n w k).eval 1 =
        -(((n : ℝ) - 2 * k) / ((w : ℝ) * ((n : ℝ) - w))) := by
      have h := hahnQNorm_eval_one_sub_prev (n := n) (w := w) (k := k + 1) (by omega) hklt hw
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
      linear_combination -h
    rw [hdiff1, hahnQNorm_eval_one (by omega) (by omega), hahnA]
    set d1 : ℝ := (n : ℝ) + 1 - 2 * k
    set d2 : ℝ := (n : ℝ) - 2 * k
    set d3 : ℝ := (n : ℝ) + 2 - 2 * k
    have _ : 0 < d1 := by cast_linarith
    have _ : 0 < d2 := by cast_linarith
    have _ : 0 < d3 := by cast_linarith
    field_simp
    dsimp only [d1, d2, d3]
    ring

/-- Solving for the diagonal and backward three-term coefficients `(b, c)` from evaluations at `0`
and `1`, once the forward coefficient `a = hahnA n w k` is known. -/
private theorem hahnQNorm_three_term_bc {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    {b c : ℝ} (h0 : hahnA n w k + b + c = 0)
    (h1 : (hahnQNorm n w k).eval 1 =
      hahnA n w k * (hahnQNorm n w (k + 1)).eval 1 + b * (hahnQNorm n w k).eval 1 +
        c * (hahnQNorm n w (k - 1)).eval 1) :
    c = hahnC n w k ∧ b = hahnB n w k := by
  have hmul : (c - hahnC n w k) * ((hahnQNorm n w (k - 1)).eval 1 - (hahnQNorm n w k).eval 1) =
      0 := by
    linear_combination -h1 - (hahnQNorm n w k).eval 1 * h0 + hahnQNorm_eval_one_recurrence hk1 hk hw
  have hc : c = hahnC n w k :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hahnQNorm_eval_one_diff_ne_zero hk1 hk hw))
  refine ⟨hc, ?_⟩
  rw [hahnB]
  linarith only [h0, hc]

/-- In any Hahn expansion of `X * q_k` on the discrete grid `0 ≤ i ≤ w`, all coefficients of
degree `r < k - 1` vanish by discrete orthogonality. -/
private theorem hahnQNorm_X_mul_coeff_eq_zero {n w k M r : ℕ} (hk : k ≤ w) (hM : M ≤ w)
    (hr : r ≤ M) (hrk : r < k - 1) (hw : 2 * w ≤ n) {c : ℕ → ℝ}
    (hf : ∀ i ∈ range (w + 1), (i : ℝ) * (hahnQNorm n w k).eval (i : ℝ) =
      ∑ m ∈ range (M + 1), c m * (hahnQNorm n w m).eval (i : ℝ)) :
    c r = 0 := by
  have horth : ∑ i ∈ range (w + 1), hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
      (hahnQNorm n w r).eval (i : ℝ) = 0 :=
    (sum_congr rfl fun i _ => by
      simp only [eval_mul, eval_X]
      ring).trans (sum_hahnWeight_mul_hahnQNorm_mul_poly_eq_zero (P := X * hahnQNorm n w r) hk hw
        (by
          have : (hahnQNorm n w r).natDegree = r := by grind
          nat_degree))
  have hinner : ∑ i ∈ range (w + 1), hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
      (hahnQNorm n w r).eval (i : ℝ) =
      c r * ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w r).eval (i : ℝ)) ^ 2 := by
    have h1 : ∑ i ∈ range (w + 1), hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
          (hahnQNorm n w r).eval (i : ℝ) =
        ∑ m ∈ range (M + 1), c m * ∑ i ∈ range (w + 1), hahnWeight n w i *
          (hahnQNorm n w m).eval (i : ℝ) * (hahnQNorm n w r).eval (i : ℝ) := by
      rw [sum_congr rfl fun i hi => by rw [hf i hi]]
      sum_ring
    rw [h1, sum_eq_single r]
    · sum_ring
    · intro m hm hmr
      have := mem_range.mp hm
      rw [sum_hahnWeight_mul_hahnQNorm_ne (by omega) (by omega) hw hmr, mul_zero]
    · exact fun h => absurd (mem_range.mpr (by omega)) h
  rw [horth] at hinner
  exact (mul_eq_zero.mp hinner.symm).resolve_right (sum_hahnWeight_mul_hahnQNorm_sq_pos n w r).ne'

private theorem hahnQNorm_leadingCoeff_ratio {n w k : ℕ} (hk : k < w) (hw : 2 * w ≤ n) :
    hahnA n w k * (hahnQNorm n w (k + 1)).leadingCoeff = (hahnQNorm n w k).leadingCoeff := by
  rw [leadingCoeff_hahnQNorm hk hw, leadingCoeff_hahnQNorm hk.le hw, hahnA]
  have h1 := nat_choose_succ_cast w k hk
  have h2 := nat_choose_succ_cast (n - w) k (by omega)
  have h3 := nat_choose_succ_cast (n - k) k (by omega)
  have h4 := nat_choose_succ_left_cast (n - k) k (by omega)
  rw [Nat.cast_sub (by omega : w ≤ n)] at h2
  rw [Nat.cast_sub (by omega : k ≤ n)] at h3 h4
  rw [show n - k + 1 = n + 1 - k by omega] at h4
  set d1 : ℝ := (n : ℝ) + 1 - 2 * k
  set d2 : ℝ := (n : ℝ) - 2 * k
  have _ : 0 < d1 := by cast_linarith
  have _ : 0 < d2 := by cast_linarith
  have _ := choose_cast_pos hk.le
  have _ := choose_cast_pos (show k ≤ n - w by omega)
  have _ := choose_cast_pos hk
  have _ := choose_cast_pos (show k + 1 ≤ n - w by omega)
  have _ : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [show n + 1 - (k + 1) = n - k by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  field_simp
  dsimp only [d1, d2]
  linear_combination
    -((n : ℝ) + 1 - k) * ((n - k).choose (k + 1) : ℝ) * ((n : ℝ) - w - k) * ((n - w).choose k : ℝ) *
        h1 -
    ((n : ℝ) + 1 - k) * ((n - k).choose (k + 1) : ℝ) * (w.choose (k + 1) : ℝ) * ((k : ℝ) + 1) * h2 +
    ((n : ℝ) + 1 - k) * (w.choose (k + 1) : ℝ) * ((n - w).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * h3 -
    ((n : ℝ) - 2 * k) * (w.choose (k + 1) : ℝ) * ((n - w).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * h4

private theorem hahnQNorm_three_term {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w) (hw : 2 * w ≤ n) :
    X * hahnQNorm n w k =
      C (hahnA n w k) * hahnQNorm n w (k + 1) +
        C (hahnB n w k) * hahnQNorm n w k +
        C (hahnC n w k) * hahnQNorm n w (k - 1) := by
  have hdeg : (X * hahnQNorm n w k).natDegree ≤ k + 1 := by
    have : (hahnQNorm n w k).natDegree = k := by grind
    nat_degree
  obtain ⟨c, hc⟩ := exists_hahnQNorm_linear_comb hw (k + 1) hk (X * hahnQNorm n w k) hdeg
  have hcr : ∀ r < k - 1, c r = 0 := fun r hr =>
    hahnQNorm_X_mul_coeff_eq_zero hk.le hk (by omega) hr hw fun i _ => by
      simpa [eval_sum_hahnQNorm] using congrArg (eval (i : ℝ)) hc
  have h3 : X * hahnQNorm n w k =
      C (c (k + 1)) * hahnQNorm n w (k + 1) + C (c k) * hahnQNorm n w k +
        C (c (k - 1)) * hahnQNorm n w (k - 1) := by
    rw [hc, sum_range_succ, sum_range_succ, ← Nat.sub_add_cancel hk1, sum_range_succ,
      Nat.sub_add_cancel hk1,
      sum_eq_zero fun r hr => by rw [hcr r (mem_range.mp hr), C_0, zero_mul], zero_add]
    ring
  have hc_top : c (k + 1) = hahnA n w k := by
    have hlc := congrArg (fun p => p.coeff (k + 1)) h3
    simp only [coeff_X_mul, coeff_add, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (show (hahnQNorm n w k).natDegree < k + 1 by grind),
      coeff_eq_zero_of_natDegree_lt (show (hahnQNorm n w (k - 1)).natDegree < k + 1 by grind),
      mul_zero, add_zero] at hlc
    rw [show (hahnQNorm n w k).coeff k = (hahnQNorm n w k).leadingCoeff by
        rw [leadingCoeff, natDegree_hahnQNorm hk.le hw],
      show (hahnQNorm n w (k + 1)).coeff (k + 1) = (hahnQNorm n w (k + 1)).leadingCoeff by
        rw [leadingCoeff, natDegree_hahnQNorm hk hw]] at hlc
    exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr (hahnQNorm_ne_zero hk hw))
      (hlc.symm.trans (hahnQNorm_leadingCoeff_ratio hk hw).symm)
  obtain ⟨hc_bot, hc_mid⟩ := hahnQNorm_three_term_bc (b := c k) (c := c (k - 1)) hk1 hk.le hw
    (by
      have he0 := congrArg (eval 0) h3
      simp only [eval_mul, eval_X, eval_add, eval_C, hahnQNorm_eval_zero, mul_one, hc_top] at he0
      linarith only [he0])
    (by simpa only [eval_mul, eval_X, one_mul, eval_add, eval_C, hc_top] using congrArg (eval 1) h3)
  rw [h3, hc_top, hc_mid, hc_bot]

private theorem sum_hahnWeight (n w : ℕ) (hw : w ≤ n) :
    ∑ i ∈ range (w + 1), hahnWeight n w i = (n.choose w : ℝ) := by
  have hvan := Nat.add_choose_eq w (n - w) w
  rw [Nat.add_sub_of_le hw, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hvan
  have hnat : ∑ i ∈ range (w + 1), w.choose i * (n - w).choose i = n.choose w := by
    rw [hvan, ← sum_range_reflect (fun i => w.choose i * (n - w).choose (w - i)) (w + 1)]
    refine sum_congr rfl fun i hi => ?_
    have hiw : i ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [show w + 1 - 1 - i = w - i by omega, Nat.sub_sub_self hiw, Nat.choose_symm hiw]
  simpa only [hahnWeight, Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) hnat

private theorem hahnMult_succ_mul_hahnC {n w k : ℕ} (hk : k < w) (hw : 2 * w ≤ n) :
    hahnMult n (k + 1) * hahnC n w (k + 1) = hahnMult n k * hahnA n w k := by
  set d1 : ℝ := (n : ℝ) + 1 - 2 * (k : ℝ) with hd1_def
  set d2 : ℝ := (n : ℝ) - 2 * (k : ℝ) with hd2_def
  set d3 : ℝ := (n : ℝ) - 1 - 2 * (k : ℝ) with hd3_def
  set n1k : ℝ := (n : ℝ) + 1 - (k : ℝ)
  have hd1 : 0 < d1 := by cast_linarith
  have hd2 : 0 < d2 := by cast_linarith
  have hd3 : 0 < d3 := by cast_linarith
  have hn1k : 0 < n1k := by cast_linarith
  have hnat1 := nat_choose_succ_cast n k (by omega)
  have hm2 : hahnMult n (k + 1) * ((k : ℝ) + 1) = d3 * (n.choose k : ℝ) := by
    rw [hahnMult, ite_eq_right (by omega), Nat.add_sub_cancel, sub_mul]
    linear_combination hnat1 - (n.choose k : ℝ) * hd3_def
  rw [hahnMult_eq_choose (by omega : k ≤ n), hahnC, ite_eq_right (by omega), hahnA]
  push_cast
  rw [show (n : ℝ) + 2 - 2 * ((k : ℝ) + 1) = d2 by linarith,
    show (n : ℝ) + 1 - 2 * ((k : ℝ) + 1) = d3 by linarith]
  change _ * (-(((k : ℝ) + 1) * _ * _) / (d2 * d3)) = d1 / n1k * _ * (-(n1k * _ * _) / (d1 * d2))
  field_simp
  linear_combination -((w : ℝ) - k) * ((n : ℝ) - w - k) * hm2

private theorem hahnQNorm_three_term_eval_self {n w : ℕ} (hw : 2 * w ≤ n)
    {i : ℕ} (hi : i ≤ w) :
    (i : ℝ) * (hahnQNorm n w w).eval (i : ℝ) =
      hahnB n w w * (hahnQNorm n w w).eval (i : ℝ) +
        hahnC n w w * (hahnQNorm n w (w - 1)).eval (i : ℝ) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw1
  · simp [Nat.le_zero.mp hi, hahnB, hahnA]
  have hV_ne : binomPoly ℝ (w + 1) ≠ 0 := fun h0 =>
    Nat.factorial_ne_zero _ (by simpa [h0] using (leadingCoeff_binomPoly (K := ℝ) (w + 1)).symm)
  let P : Polynomial ℝ := X * hahnQNorm n w w -
    C ((X * hahnQNorm n w w).coeff (w + 1) / (binomPoly ℝ (w + 1)).leadingCoeff) *
      binomPoly ℝ (w + 1)
  obtain ⟨d, hd⟩ := exists_hahnQNorm_linear_comb hw w le_rfl P
    (natDegree_sub_leading_le
      (by
        have : (hahnQNorm n w w).natDegree = w := by grind
        nat_degree)
      (natDegree_binomPoly (w + 1)) hV_ne)
  have hP_eval : ∀ j ∈ range (w + 1), (j : ℝ) * (hahnQNorm n w w).eval (j : ℝ) =
      ∑ m ∈ range (w + 1), d m * (hahnQNorm n w m).eval (j : ℝ) := fun j hj => by
    have hPe : P.eval (j : ℝ) = (j : ℝ) * (hahnQNorm n w w).eval (j : ℝ) := by
      simp [P, eval_binomPoly_natCast_of_charZero, Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
    rw [← hPe, hd, eval_sum_hahnQNorm]
  have hd_zero : ∀ r < w - 1, d r = 0 := fun r hr =>
    hahnQNorm_X_mul_coeff_eq_zero le_rfl le_rfl (by omega) hr hw hP_eval
  have hP_two : ∀ j ∈ range (w + 1), (j : ℝ) * (hahnQNorm n w w).eval (j : ℝ) =
      d w * (hahnQNorm n w w).eval (j : ℝ) + d (w - 1) * (hahnQNorm n w (w - 1)).eval (j : ℝ) :=
    fun j hj => by
      rw [hP_eval j hj, sum_range_succ, ← Nat.sub_add_cancel hw1, sum_range_succ,
        Nat.sub_add_cancel hw1,
        sum_eq_zero fun r hr => by rw [hd_zero r (mem_range.mp hr), zero_mul], zero_add]
      ring
  obtain ⟨hdc, hdb⟩ := hahnQNorm_three_term_bc (b := d w) hw1 le_rfl hw
    (by
      have := hP_two 0 (mem_range.mpr (Nat.succ_pos w))
      simp only [Nat.cast_zero, hahnQNorm_eval_zero, mul_one] at this
      rw [hahnA_self]
      linarith)
    (by
      have := hP_two 1 (mem_range.mpr (by omega))
      rw [hahnA_self, zero_mul, zero_add]
      simpa only [Nat.cast_one, one_mul] using this)
  simpa [hdb, hdc] using hP_two i (mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem sum_hahnWeight_mul_X_mul_hahnQNorm_eq_hahnC_mul_sq {n w k : ℕ} (hk : k < w)
    (hw : 2 * w ≤ n) :
    ∑ i ∈ range (w + 1),
        hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
          (hahnQNorm n w (k + 1)).eval (i : ℝ) =
      hahnC n w (k + 1) *
        ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2 := by
  let q2 : Polynomial ℝ := if k + 1 < w then hahnQNorm n w (k + 2) else 0
  have hev : ∀ i ∈ range (w + 1),
      (i : ℝ) * (hahnQNorm n w (k + 1)).eval (i : ℝ) =
        hahnA n w (k + 1) * q2.eval (i : ℝ) +
          hahnB n w (k + 1) * (hahnQNorm n w (k + 1)).eval (i : ℝ) +
          hahnC n w (k + 1) * (hahnQNorm n w k).eval (i : ℝ) := fun i hi => by
    dsimp only [q2]
    split_ifs with hlt
    · simpa [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
        congrArg (eval (i : ℝ)) (hahnQNorm_three_term (Nat.succ_pos k) hlt hw)
    · have hkw : k + 1 = w := by omega
      simpa [← hkw] using
        hahnQNorm_three_term_eval_self hw (Nat.lt_succ_iff.mp (mem_range.mp hi))
  have h1 : ∑ i ∈ range (w + 1), hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
        (hahnQNorm n w (k + 1)).eval (i : ℝ) =
      hahnA n w (k + 1) * (∑ i ∈ range (w + 1), hahnWeight n w i * q2.eval (i : ℝ) *
          (hahnQNorm n w k).eval (i : ℝ)) +
        hahnB n w (k + 1) * (∑ i ∈ range (w + 1), hahnWeight n w i *
          (hahnQNorm n w (k + 1)).eval (i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) +
        hahnC n w (k + 1) * (∑ i ∈ range (w + 1), hahnWeight n w i *
          ((hahnQNorm n w k).eval (i : ℝ)) ^ 2) := by
    rw [show ∑ i ∈ range (w + 1), hahnWeight n w i * ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) *
        (hahnQNorm n w (k + 1)).eval (i : ℝ) =
      ∑ i ∈ range (w + 1), hahnWeight n w i * (hahnQNorm n w k).eval (i : ℝ) *
        ((i : ℝ) * (hahnQNorm n w (k + 1)).eval (i : ℝ)) by sum_ring,
      sum_congr rfl fun i hi => by rw [hev i hi]]
    sum_ring
  have ha0 : ∑ i ∈ range (w + 1), hahnWeight n w i * q2.eval (i : ℝ) *
      (hahnQNorm n w k).eval (i : ℝ) = 0 := by
    dsimp only [q2]
    split_ifs with hlt
    · exact sum_hahnWeight_mul_hahnQNorm_ne hlt hk.le hw (by omega)
    · simp
  rw [h1, ha0, sum_hahnWeight_mul_hahnQNorm_ne hk hk.le hw (by omega)]
  ring

/-- Discrete squared norm of `hahnQNorm n w k`:
`∑_{i ≤ w} v_i(n, w) q_k(i; n, w)² = C(n, w) / μ_k(n)`. -/
theorem sum_hahnWeight_mul_hahnQNorm_sq {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    ∑ i ∈ range (w + 1), hahnWeight n w i * ((hahnQNorm n w k).eval (i : ℝ)) ^ 2 =
      (n.choose w : ℝ) / hahnMult n k := by
  induction k with
  | zero => simp [sum_hahnWeight n w (by omega)]
  | succ k ih =>
      have hk_lt : k < w := hk
      have hrec : ∀ i : ℕ, (i : ℝ) * (hahnQNorm n w k).eval (i : ℝ) =
          hahnA n w k * (hahnQNorm n w (k + 1)).eval (i : ℝ) +
            hahnB n w k * (hahnQNorm n w k).eval (i : ℝ) +
            hahnC n w k * (hahnQNorm n w (k - 1)).eval (i : ℝ) := fun i => by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simpa using congrArg (eval (i : ℝ)) (hahnQNorm_three_term_zero (by omega) hw)
        · simpa using congrArg (eval (i : ℝ)) (hahnQNorm_three_term hkpos hk_lt hw)
      have hsq : hahnA n w k * ∑ i ∈ range (w + 1),
            hahnWeight n w i * ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2 =
          hahnC n w (k + 1) * ((n.choose w : ℝ) / hahnMult n k) := by
        rw [← ih hk_lt.le, ← sum_hahnWeight_mul_X_mul_hahnQNorm_eq_hahnC_mul_sq hk_lt hw]
        have h1 : ∑ i ∈ range (w + 1), hahnWeight n w i *
              ((i : ℝ) * (hahnQNorm n w k).eval (i : ℝ)) * (hahnQNorm n w (k + 1)).eval (i : ℝ) =
            hahnA n w k * (∑ i ∈ range (w + 1), hahnWeight n w i *
                ((hahnQNorm n w (k + 1)).eval (i : ℝ)) ^ 2) +
              hahnB n w k * (∑ i ∈ range (w + 1), hahnWeight n w i *
                (hahnQNorm n w k).eval (i : ℝ) * (hahnQNorm n w (k + 1)).eval (i : ℝ)) +
              hahnC n w k * (∑ i ∈ range (w + 1), hahnWeight n w i *
                (hahnQNorm n w (k - 1)).eval (i : ℝ) * (hahnQNorm n w (k + 1)).eval (i : ℝ)) := by
          sum_ring [hrec]
        rw [h1, sum_hahnWeight_mul_hahnQNorm_ne hk_lt.le hk hw (Nat.lt_succ_self k).ne,
          sum_hahnWeight_mul_hahnQNorm_ne (by omega) hk hw (by omega)]
        ring
      have hA_ne : hahnA n w k ≠ 0 := by grind
      have hm_ne : hahnMult n k ≠ 0 := by grind
      have hm1_ne : hahnMult n (k + 1) ≠ 0 := by grind
      have hrel := hahnMult_succ_mul_hahnC hk_lt hw
      field_simp at hsq ⊢
      refine mul_right_cancel₀ (mul_ne_zero hA_ne hm_ne) ?_
      linear_combination hahnMult n (k + 1) * hsq + (n.choose w : ℝ) * hrel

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
  three_term_zero := fun hw1 => hahnQNorm_three_term_zero hw1 hw
  three_term := fun _ hk1 hk => hahnQNorm_three_term hk1 hk hw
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
