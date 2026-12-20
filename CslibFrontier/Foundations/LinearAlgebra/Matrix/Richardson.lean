/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CoinStep
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PowPerturbation
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Ring.GeomSum

/-!
# Preconditioned Richardson iteration and layered Neumann-series error reduction

Given a square matrix `A` and an approximate inverse (preconditioner) `B`, the `k`-th
*preconditioned Richardson iterate* is the truncated Neumann expansion
`richardsonRight A B k = B * ∑ j < k, (1 - A * B) ^ j`, which equals the left-preconditioned form
`richardsonLeft A B k = (∑ j < k, (1 - B * A) ^ j) * B` over any ring
(`Matrix.richardsonRight_eq_left`). Its exact residual satisfies
`1 - A * richardsonRight A B k = (1 - A * B) ^ k` (`Matrix.one_sub_mul_richardsonRight`), so
whenever `A` is invertible, `A⁻¹ - richardsonRight A B k = A⁻¹ * (1 - A * B) ^ k` and
`A⁻¹ - richardsonLeft A B k = (1 - B * A) ^ k * A⁻¹` (`Matrix.inv_sub_richardsonRight`,
`Matrix.inv_sub_richardsonLeft`).

In explicit row-sum (`∞`-operator) norm, a residual bound `∀ i, ∑ j, |(1 - A * B) i j| ≤ η`
contracts geometrically to `C * η ^ k` when every row of `A⁻¹` has absolute sum at most `C`
(`Matrix.sum_abs_inv_sub_richardson_le`). For a nonnegative substochastic nilpotent matrix `M`
(`M ^ N = 0`), `(1 - M)⁻¹ = ∑ t < N, M ^ t` has every row sum at most `N`
(`Matrix.sum_abs_inv_one_sub_le`), giving `‖(1 - M)⁻¹ - R_k‖_∞ ≤ N * η ^ k`
(`Matrix.sum_abs_inv_one_sub_sub_richardson_le`).

For a layered substochastic transition sequence `M : Fin L → Matrix S S ℝ` on `Fin (L + 1) × S`
(`Matrix.layeredStepMatrix`), the inverse `(1 - layeredStepMatrix M)⁻¹` has `(a, b)`-block equal
to the ordered product `intervalProd M a b = M_a * … * M_{b - 1}` for `a ≤ b`
(`Matrix.inv_one_sub_layeredStepMatrix`). Any block-upper-triangular preconditioner `B` with
identity diagonal blocks and blockwise `∞`-norm error at most `ε₀` has strictly
block-upper-triangular residuals bounded in `∞`-norm by `2 * L * ε₀`
(`Matrix.sum_abs_leftResidual_layered_le`), and the left-preconditioned factorization removes the
ambient `(L + 1)` factor on every individual block:
`∑ t, |intervalProd M a b s t - R_k (a, s) (b, t)| ≤ (2 * L * ε₀) ^ k`
(`Matrix.sum_abs_intervalProd_sub_richardson_le`). Expanding the `(0, L)`-block over strictly
increasing cutpoint tuples `CutTuple L j` (`Matrix.richardsonRight_layered_zero_last_eq_sum`)
drives the weighted pseudorandom generator error-reduction construction of
[ChattopadhyayLiao2020], [Hoza2021], and [Hoza2022].

Cross-reference: `CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.HittingSet`
defines a specialized real-matrix right-only Richardson iterate (`richardsonApprox`) and a
`Finset.sup'` row-`ℓ₁` norm (`matrixRowL1Norm`, requiring `[Nonempty ι]`) coupled to Cheng–Hoza
local consistency. This foundational module works over an arbitrary `Ring` with both right- and
left-preconditioned iterates, avoids `[Nonempty ι]` via explicit universal row-sum hypotheses, and
develops the layered block-upper-triangular cutpoint expansion needed for weighted PRGs.

## Main definitions

* `Matrix.richardsonRight`, `Matrix.richardsonLeft`: right- and left-preconditioned Richardson
  iterates.
* `Matrix.layeredStepMatrix`, `Matrix.intervalProd`, `Matrix.blockUpperMatrix`: layered
  transition matrices, interval transition products, and block-upper-triangular preconditioners.
* `Matrix.CutTuple`, `Matrix.cutBlockProd`: strictly increasing cutpoint tuples and ordered
  residual block products.

## Main results

* `Matrix.richardsonRight_eq_left`, `Matrix.one_sub_mul_richardsonRight`,
  `Matrix.inv_sub_richardsonRight`, `Matrix.inv_sub_richardsonLeft`: exact ring-level Richardson
  identities.
* `Matrix.sum_abs_inv_sub_richardson_le`, `Matrix.sum_abs_inv_one_sub_sub_richardson_le`:
  geometric `∞`-norm error contraction for general invertible and nilpotent substochastic systems.
* `Matrix.inv_one_sub_layeredStepMatrix`: exact block inversion of a layered transition matrix.
* `Matrix.sum_abs_intervalProd_sub_richardson_le`: sharp `(2 * L * ε₀) ^ k` block-by-block
  contraction without an extra `L + 1` factor.
* `Matrix.richardsonRight_layered_zero_last_eq_sum`, `Matrix.card_cutTuple`: exact cutpoint-tuple
  expansion of the `(0, L)`-block and its binomial count `L.choose j`.

## References

* [E. Chattopadhyay and J.-J. Liao, *Optimal Error Pseudodistributions for Read-Once Branching
  Programs*][ChattopadhyayLiao2020]
* [W. M. Hoza, *Better Pseudodistributions and Derandomization for Space-Bounded
  Computation*][Hoza2021]
* [W. M. Hoza, *Recent Progress on Derandomizing Space-Bounded Computation*][Hoza2022]
-/

public section

namespace Matrix

open Finset Cslib.ForMathlib.Matrix

/-! ### Exact algebraic Richardson identities -/

section Algebraic

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- The `k`-th right-preconditioned Richardson iterate `B * ∑ j < k, (1 - A * B) ^ j`. -/
@[expose] def richardsonRight (A B : Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  B * ∑ j ∈ range k, (1 - A * B) ^ j

/-- The `k`-th left-preconditioned Richardson iterate `(∑ j < k, (1 - B * A) ^ j) * B`. -/
@[expose] def richardsonLeft (A B : Matrix ι ι R) (k : ℕ) : Matrix ι ι R :=
  (∑ j ∈ range k, (1 - B * A) ^ j) * B

@[simp] theorem richardsonRight_zero (A B : Matrix ι ι R) :
    richardsonRight A B 0 = 0 := by
  simp only [richardsonRight, range_zero, sum_empty, mul_zero]

@[simp] theorem richardsonLeft_zero (A B : Matrix ι ι R) :
    richardsonLeft A B 0 = 0 := by
  simp only [richardsonLeft, range_zero, sum_empty, zero_mul]

/-- Intertwining of left and right residuals across `B`. -/
theorem mul_one_sub_mul_pow (A B : Matrix ι ι R) (j : ℕ) :
    B * (1 - A * B) ^ j = (1 - B * A) ^ j * B :=
  (show SemiconjBy B (1 - A * B) (1 - B * A) by
    simp only [SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_assoc]).pow_right j

/-- The right- and left-preconditioned Richardson iterates are identically equal. -/
theorem richardsonRight_eq_left (A B : Matrix ι ι R) (k : ℕ) :
    richardsonRight A B k = richardsonLeft A B k := by
  simp only [richardsonRight, richardsonLeft, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_one_sub_mul_pow A B j

/-- Additive recurrence for the right Richardson iterate. -/
theorem richardsonRight_succ (A B : Matrix ι ι R) (k : ℕ) :
    richardsonRight A B (k + 1) = richardsonRight A B k + B * (1 - A * B) ^ k := by
  simp only [richardsonRight, sum_range_succ, mul_add]

/-- Iterative fixed-point step `R_{k+1} = B + R_k * (1 - A * B)`. -/
theorem richardsonRight_succ_eq_add_mul (A B : Matrix ι ι R) (k : ℕ) :
    richardsonRight A B (k + 1) = B + richardsonRight A B k * (1 - A * B) := by
  simp only [richardsonRight, sum_range_succ', pow_zero, mul_add, mul_one, Matrix.mul_assoc]
  rw [add_comm, Finset.sum_mul]
  simp only [pow_succ]

/-- **Exact right residual identity**: `1 - A * R_k = (1 - A * B) ^ k`. -/
theorem one_sub_mul_richardsonRight (A B : Matrix ι ι R) (k : ℕ) :
    1 - A * richardsonRight A B k = (1 - A * B) ^ k := by
  cases k with
  | zero => simp only [richardsonRight_zero, mul_zero, sub_zero, pow_zero]
  | succ k =>
    have h := mul_neg_geom_sum (1 - A * B) (k + 1)
    rw [sub_sub_cancel] at h
    rw [richardsonRight, ← Matrix.mul_assoc, h, sub_sub_cancel]

/-- **Exact left residual identity**: `1 - L_k * A = (1 - B * A) ^ k`. -/
theorem one_sub_richardsonLeft_mul (A B : Matrix ι ι R) (k : ℕ) :
    1 - richardsonLeft A B k * A = (1 - B * A) ^ k := by
  cases k with
  | zero => simp only [richardsonLeft_zero, zero_mul, sub_zero, pow_zero]
  | succ k =>
    have h := geom_sum_mul_neg (1 - B * A) (k + 1)
    rw [sub_sub_cancel] at h
    rw [richardsonLeft, Matrix.mul_assoc, h, sub_sub_cancel]

/-- Exact error formula given any left inverse `Ainv` of `A`:
`Ainv - R_k = Ainv * (1 - A * B) ^ k`. -/
theorem leftInv_sub_richardsonRight {A Ainv : Matrix ι ι R} (hinv : Ainv * A = 1)
    (B : Matrix ι ι R) (k : ℕ) :
    Ainv - richardsonRight A B k = Ainv * (1 - A * B) ^ k := by
  rw [← one_sub_mul_richardsonRight A B k, mul_sub, mul_one, ← Matrix.mul_assoc, hinv, one_mul]

/-- Exact error formula given any right inverse `Ainv` of `A`:
`Ainv - L_k = (1 - B * A) ^ k * Ainv`. -/
theorem rightInv_sub_richardsonLeft {A Ainv : Matrix ι ι R} (hinv : A * Ainv = 1)
    (B : Matrix ι ι R) (k : ℕ) :
    Ainv - richardsonLeft A B k = (1 - B * A) ^ k * Ainv := by
  rw [← one_sub_richardsonLeft_mul A B k, sub_mul, one_mul, Matrix.mul_assoc, hinv, mul_one]

end Algebraic

section CommRingInv

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Exact inverse error (right form)** for a nonsingular matrix `A`:
`A⁻¹ - richardsonRight A B k = A⁻¹ * (1 - A * B) ^ k`. -/
theorem inv_sub_richardsonRight {A : Matrix ι ι R} (hA : IsUnit A.det) (B : Matrix ι ι R) (k : ℕ) :
    A⁻¹ - richardsonRight A B k = A⁻¹ * (1 - A * B) ^ k :=
  leftInv_sub_richardsonRight (nonsing_inv_mul A hA) B k

/-- **Exact inverse error (left form)** for a nonsingular matrix `A`:
`A⁻¹ - richardsonLeft A B k = (1 - B * A) ^ k * A⁻¹`. -/
theorem inv_sub_richardsonLeft {A : Matrix ι ι R} (hA : IsUnit A.det) (B : Matrix ι ι R) (k : ℕ) :
    A⁻¹ - richardsonLeft A B k = (1 - B * A) ^ k * A⁻¹ :=
  rightInv_sub_richardsonLeft (mul_nonsing_inv A hA) B k

/-- If `M ^ N = 0`, then `1 - M` has determinant a unit (hence `1 - M` is invertible). -/
theorem isUnit_det_one_sub_of_pow_eq_zero {M : Matrix ι ι R} {N : ℕ} (hM : M ^ N = 0) :
    IsUnit (1 - M).det :=
  isUnit_iff_exists_inv.mpr ⟨(∑ t ∈ range N, M ^ t).det, by
    rw [← det_mul, mul_neg_geom_sum, hM, sub_zero, det_one]⟩

end CommRingInv

/-! ### Explicit `∞`-operator-norm (row-sum) contraction -/

section RowNorm

/-- Submultiplicativity of the row-`ℓ₁` (`∞`-operator) matrix norm. -/
theorem sum_abs_mul_le {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    {X : Matrix ι κ ℝ} {Y : Matrix κ μ ℝ} {c₁ c₂ : ℝ}
    (hc₂ : 0 ≤ c₂) (hX : ∀ i, ∑ k, |X i k| ≤ c₁) (hY : ∀ k, ∑ j, |Y k j| ≤ c₂) (i : ι) :
    ∑ j, |(X * Y) i j| ≤ c₁ * c₂ := by
  calc ∑ j, |(X * Y) i j|
      ≤ ∑ j, ∑ k, |X i k * Y k j| := Finset.sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = ∑ k, |X i k| * ∑ j, |Y k j| := by sum_ring [abs_mul]
    _ ≤ (∑ k, |X i k|) * c₂ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hY k) (abs_nonneg _)
    _ ≤ c₁ * c₂ := mul_le_mul_of_nonneg_right (hX i) hc₂

/-- Applying a matrix with row-`ℓ₁` norm at most `δ` to a vector in `[-1, 1]` yields entries of
magnitude at most `δ`. -/
theorem abs_mulVec_le_of_sum_abs_le {ι κ : Type*} [Fintype κ]
    {X : Matrix ι κ ℝ} {v : κ → ℝ} {δ : ℝ}
    (hX : ∀ i, ∑ j, |X i j| ≤ δ) (hv : ∀ j, |v j| ≤ 1) (i : ι) :
    |(X *ᵥ v) i| ≤ δ := by
  calc |(X *ᵥ v) i|
      ≤ ∑ j, |X i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |X i j| := Finset.sum_le_sum fun j _ => by
        simpa only [abs_mul] using mul_le_of_le_one_right (abs_nonneg _) (hv j)
    _ ≤ δ := hX i

variable {ι : Type*} [Fintype ι]

/-- Every row of the identity matrix has `ℓ₁` norm `1`. -/
theorem sum_abs_one_apply {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    [DecidableEq ι] (i : ι) :
    ∑ j : ι, |(1 : Matrix ι ι R) i j| = 1 := by
  simp only [Matrix.one_apply, apply_ite abs, abs_one, abs_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Power contraction in the row-`ℓ₁` (`∞`-operator) norm: `‖E ^ k‖_∞ ≤ η ^ k`. -/
theorem sum_abs_pow_le [DecidableEq ι] {E : Matrix ι ι ℝ} {η : ℝ}
    (hE : ∀ i, ∑ j, |E i j| ≤ η) (k : ℕ) (i : ι) :
    ∑ j, |(E ^ k) i j| ≤ η ^ k := by
  have hη : 0 ≤ η := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hE i)
  induction k generalizing i with
  | zero => simp only [pow_zero, sum_abs_one_apply, le_refl]
  | succ k ih => simpa only [pow_succ'] using sum_abs_mul_le (pow_nonneg hη k) hE ih i

/-- **General preconditioned Richardson `∞`-norm contraction**: if `A` is invertible with
`‖A⁻¹‖_∞ ≤ C` and preconditioner `B` satisfies `‖1 - A * B‖_∞ ≤ η`, then
`‖A⁻¹ - richardsonRight A B k‖_∞ ≤ C * η ^ k`. -/
theorem sum_abs_inv_sub_richardson_le [DecidableEq ι] {A B : Matrix ι ι ℝ} {C η : ℝ}
    (hA : IsUnit A.det)
    (hInv : ∀ i, ∑ j, |A⁻¹ i j| ≤ C)
    (hRes : ∀ i, ∑ j, |(1 - A * B) i j| ≤ η) (k : ℕ) (i : ι) :
    ∑ j, |(A⁻¹ - richardsonRight A B k) i j| ≤ C * η ^ k := by
  have hη : 0 ≤ η := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hRes i)
  rw [inv_sub_richardsonRight hA B k]
  exact sum_abs_mul_le (pow_nonneg hη k) hInv (sum_abs_pow_le hRes k) i

/-- **Neumann-series `∞`-norm bound for nilpotent substochastic matrices**: if `M` is entrywise
nonnegative with row sums at most `1` and `M ^ N = 0`, then every row of `(1 - M)⁻¹` has absolute
sum at most `N`. -/
theorem sum_abs_inv_one_sub_le [DecidableEq ι] {M : Matrix ι ι ℝ} {N : ℕ}
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i, ∑ j, M i j ≤ 1) (hN : M ^ N = 0) (i : ι) :
    ∑ j, |(1 - M)⁻¹ i j| ≤ N := by
  rw [inv_one_sub_eq_sum_pow hN]
  calc ∑ j, |(∑ t ∈ range N, M ^ t) i j|
      ≤ ∑ j, ∑ t ∈ range N, |(M ^ t) i j| := by
        simpa only [Matrix.sum_apply] using Finset.sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ range N, ∑ j, |(M ^ t) i j| := Finset.sum_comm
    _ ≤ ∑ _t ∈ range N, (1 : ℝ) := Finset.sum_le_sum fun t _ =>
        (Finset.sum_congr rfl fun j _ => abs_of_nonneg (pow_apply_nonneg h0 t i j)).trans_le
          (sum_pow_apply_le_one h0 h1 t i)
    _ = N := by simp only [Finset.sum_const, card_range, nsmul_eq_mul, mul_one]

/-- **Preconditioned Richardson contraction on nilpotent substochastic systems**: for nonnegative
substochastic `M` with `M ^ N = 0` and any preconditioner `B` with `‖1 - (1 - M) * B‖_∞ ≤ η`,
every row of `(1 - M)⁻¹ - richardsonRight (1 - M) B k` has absolute sum at most `N * η ^ k`. -/
theorem sum_abs_inv_one_sub_sub_richardson_le [DecidableEq ι] {M B : Matrix ι ι ℝ} {N : ℕ}
    {η : ℝ} (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i, ∑ j, M i j ≤ 1) (hN : M ^ N = 0)
    (hRes : ∀ i, ∑ j, |(1 - (1 - M) * B) i j| ≤ η) (k : ℕ) (i : ι) :
    ∑ j, |((1 - M)⁻¹ - richardsonRight (1 - M) B k) i j| ≤ N * η ^ k :=
  sum_abs_inv_sub_richardson_le (isUnit_det_one_sub_of_pow_eq_zero hN)
    (sum_abs_inv_one_sub_le h0 h1 hN) hRes k i

end RowNorm

/-! ### Layered block-upper-triangular transition systems -/

section Layered

variable {S R : Type*}

/-- The strictly block-upper-triangular layered transition matrix on `Fin (L + 1) × S` associated
with a sequence of `L` step matrices `M : Fin L → Matrix S S R`: layer `a` transitions to layer
`a + 1` via `M a`, and the terminal layer `L` has zero rows. -/
@[expose] def layeredStepMatrix [Zero R] {L : ℕ} (M : Fin L → Matrix S S R) :
    Matrix (Fin (L + 1) × S) (Fin (L + 1) × S) R :=
  fun p q =>
    if h : p.1.val < L ∧ p.1.val + 1 = q.1.val then
      M ⟨p.1.val, h.1⟩ p.2 q.2
    else 0

/-- The ordered transition product `M_a * M_{a + 1} * … * M_{b - 1}` on `[a, b)`, defined by
recursion on `b`: it equals `1` whenever `b ≤ a`. -/
@[expose] def intervalProd [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (a : ℕ) : ℕ → Matrix S S R
  | 0 => 1
  | b + 1 =>
    if h : a ≤ b ∧ b < L then
      intervalProd M a b * M ⟨b, h.2⟩
    else 1

@[simp] theorem intervalProd_self [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (a : ℕ) :
    intervalProd M a a = 1 := by
  cases a with
  | zero => rfl
  | succ a => simp only [intervalProd, Nat.not_succ_le_self, false_and, ↓reduceDIte]

theorem intervalProd_of_le [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) {a b : ℕ} (h : b ≤ a) :
    intervalProd M a b = 1 := by
  cases b with
  | zero => rfl
  | succ b => simp only [intervalProd, not_le.mpr (Nat.lt_of_succ_le h), false_and, ↓reduceDIte]

theorem intervalProd_succ_right [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) {a b : ℕ} (hab : a ≤ b) (hb : b < L) :
    intervalProd M a (b + 1) = intervalProd M a b * M ⟨b, hb⟩ := by
  simp only [intervalProd, hab, hb, and_self, ↓reduceDIte]

/-- Associativity of ordered interval products: `intervalProd M a b * intervalProd M b c =
intervalProd M a c` for `a ≤ b ≤ c ≤ L`. -/
theorem intervalProd_mul [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ L) :
    intervalProd M a b * intervalProd M b c = intervalProd M a c := by
  induction c with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hbc
    obtain rfl := Nat.eq_zero_of_le_zero hab
    simp only [intervalProd_self, mul_one]
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hbc with rfl | hlt
    · simp only [intervalProd_self, mul_one]
    · have hbc' : b ≤ c := Nat.lt_succ_iff.mp hlt
      have hc' : c < L := Nat.lt_of_succ_le hc
      rw [intervalProd_succ_right M hbc' hc', intervalProd_succ_right M (hab.trans hbc') hc',
        ← Matrix.mul_assoc, ih hbc' hc'.le]

theorem intervalProd_succ_left [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) {a b : ℕ} (hab : a < b) (hb : b ≤ L) :
    intervalProd M a b = M ⟨a, hab.trans_le hb⟩ * intervalProd M (a + 1) b := by
  simpa only [intervalProd_succ_right M le_rfl (hab.trans_le hb), intervalProd_self, one_mul] using
    (intervalProd_mul M (Nat.le_succ a) hab hb).symm

private theorem mul_layeredStepMatrix_apply [Fintype S] [Semiring R] {L : ℕ}
    (X : Matrix (Fin (L + 1) × S) (Fin (L + 1) × S) R) (M : Fin L → Matrix S S R)
    (p : Fin (L + 1) × S) (b : Fin (L + 1)) (t : S) :
    (X * layeredStepMatrix M) p (b, t) =
      if h : 0 < b.val then
        ∑ u : S, X p (⟨b.val - 1, by omega⟩, u) * M ⟨b.val - 1, by have := b.isLt; omega⟩ u t
      else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  split_ifs with hb
  · rw [Finset.sum_eq_single (⟨b.val - 1, by omega⟩ : Fin (L + 1))]
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hcond : b.val - 1 < L ∧ b.val - 1 + 1 = b.val :=
        ⟨Nat.sub_one_lt_of_le hb (Nat.le_of_lt_succ b.isLt), Nat.sub_add_cancel hb⟩
      simp only [layeredStepMatrix, dite_eq_left hcond]
    · exact fun r _ hrc => Finset.sum_eq_zero fun u _ => by
        have hnot : ¬ (r.val < L ∧ r.val + 1 = b.val) :=
          fun h => hrc (Fin.ext (Nat.eq_sub_of_add_eq h.2))
        simp only [layeredStepMatrix, dite_eq_right hnot, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  · exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u _ => by
      have hnot : ¬ (r.val < L ∧ r.val + 1 = b.val) := by omega
      simp only [layeredStepMatrix, dite_eq_right hnot, mul_zero]

/-- Powers of `layeredStepMatrix M` shift layers forward by exactly `k` and evaluate the
corresponding `k`-step ordered matrix product. -/
theorem layeredStepMatrix_pow_apply [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (k : ℕ) (p q : Fin (L + 1) × S) :
    (layeredStepMatrix M ^ k) p q =
      if p.1.val + k = q.1.val then intervalProd M p.1.val q.1.val p.2 q.2 else 0 := by
  induction k generalizing q with
  | zero =>
    rcases p with ⟨a, s⟩
    rcases q with ⟨b, t⟩
    simp only [pow_zero, Nat.add_zero, Matrix.one_apply, Prod.mk.injEq]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, true_and, intervalProd_self, Matrix.one_apply]
    · simp only [hab, false_and, ↓reduceIte, Fin.val_ne_iff.mpr hab]
  | succ k ih =>
    rcases q with ⟨b, t⟩
    rw [pow_succ, mul_layeredStepMatrix_apply]
    by_cases hq : p.1.val + (k + 1) = b.val
    · have hb : 0 < b.val := by omega
      have hblt : b.val - 1 < L := by
        have := b.isLt
        omega
      rw [ite_eq_left hq, dite_eq_left hb,
        show intervalProd M p.1.val b.val =
            intervalProd M p.1.val (b.val - 1) * M ⟨b.val - 1, hblt⟩ by
          simpa only [Nat.sub_add_cancel hb] using intervalProd_succ_right M (by omega) hblt,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih (⟨b.val - 1, by omega⟩, u)]
      dsimp only
      rw [ite_eq_left (by omega)]
    · rw [ite_eq_right hq]
      split_ifs with hb
      · refine Finset.sum_eq_zero fun u _ => ?_
        rw [ih (⟨b.val - 1, by omega⟩, u)]
        dsimp only
        rw [ite_eq_right (by omega), zero_mul]
      · rfl

/-- A layered transition matrix of length `L` is nilpotent of index at most `L + 1`. -/
theorem layeredStepMatrix_pow_eq_zero [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (M : Fin L → Matrix S S R) :
    layeredStepMatrix M ^ (L + 1) = 0 := by
  ext p q
  rw [layeredStepMatrix_pow_apply, Matrix.zero_apply]
  exact ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le q.1.isLt (Nat.le_add_left _ _)))

/-- **Exact block inverse of a layered transition matrix**:
`((1 - layeredStepMatrix M)⁻¹) (a, s) (b, t) = intervalProd M a b s t` for `a ≤ b`, and `0`
for `b < a`. -/
theorem inv_one_sub_layeredStepMatrix [Fintype S] [DecidableEq S] [CommRing R] {L : ℕ}
    (M : Fin L → Matrix S S R) (p q : Fin (L + 1) × S) :
    (1 - layeredStepMatrix M)⁻¹ p q =
      if p.1.val ≤ q.1.val then intervalProd M p.1.val q.1.val p.2 q.2 else 0 := by
  rw [inv_one_sub_eq_sum_pow (layeredStepMatrix_pow_eq_zero M), Matrix.sum_apply]
  split_ifs with hpq
  · rw [Finset.sum_eq_single_of_mem (q.1.val - p.1.val)
        (mem_range.mpr (Nat.lt_of_le_of_lt (Nat.sub_le ..) q.1.isLt))]
    · rw [layeredStepMatrix_pow_apply, ite_eq_left (by omega)]
    · intro k _ hne
      rw [layeredStepMatrix_pow_apply, ite_eq_right (by omega)]
  · exact Finset.sum_eq_zero fun k _ => by
      rw [layeredStepMatrix_pow_apply, ite_eq_right (by omega)]

/-- A block-upper-triangular matrix on `Fin (L + 1) × S` with identity blocks on the diagonal
(`a = b`), supplied blocks `P a b` for `a < b`, and zero below the diagonal (`b < a`). -/
@[expose] def blockUpperMatrix [DecidableEq S] [Zero R] [One R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) :
    Matrix (Fin (L + 1) × S) (Fin (L + 1) × S) R :=
  fun p q =>
    if p.1 = q.1 then (1 : Matrix S S R) p.2 q.2
    else if p.1 < q.1 then P p.1 q.1 p.2 q.2
    else 0

/-- The `(a, b)`-block of `blockUpperMatrix P`: `1` for `a = b`, `P a b` for `a < b`, `0`
otherwise. -/
@[expose] def blockUpperBlock [DecidableEq S] [Zero R] [One R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) (a b : Fin (L + 1)) : Matrix S S R :=
  if a = b then 1 else if a < b then P a b else 0

theorem blockUpperMatrix_apply [DecidableEq S] [Zero R] [One R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) (p q : Fin (L + 1) × S) :
    blockUpperMatrix P p q = blockUpperBlock P p.1 q.1 p.2 q.2 := by
  unfold blockUpperMatrix blockUpperBlock
  split_ifs <;> rfl

private theorem blockUpperBlock_of_gt [DecidableEq S] [Zero R] [One R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) {a b : Fin (L + 1)} (h : b.val < a.val) :
    blockUpperBlock P a b = 0 := by
  simp only [blockUpperBlock, Fin.ext_iff, Fin.lt_def]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem one_sub_blockUpperMatrix_apply [DecidableEq S] [Ring R] {L : ℕ}
    (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) (a b : Fin (L + 1)) (s t : S) :
    (1 - blockUpperMatrix P) (a, s) (b, t) =
      if a.val < b.val then -(blockUpperBlock P a b s t) else 0 := by
  rw [Matrix.sub_apply, blockUpperMatrix_apply, Matrix.one_apply]
  simp only [Prod.mk.injEq, Fin.ext_iff]
  rcases lt_trichotomy a.val b.val with hab | heq | hba
  · simp only [hab, ↓reduceIte, hab.ne, false_and, zero_sub]
  · obtain rfl : a = b := Fin.ext heq
    simp only [lt_irrefl, ↓reduceIte, true_and, blockUpperBlock, Matrix.one_apply, sub_self]
  · simp only [not_lt.mpr hba.le, ↓reduceIte, hba.ne', false_and, blockUpperBlock_of_gt P hba,
      Matrix.zero_apply, sub_zero]

/-- Exact block formula for the left residual `1 - B * (1 - layeredStepMatrix M)`: it vanishes
on and below the block diagonal (`b ≤ a`), and on `a < b` equals
`B_{a, b - 1} * M_{b - 1} - B_{a, b}`. -/
theorem leftResidual_layered_apply [Fintype S] [DecidableEq S] [Ring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R)
    (a b : Fin (L + 1)) (s t : S) :
    (1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t) =
      if h : a.val < b.val then
        (blockUpperBlock P a ⟨b.val - 1, by omega⟩ *
            M ⟨b.val - 1, by have := b.isLt; omega⟩ -
          blockUpperBlock P a b) s t
      else 0 := by
  rw [mul_sub, mul_one, sub_sub_eq_add_sub, add_sub_right_comm, Matrix.add_apply,
    one_sub_blockUpperMatrix_apply, mul_layeredStepMatrix_apply]
  by_cases hab : a.val < b.val
  · rw [ite_eq_left hab, dite_eq_left hab, dite_eq_left (by omega : 0 < b.val), Matrix.sub_apply,
      Matrix.mul_apply, neg_add_eq_sub]
    simp only [blockUpperMatrix_apply]
  · rw [ite_eq_right hab, dite_eq_right hab, zero_add]
    split_ifs with hb
    · refine Finset.sum_eq_zero fun u _ => ?_
      rw [blockUpperMatrix_apply, blockUpperBlock_of_gt P (Nat.sub_one_lt_of_le hb (not_lt.mp hab)),
        Matrix.zero_apply, zero_mul]
    · rfl

/-- Exact block formula for the right residual `1 - (1 - layeredStepMatrix M) * B`: it vanishes
on and below the block diagonal (`b ≤ a`), and on `a < b` equals
`M_a * B_{a + 1, b} - B_{a, b}`. -/
theorem rightResidual_layered_apply [Fintype S] [DecidableEq S] [Ring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R)
    (a b : Fin (L + 1)) (s t : S) :
    (1 - (1 - layeredStepMatrix M) * blockUpperMatrix P) (a, s) (b, t) =
      if h : a.val < b.val then
        (M ⟨a.val, by have := b.isLt; omega⟩ *
            blockUpperBlock P ⟨a.val + 1, by have := b.isLt; omega⟩ b -
          blockUpperBlock P a b) s t
      else 0 := by
  rw [sub_mul, one_mul, sub_sub_eq_add_sub, add_sub_right_comm, Matrix.add_apply,
    one_sub_blockUpperMatrix_apply]
  have hmul : (layeredStepMatrix M * blockUpperMatrix P) (a, s) (b, t) =
      if h : a.val < L then
        (M ⟨a.val, h⟩ * blockUpperBlock P ⟨a.val + 1, by omega⟩ b) s t
      else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨a.val + 1, by omega⟩]
      · simp only [layeredStepMatrix, blockUpperMatrix_apply, ha, and_self, ↓reduceDIte]
        rfl
      · exact fun r _ hrc => Finset.sum_eq_zero fun u _ => by
          have hnot : ¬ (a.val < L ∧ a.val + 1 = r.val) := fun h => hrc (Fin.ext h.2.symm)
          simp only [layeredStepMatrix, dite_eq_right hnot, zero_mul]
      · exact fun hc => absurd (mem_univ _) hc
    · exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun u _ => by
        have hnot : ¬ (a.val < L ∧ a.val + 1 = r.val) := fun h => ha h.1
        simp only [layeredStepMatrix, dite_eq_right hnot, zero_mul]
  rw [hmul]
  by_cases hab : a.val < b.val
  · rw [ite_eq_left hab, dite_eq_left hab,
      dite_eq_left (Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)),
      Matrix.sub_apply, neg_add_eq_sub]
  · rw [ite_eq_right hab, dite_eq_right hab, zero_add]
    split_ifs with haL
    · rw [blockUpperBlock_of_gt P (Nat.lt_succ_of_le (not_lt.mp hab)), mul_zero, Matrix.zero_apply]
    · rfl

/-- Every interval product of nonnegative substochastic matrices is nonnegative and
substochastic. -/
theorem intervalProd_nonneg_and_sum_le_one [Fintype S] [DecidableEq S] {L : ℕ}
    {M : Fin L → Matrix S S ℝ}
    (h0 : ∀ i s t, 0 ≤ M i s t) (h1 : ∀ i s, ∑ t, M i s t ≤ 1)
    (a b : ℕ) :
    (∀ s t, 0 ≤ intervalProd M a b s t) ∧ (∀ s, ∑ t, intervalProd M a b s t ≤ 1) := by
  have hone : (∀ s t, 0 ≤ (1 : Matrix S S ℝ) s t) ∧ (∀ s, ∑ t, (1 : Matrix S S ℝ) s t ≤ 1) :=
    ⟨fun s t => by
      simp only [Matrix.one_apply]
      split_ifs <;> norm_num,
    fun s => by
      simp only [Matrix.one_apply, Finset.sum_ite_eq, mem_univ, ↓reduceIte, le_refl]⟩
  induction b with
  | zero => exact hone
  | succ b ih =>
    unfold intervalProd
    split_ifs with h
    · refine ⟨fun s t => Finset.sum_nonneg fun u _ => mul_nonneg (ih.1 s u) (h0 _ u t), fun s => ?_⟩
      have h1' (u : S) : ∑ t, |M ⟨b, h.2⟩ u t| ≤ 1 :=
        (Finset.sum_congr rfl fun t _ => abs_of_nonneg (h0 _ u t)).trans_le (h1 _ u)
      have hih' (u : S) : ∑ t, |intervalProd M a b u t| ≤ 1 :=
        (Finset.sum_congr rfl fun t _ => abs_of_nonneg (ih.1 u t)).trans_le (ih.2 u)
      exact (Finset.sum_le_sum fun t _ => le_abs_self _).trans <| by
        simpa only [mul_one] using sum_abs_mul_le zero_le_one hih' h1' s
    · exact hone

/-- **Left-residual `∞`-norm bound for a layered preconditioner**: if every step matrix `M i`
is substochastic and every strictly upper block `P a b` (`a < b`) approximates
`intervalProd M a b` within `ε₀` in row-`ℓ₁` norm, then the left residual
`E_L = 1 - blockUpperMatrix P * (1 - layeredStepMatrix M)` has every row sum at most
`2 * L * ε₀`. -/
theorem sum_abs_leftResidual_layered_le [Fintype S] [DecidableEq S] {L : ℕ}
    {M : Fin L → Matrix S S ℝ} {P : Fin (L + 1) → Fin (L + 1) → Matrix S S ℝ} {ε₀ : ℝ}
    (h0 : ∀ i s t, 0 ≤ M i s t) (h1 : ∀ i s, ∑ t, M i s t ≤ 1)
    (hP : ∀ (a b : Fin (L + 1)), a < b → ∀ s,
      ∑ t, |P a b s t - intervalProd M a.val b.val s t| ≤ ε₀)
    (p : Fin (L + 1) × S) :
    ∑ q, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) p q| ≤ 2 * L * ε₀ := by
  rcases p with ⟨a, s⟩
  rw [Fintype.sum_prod_type]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun t _ => by
      have hb : ¬ a.val < b.val := by
        have := b.isLt
        omega
      rw [leftResidual_layered_apply, dite_eq_right hb, abs_zero]]
    simp only [Nat.cast_zero, mul_zero, zero_mul, le_refl]
  have hε₀ : 0 ≤ ε₀ := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans
    (hP ⟨0, Nat.succ_pos L⟩ ⟨1, Nat.succ_lt_succ hL⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one) s)
  have hMabs (i : Fin L) (u : S) : ∑ t, |M i u t| ≤ 1 :=
    (Finset.sum_congr rfl fun t _ => abs_of_nonneg (h0 i u t)).trans_le (h1 i u)
  have hblk_err (b : Fin (L + 1)) (hab : a.val ≤ b.val) (u : S) :
      ∑ t, |(blockUpperBlock P a b - intervalProd M a.val b.val) u t| ≤ ε₀ := by
    rcases Nat.eq_or_lt_of_le hab with heq | hlt
    · obtain rfl : a = b := Fin.ext heq
      simp only [blockUpperBlock, ↓reduceIte, intervalProd_self, sub_self, Matrix.zero_apply,
        abs_zero, sum_const_zero, hε₀]
    · simp only [blockUpperBlock, ite_eq_right (ne_of_lt (show a < b from hlt)),
        ite_eq_left (show a < b from hlt)]
      exact hP a b hlt u
  have hstep_block (b : Fin (L + 1)) :
      ∑ t, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t)| ≤ 2 * ε₀ := by
    by_cases hab : a.val < b.val
    · let b' : Fin (L + 1) := ⟨b.val - 1, by omega⟩
      let bi : Fin L :=
        ⟨b.val - 1, Nat.sub_one_lt_of_le (Nat.pos_of_ne_zero (by omega))
          (Nat.le_of_lt_succ b.isLt)⟩
      have hprod : intervalProd M a.val b'.val * M bi = intervalProd M a.val b.val := by
        simpa only [b', Nat.sub_add_cancel (by omega : 1 ≤ b.val)] using
          (intervalProd_succ_right M (by omega : a.val ≤ b.val - 1) bi.isLt).symm
      have hrew : blockUpperBlock P a b' * M bi - blockUpperBlock P a b =
          (blockUpperBlock P a b' - intervalProd M a.val b'.val) * M bi -
            (blockUpperBlock P a b - intervalProd M a.val b.val) := by
        rw [sub_mul, hprod]
        abel
      calc ∑ t, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t)|
          = ∑ t, |((blockUpperBlock P a b' - intervalProd M a.val b'.val) * M bi -
              (blockUpperBlock P a b - intervalProd M a.val b.val)) s t| :=
            Finset.sum_congr rfl fun t _ => by
              rw [leftResidual_layered_apply, dite_eq_left hab, hrew]
        _ ≤ ∑ t, |((blockUpperBlock P a b' - intervalProd M a.val b'.val) * M bi) s t| +
              ∑ t, |(blockUpperBlock P a b - intervalProd M a.val b.val) s t| := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun t _ => abs_sub _ _
        _ ≤ ε₀ + ε₀ := add_le_add (by
            simpa only [mul_one] using
              sum_abs_mul_le zero_le_one (hblk_err b' (Nat.le_sub_one_of_lt hab)) (hMabs bi) s)
            (hblk_err b hab.le s)
        _ = 2 * ε₀ := by ring
    · exact (Finset.sum_eq_zero fun t _ => by
        rw [leftResidual_layered_apply, dite_eq_right hab, abs_zero]).trans_le
        (mul_nonneg zero_le_two hε₀)
  rw [← Finset.add_sum_erase _ _ (mem_univ a),
    Finset.sum_eq_zero fun t _ => by
      rw [leftResidual_layered_apply, dite_eq_right (lt_irrefl a.val), abs_zero],
    zero_add]
  calc ∑ b ∈ univ.erase a,
        ∑ t : S, |(1 - blockUpperMatrix P * (1 - layeredStepMatrix M)) (a, s) (b, t)|
      ≤ ∑ _b ∈ univ.erase a, (2 * ε₀) := Finset.sum_le_sum fun b _ => hstep_block b
    _ = 2 * L * ε₀ := by
        simp only [Finset.sum_const, card_erase_of_mem (mem_univ a), card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

/-- **Sharp block-by-block Richardson contraction (zero extra `L + 1` factor)**: for any layered
substochastic sequence `M : Fin L → Matrix S S ℝ` and any block-upper-triangular preconditioner
`B = blockUpperMatrix P` with block error `ε₀` in `∞`-norm, every `(a, b)`-block (`a ≤ b`) of
the `k`-th Richardson iterate satisfies
`∑ t, |intervalProd M a b s t - richardsonRight (1 - layeredStepMatrix M) B k (a, s) (b, t)|`
is at most `(2 * L * ε₀) ^ k`.

Crucially, factoring the error via the left-preconditioned form
`(1 - B * (1 - M_lay)) ^ k * (1 - M_lay)⁻¹` avoids multiplying by the ambient inverse norm `L + 1`
because each column block of `(1 - M_lay)⁻¹` consists of substochastic transition matrices
`intervalProd M c b`. -/
theorem sum_abs_intervalProd_sub_richardson_le [Fintype S] [DecidableEq S] {L : ℕ}
    {M : Fin L → Matrix S S ℝ} {P : Fin (L + 1) → Fin (L + 1) → Matrix S S ℝ} {ε₀ : ℝ}
    (h0 : ∀ i s t, 0 ≤ M i s t) (h1 : ∀ i s, ∑ t, M i s t ≤ 1)
    (hP : ∀ (a b : Fin (L + 1)), a < b → ∀ s,
      ∑ t, |P a b s t - intervalProd M a.val b.val s t| ≤ ε₀)
    (k : ℕ) {a b : Fin (L + 1)} (hab : a.val ≤ b.val) (s : S) :
    ∑ t, |intervalProd M a.val b.val s t -
        richardsonRight (1 - layeredStepMatrix M) (blockUpperMatrix P) k (a, s) (b, t)| ≤
      (2 * L * ε₀) ^ k := by
  let A := 1 - layeredStepMatrix M
  let B := blockUpperMatrix P
  let E := 1 - B * A
  let Y : Matrix (Fin (L + 1) × S) S ℝ := fun q t => A⁻¹ q (b, t)
  have hA : IsUnit A.det := isUnit_det_one_sub_of_pow_eq_zero (layeredStepMatrix_pow_eq_zero M)
  have hEk := sum_abs_pow_le (sum_abs_leftResidual_layered_le h0 h1 hP) k
  have hinv_sum (q : Fin (L + 1) × S) : ∑ t : S, |Y q t| ≤ 1 := by
    by_cases hcb : q.1.val ≤ b.val
    · have hM := intervalProd_nonneg_and_sum_le_one h0 h1 q.1.val b.val
      exact (Finset.sum_congr rfl fun t _ => by
        simp only [Y, A, inv_one_sub_layeredStepMatrix, ite_eq_left hcb, abs_of_nonneg (hM.1 q.2 t)]
      ).trans_le (hM.2 q.2)
    · exact (Finset.sum_eq_zero fun t _ => by
        simp only [Y, A, inv_one_sub_layeredStepMatrix, ite_eq_right hcb, abs_zero]).trans_le
        zero_le_one
  have herr : ∑ t, |intervalProd M a.val b.val s t - richardsonRight A B k (a, s) (b, t)| =
      ∑ t, |(E ^ k * Y) (a, s) t| := Finset.sum_congr rfl fun t _ => by
    change _ = |(E ^ k * A⁻¹) (a, s) (b, t)|
    rw [richardsonRight_eq_left, ← inv_sub_richardsonLeft hA B k, Matrix.sub_apply,
      inv_one_sub_layeredStepMatrix M (a, s) (b, t), ite_eq_left hab]
  rw [herr]
  simpa only [mul_one] using sum_abs_mul_le zero_le_one hEk hinv_sum (a, s)

/-! ### Exact cutpoint-tuple expansion of the `(0, L)`-block -/

/-- Strictly increasing `j`-tuples of cutpoints in `Fin n`, bijective with `j`-element subsets
of `Fin n`. -/
abbrev CutTuple (n j : ℕ) : Type := {f : Fin j → Fin n // StrictMono f}

/-- All cutpoint tuples in `Fin L` of length strictly less than `k`. -/
abbrev CutConfig (L k : ℕ) : Type := Σ j : Fin k, CutTuple L j.val

/-- Drop the last cutpoint of a `(j + 1)`-tuple in `Fin n`, landing in `Fin (f (Fin.last j))`. -/
@[expose] def cutInit {n j : ℕ} (f : CutTuple n (j + 1)) :
    CutTuple (f.val (Fin.last j)).val j :=
  ⟨fun i => ⟨(f.val i.castSucc).val, f.property (Fin.castSucc_lt_last i)⟩,
    fun _ _ h => f.property (Fin.castSucc_lt_castSucc_iff.mpr h)⟩

/-- Append a final cutpoint `c : Fin n` to a `j`-tuple in `Fin c.val`. -/
@[expose] def cutSnoc {n j : ℕ} (c : Fin n) (g : CutTuple c.val j) : CutTuple n (j + 1) :=
  ⟨Fin.snoc (α := fun _ => Fin n)
      (fun i => ⟨(g.val i).val, (g.val i).isLt.trans c.isLt⟩) c, by
    intro x y hxy
    refine Fin.lastCases ?_ (fun y' => ?_) y hxy
    · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun x' _ => ?_) x
      simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.lt_def] using (g.val x').isLt
    · refine Fin.lastCases (fun h => absurd h (not_lt.mpr (Fin.le_last _))) (fun x' h => ?_) x
      have h' : x' < y' := Fin.castSucc_lt_castSucc_iff.mp h
      simpa only [Fin.snoc_castSucc, Fin.lt_def] using g.property h'⟩

/-- Splitting a `(j + 1)`-tuple at its last cutpoint gives an equivalence
`CutTuple n (j + 1) ≃ Σ c : Fin n, CutTuple c.val j`. -/
@[expose] def cutTupleSuccEquiv (n j : ℕ) :
    CutTuple n (j + 1) ≃ Σ c : Fin n, CutTuple c.val j where
  toFun f := ⟨f.val (Fin.last j), cutInit f⟩
  invFun p := cutSnoc p.1 p.2
  left_inv f := by
    ext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [cutSnoc, Fin.snoc_last]
    · simp only [cutSnoc, cutInit, Fin.snoc_castSucc]
  right_inv p := by
    rcases p with ⟨c, g⟩
    have hlast : (cutSnoc c g).val (Fin.last j) = c := by simp only [cutSnoc, Fin.snoc_last]
    refine Sigma.ext hlast ?_
    have hval : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) (u : CutTuple a₁ j) (v : CutTuple a₂ j),
        (∀ i : Fin j, (u.val i).val = (v.val i).val) → HEq u v := by
      rintro a₁ _ rfl u v huv
      exact heq_of_eq (Subtype.ext (funext fun i => Fin.ext (huv i)))
    exact hval _ _ (congrArg Fin.val hlast) (cutInit (cutSnoc c g)) g fun i => by
      simp only [cutInit, cutSnoc, Fin.snoc_castSucc]

/-- Strictly increasing `j`-tuples in `Fin n` are in bijection with `j`-element subsets of
`Fin n`, so there are `n.choose j` of them. -/
theorem card_cutTuple (n j : ℕ) : Fintype.card (CutTuple n j) = n.choose j := by
  classical
  have hcard (f : CutTuple n j) : (Finset.univ.image f.val).card = j := by
    rw [Finset.card_image_of_injective _ f.property.injective, Finset.card_univ, Fintype.card_fin]
  let e : CutTuple n j ≃ ↥(Finset.powersetCard j (Finset.univ : Finset (Fin n))) :=
    { toFun := fun f => ⟨Finset.univ.image f.val,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard f⟩⟩
      invFun := fun T =>
        have hT := (Finset.mem_powersetCard.mp T.property).2
        ⟨T.val.orderEmbOfFin hT, (T.val.orderEmbOfFin hT).strictMono⟩
      left_inv := fun f => Subtype.ext <|
        (Finset.orderEmbOfFin_unique (hcard f)
          (fun i => Finset.mem_image_of_mem f.val (mem_univ i)) f.property).symm
      right_inv := fun T => Subtype.ext <| by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ Finset.orderEmbOfFin_mem T.val _ i,
          fun hx => Set.mem_range.mp (Finset.range_orderEmbOfFin T.val _ ▸ hx)⟩ }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The total number of cutpoint configurations in `Fin L` of size `< k` is
`∑ j ∈ range k, L.choose j`. -/
theorem card_cutConfig (L k : ℕ) :
    Fintype.card (CutConfig L k) = ∑ j ∈ range k, L.choose j := by
  rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range (fun j => Fintype.card (CutTuple L j))]
  exact Finset.sum_congr rfl fun j _ => card_cutTuple L j

/-- Rough upper bound `∑ j < k, L.choose j ≤ (L + 1) ^ k`. -/
theorem card_cutConfig_le_pow (L k : ℕ) :
    Fintype.card (CutConfig L k) ≤ (L + 1) ^ k := by
  rw [card_cutConfig]
  induction k with
  | zero => simp only [range_zero, sum_empty, pow_zero, Nat.zero_le]
  | succ k ih =>
    cases k with
    | zero => simp only [Nat.zero_add, range_one, sum_singleton, Nat.choose_zero_right, pow_one,
        Nat.le_add_left]
    | succ k =>
      have hch : L.choose (k + 1) ≤ L ^ (k + 1) :=
        ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans_eq
          (Nat.descFactorial_eq_factorial_mul_choose L _).symm).trans (Nat.descFactorial_le_pow ..)
      have htail : L.choose (k + 1) ≤ (L + 1) ^ (k + 1) * L :=
        hch.trans <| by
          rw [pow_succ]
          exact Nat.mul_le_mul_right L
            ((Nat.pow_le_pow_left (Nat.le_succ L) k).trans
              (Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_succ k)))
      rw [sum_range_succ, pow_succ, Nat.mul_succ, add_comm ((L + 1) ^ (k + 1) * L)]
      exact Nat.add_le_add ih htail

/-- Ordered block product `B_{0, t₁} * E_{t₁, t₂} * … * E_{t_j, b}` associated with a strictly
increasing tuple `f : CutTuple b.val j`. -/
@[expose] def cutBlockProd [Fintype S] [DecidableEq S] [Semiring R] (L : ℕ)
    (B E : Fin (L + 1) → Fin (L + 1) → Matrix S S R) :
    ∀ {j : ℕ} (b : Fin (L + 1)), CutTuple b.val j → Matrix S S R
  | 0, b, _ => B 0 b
  | _ + 1, b, f =>
    let c : Fin (L + 1) := ⟨(f.val (Fin.last _)).val, (f.val (Fin.last _)).isLt.trans b.isLt⟩
    cutBlockProd L B E c (cutInit f) * E c b

/-- Expanding `(BM * EM ^ j)` at block `(0, b)` when `EM` is strictly block-upper-triangular
yields the sum of `cutBlockProd` over all `j`-tuples in `CutTuple b.val j`. -/
theorem block_mul_pow_eq_sum_cutBlockProd [Fintype S] [DecidableEq S] [Semiring R] {L : ℕ}
    (BM EM : Matrix (Fin (L + 1) × S) (Fin (L + 1) × S) R)
    (B E : Fin (L + 1) → Fin (L + 1) → Matrix S S R)
    (hB : ∀ a b s t, BM (a, s) (b, t) = B a b s t)
    (hE : ∀ a b s t, EM (a, s) (b, t) = if a.val < b.val then E a b s t else 0)
    (j : ℕ) (b : Fin (L + 1)) (s t : S) :
    (BM * EM ^ j) (0, s) (b, t) = ∑ f : CutTuple b.val j, (cutBlockProd L B E b f) s t := by
  induction j generalizing b t with
  | zero =>
    have : Unique (CutTuple b.val 0) :=
      ⟨⟨⟨Fin.elim0, fun i => i.elim0⟩⟩, fun f => Subtype.ext (funext fun i => i.elim0)⟩
    rw [pow_zero, mul_one, hB, Fintype.sum_unique]
    rfl
  | succ j ih =>
    rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type,
      ← (cutTupleSuccEquiv b.val j).symm.sum_comp, Fintype.sum_sigma]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE b.isLt.le)))
      fun c _ hc => Finset.sum_eq_zero fun u _ => by
        have hnot : ¬ c.val < b.val := fun hlt =>
          hc (Finset.mem_image.mpr ⟨⟨c.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
        rw [hE, ite_eq_right hnot, mul_zero]]
    rw [Finset.sum_image fun _ _ _ _ h => Fin.castLE_injective _ h]
    refine Finset.sum_congr rfl fun c _ => ?_
    let c' : Fin (L + 1) := Fin.castLE b.isLt.le c
    have hterm (g : CutTuple c.val j) :
        cutBlockProd L B E b (cutSnoc c g) = cutBlockProd L B E c' g * E c' b :=
      congrArg (fun p : Σ c : Fin b.val, CutTuple c.val j =>
        cutBlockProd L B E (Fin.castLE b.isLt.le p.1) p.2 * E (Fin.castLE b.isLt.le p.1) b)
        ((cutTupleSuccEquiv b.val j).apply_symm_apply ⟨c, g⟩)
    calc ∑ u : S, (BM * EM ^ j) (0, s) (c', u) * EM (c', u) (b, t)
        = ∑ u : S, (∑ g : CutTuple c.val j, (cutBlockProd L B E c' g) s u) * E c' b u t :=
          Finset.sum_congr rfl fun u _ => by
            rw [ih c' u, hE, ite_eq_left (Fin.val_castLE b.isLt.le c ▸ c.isLt)]
            rfl
      _ = ∑ g : CutTuple c.val j, ∑ u : S, (cutBlockProd L B E c' g) s u * E c' b u t := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ g : CutTuple c.val j, (cutBlockProd L B E b (cutSnoc c g)) s t :=
          Finset.sum_congr rfl fun g _ => by rw [hterm g, Matrix.mul_apply]

/-- **Exact cutpoint-configuration expansion of the `(0, L)`-block of layered Richardson**:
for `B = blockUpperMatrix P` and `E_R = 1 - (1 - layeredStepMatrix M) * B`, the `(0, L)`-block
of `richardsonRight (1 - layeredStepMatrix M) B k` equals the sum over all cutpoint configurations
`⟨j, f⟩ : CutConfig L k` of `cutBlockProd L B_blk E_blk (Fin.last L) f`. -/
theorem richardsonRight_layered_zero_last_eq_sum [Fintype S] [DecidableEq S] [Ring R] {L : ℕ}
    (M : Fin L → Matrix S S R) (P : Fin (L + 1) → Fin (L + 1) → Matrix S S R) (k : ℕ) (s t : S) :
    let Bblk := blockUpperBlock P
    let Eblk : Fin (L + 1) → Fin (L + 1) → Matrix S S R := fun a b =>
      if h : a.val < b.val then
        M ⟨a.val, by have := b.isLt; omega⟩ *
            Bblk ⟨a.val + 1, by have := b.isLt; omega⟩ b -
          Bblk a b
      else 0
    richardsonRight (1 - layeredStepMatrix M) (blockUpperMatrix P) k
        (0, s) (Fin.last L, t) =
      ∑ cfg : CutConfig L k, (cutBlockProd L Bblk Eblk (Fin.last L) cfg.2) s t := by
  intro Bblk Eblk
  simp only [richardsonRight, Finset.mul_sum, Matrix.sum_apply, Fintype.sum_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    ∑ f : CutTuple L j, (cutBlockProd L Bblk Eblk (Fin.last L) f) s t)]
  refine Finset.sum_congr rfl fun j _ =>
    block_mul_pow_eq_sum_cutBlockProd (blockUpperMatrix P)
      (1 - (1 - layeredStepMatrix M) * blockUpperMatrix P) Bblk Eblk
      (fun a b u v => blockUpperMatrix_apply P (a, u) (b, v))
      (fun a b u v => by
        rw [rightResidual_layered_apply]
        simp only [Eblk, Bblk]
        split_ifs <;> rfl)
      j (Fin.last L) s t

end Layered

end Matrix
