/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Total unimodularity, decidability, closure algebra, and Gaussian/Schur pivot

Zero-`Real` (`assert_not_exists Real`) and zero-`Complex` (`assert_not_exists Complex`) core
theory of totally unimodular integer matrices with computable `Decidable` instances:

* `IsTriSign`, `IsTotallyUnimodular`, and `IsOrderedTotallyUnimodular` with computable `Decidable`
  instances and equivalence with strictly monotone `Fin k ↪o` minors and Mathlib's
  `Matrix.IsTotallyUnimodular` (`isTotallyUnimodular_iff_ordered_and_mathlib`).
* Full closure algebra (transpose, submatrices, permutations, `{-1, 0, 1}` row/column scaling,
  zero/unit and duplicate row/column appends) and involutive `±1` Gaussian/Schur pivot invariance
  (`tuPivot`, `det_cons_tuPivot`, `isTotallyUnimodular_closure_and_pivot`).

## References

* [Schrijver1986], Chapter 19, Theorems 19.1–19.3.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.TotalUnimodularity

open scoped BigOperators

/-- Decidable predicate asserting that an integer lies in `{-1, 0, 1}`. -/
@[expose] def IsTriSign (z : ℤ) : Prop :=
  z = -1 ∨ z = 0 ∨ z = 1

/-- Computable `Decidable` instance for `IsTriSign`. -/
instance instDecidableIsTriSign (z : ℤ) : Decidable (IsTriSign z) :=
  inferInstanceAs (Decidable (z = -1 ∨ z = 0 ∨ z = 1))

/-- An integer matrix `A : Matrix (Fin m) (Fin n) ℤ` is totally unimodular if every square
submatrix on injective row and column selections has determinant in `{-1, 0, 1}`. -/
@[expose] def IsTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → Fin m) (c : Fin k → Fin n),
    Function.Injective r → Function.Injective c → IsTriSign (A.submatrix r c).det

/-- Ordered-minor formulation of total unimodularity over equicardinal `Finset` pairs. -/
@[expose] def IsOrderedTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det

/-- `IsTriSign z` holds iff `|z| ≤ 1`. -/
@[scoped grind =]
theorem isTriSign_iff_abs_le_one (z : ℤ) : IsTriSign z ↔ |z| ≤ 1 := by
  unfold IsTriSign
  rw [abs_le]
  omega

/-- Products of elements in `{-1, 0, 1}` remain in `{-1, 0, 1}`. -/
theorem isTriSign_mul {a b : ℤ} (ha : IsTriSign a) (hb : IsTriSign b) :
    IsTriSign (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem isTriSign_iff_range_signType (z : ℤ) :
    IsTriSign z ↔ z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨SignType.neg, rfl⟩
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.pos, rfl⟩
  · rintro ⟨s, rfl⟩
    cases s <;> decide

private theorem isTriSign_prod_fin :
    ∀ {k : ℕ} (f : Fin k → ℤ), (∀ a : Fin k, IsTriSign (f a)) →
      IsTriSign (∏ a : Fin k, f a)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero]
    exact Or.inr (Or.inr rfl)
  | _ + 1, f, hf => by
    rw [Fin.prod_univ_succ]
    exact isTriSign_mul (hf 0) (isTriSign_prod_fin (fun a => f a.succ) fun a => hf a.succ)

private theorem isTriSign_det_scale {k : ℕ} {M : Matrix (Fin k) (Fin k) ℤ}
    {sr sc : Fin k → ℤ} (hsr : ∀ a, IsTriSign (sr a)) (hsc : ∀ b, IsTriSign (sc b))
    (hM : IsTriSign M.det) :
    IsTriSign (Matrix.of fun a b => sr a * M a b * sc b).det := by
  let M₁ : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun a b => sc b * M a b
  have hfact : Matrix.of (fun a b => sr a * M a b * sc b) =
      Matrix.of fun a b => sr a * M₁ a b := by
    ext a b
    dsimp only [M₁, Matrix.of_apply]
    ring
  rw [hfact, Matrix.det_mul_column, Matrix.det_mul_row]
  exact isTriSign_mul (isTriSign_prod_fin sr hsr) (isTriSign_mul (isTriSign_prod_fin sc hsc) hM)

private theorem isTriSign_det_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e₁ e₂ : α ≃ β) (M : Matrix β β ℤ) :
    IsTriSign (M.submatrix e₁ e₂).det ↔ IsTriSign M.det := by
  rw [isTriSign_iff_abs_le_one, isTriSign_iff_abs_le_one, Matrix.abs_det_submatrix_equiv_equiv]

private theorem isTotallyUnimodular_iff_mathlib_priv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsTotallyUnimodular A ↔ _root_.Matrix.IsTotallyUnimodular A := by
  unfold IsTotallyUnimodular _root_.Matrix.IsTotallyUnimodular
  constructor <;> intro h k r c hr hc
  · exact (isTriSign_iff_range_signType _).mp (h k r c hr hc)
  · exact (isTriSign_iff_range_signType _).mpr (h k r c hr hc)

private theorem exists_equiv_orderEmbOfFin {k m n : ℕ} {f : Fin k → Fin m}
    (hf : Function.Injective f) (hcard : (Finset.univ.image f).card = n) :
    ∃ σ : Fin k ≃ Fin n, f = (Finset.univ.image f).orderEmbOfFin hcard ∘ σ := by
  let S : Finset (Fin m) := Finset.univ.image f
  let e : Fin k ≃ S :=
    (Equiv.ofInjective f hf).trans
      (Equiv.subtypeEquivRight fun x => by
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range])
  let σ : Fin k ≃ Fin n := e.trans (S.orderIsoOfFin hcard).toEquiv.symm
  refine ⟨σ, funext fun a => ?_⟩
  have hsub : (S.orderIsoOfFin hcard) (σ a) = e a :=
    (S.orderIsoOfFin hcard).toEquiv.apply_symm_apply (e a)
  exact (congrArg Subtype.val hsub).symm

/-- Equivalence of `IsTotallyUnimodular A`, `IsOrderedTotallyUnimodular A`, strictly monotone
`Fin k ↪o` minors (`k ≤ min m n`), and Mathlib's `_root_.Matrix.IsTotallyUnimodular A`, together
with entrywise `{-1, 0, 1}`, empty-dimension, and zero-matrix properties. -/
theorem isTotallyUnimodular_iff_ordered_and_mathlib {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A ↔ IsOrderedTotallyUnimodular A) ∧
    (IsTotallyUnimodular A ↔
      ∀ (k : ℕ), k ≤ min m n → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsTriSign (A.submatrix r c).det) ∧
    (IsTotallyUnimodular A ↔ _root_.Matrix.IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A → ∀ i : Fin m, ∀ j : Fin n, IsTriSign (A i j)) ∧
    (m = 0 ∨ n = 0 → IsTotallyUnimodular A) ∧
    IsTotallyUnimodular (0 : Matrix (Fin m) (Fin n) ℤ) := by
  have h_ord_to_tu : IsOrderedTotallyUnimodular A → IsTotallyUnimodular A := by
    intro hord k r c hr hc
    have hIJ : (Finset.univ.image r).card = (Finset.univ.image c).card := by
      rw [Finset.card_image_of_injective _ hr, Finset.card_image_of_injective _ hc]
    obtain ⟨σ, hr_eq⟩ := exists_equiv_orderEmbOfFin hr rfl
    obtain ⟨τ, hc_eq⟩ := exists_equiv_orderEmbOfFin hc hIJ.symm
    rw [hr_eq, hc_eq, ← Matrix.submatrix_submatrix]
    exact (isTriSign_det_submatrix_equiv σ τ _).mpr (hord _ _ hIJ)
  have h_tu_to_mono : IsTotallyUnimodular A →
      ∀ (k : ℕ), k ≤ min m n → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsTriSign (A.submatrix r c).det :=
    fun htu k _ r c => htu k r c r.injective c.injective
  have h_mono_to_ord :
      (∀ (k : ℕ), k ≤ min m n → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsTriSign (A.submatrix r c).det) → IsOrderedTotallyUnimodular A := by
    intro hmono I J hIJ
    have hIm : I.card ≤ m := (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
    have hJn : J.card ≤ n := (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
    exact hmono I.card (le_min hIm (hIJ.le.trans hJn))
      (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)
  refine ⟨⟨fun h => h_mono_to_ord (h_tu_to_mono h), h_ord_to_tu⟩,
    ⟨h_tu_to_mono, fun h => h_ord_to_tu (h_mono_to_ord h)⟩,
    isTotallyUnimodular_iff_mathlib_priv A, ?_, ?_, ?_⟩
  · intro h i j
    exact (isTriSign_iff_range_signType _).mpr
      (((isTotallyUnimodular_iff_mathlib_priv A).mp h).apply i j)
  · rintro (rfl | rfl)
    · exact (isTotallyUnimodular_iff_mathlib_priv A).mpr
        (_root_.Matrix.emptyRows_isTotallyUnimodular A)
    · exact (isTotallyUnimodular_iff_mathlib_priv A).mpr
        (_root_.Matrix.emptyCols_isTotallyUnimodular A)
  · intro k r c _ _
    cases k with
    | zero =>
      rw [Matrix.det_fin_zero]
      exact Or.inr (Or.inr rfl)
    | succ k' =>
      change IsTriSign (0 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ).det
      rw [Matrix.det_zero]
      exact Or.inr (Or.inl rfl)

/-- Computable `Decidable` instance for `IsOrderedTotallyUnimodular A`. -/
instance instDecidableIsOrderedTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsOrderedTotallyUnimodular A) := by
  unfold IsOrderedTotallyUnimodular
  letI : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      Decidable (∀ (hIJ : I.card = J.card),
        IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det) :=
    fun I J =>
      if hIJ : I.card = J.card then
        decidable_of_iff
          (IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det)
          ⟨fun h _ => h, fun h => h hIJ⟩
      else
        isTrue fun h => absurd h hIJ
  infer_instance

/-- Computable `Decidable` instance for `IsTotallyUnimodular A` via ordered subset pairs. -/
instance instDecidableIsTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsTotallyUnimodular A) :=
  decidable_of_iff (IsOrderedTotallyUnimodular A)
    (isTotallyUnimodular_iff_ordered_and_mathlib A).left.symm

/-- Appends a column `v : Fin m → ℤ` to `A : Matrix (Fin m) (Fin n) ℤ`. -/
@[expose] def appendColVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin m → ℤ) :
    Matrix (Fin m) (Fin (n + 1)) ℤ :=
  fun i j => if h : j.val < n then A i ⟨j.val, h⟩ else v i

/-- Appends a row `w : Fin n → ℤ` to `A : Matrix (Fin m) (Fin n) ℤ`. -/
@[expose] def appendRowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (w : Fin n → ℤ) :
    Matrix (Fin (m + 1)) (Fin n) ℤ :=
  fun i j => if h : i.val < m then A ⟨i.val, h⟩ j else w j

/-- Gaussian/Schur pivot of `A` on entry `(i₀, j₀)` (involutive whenever `A i₀ j₀ = ±1`). -/
@[expose] def tuPivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i₀ : Fin m) (j₀ : Fin n) :
    Matrix (Fin m) (Fin n) ℤ :=
  let p := A i₀ j₀
  fun i j =>
    if i = i₀ ∧ j = j₀ then p
    else if i = i₀ then p * A i₀ j
    else if j = j₀ then -p * A i j₀
    else A i j - p * A i j₀ * A i₀ j

@[local simp]
private theorem tuPivot_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i₀ : Fin m) (j₀ : Fin n) :
    tuPivot A i₀ j₀ i₀ j₀ = A i₀ j₀ := by
  simp only [tuPivot, and_self, ↓reduceIte]

@[local simp]
private theorem tuPivot_row_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {j : Fin n} (hj : j ≠ j₀) :
    tuPivot A i₀ j₀ i₀ j = A i₀ j₀ * A i₀ j := by
  simp only [tuPivot, hj, and_false, ↓reduceIte]

@[local simp]
private theorem tuPivot_col_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {i : Fin m} (hi : i ≠ i₀) :
    tuPivot A i₀ j₀ i j₀ = -A i₀ j₀ * A i j₀ := by
  simp only [tuPivot, hi, false_and, ↓reduceIte]

@[local simp]
private theorem tuPivot_ne_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {i : Fin m} {j : Fin n} (hi : i ≠ i₀) (hj : j ≠ j₀) :
    tuPivot A i₀ j₀ i j = A i j - A i₀ j₀ * A i j₀ * A i₀ j := by
  simp only [tuPivot, hi, hj, false_and, ↓reduceIte]

private theorem swap_zero_cons {α : Type*} {k : ℕ} (f : Fin (k + 1) → α)
    (hf : Function.Injective f) (a : Fin (k + 1)) {x₀ : α} (ha : f a = x₀) :
    f ∘ Equiv.swap 0 a = Fin.cons x₀ (fun t => f (Equiv.swap 0 a t.succ)) ∧
      ∀ t : Fin k, f (Equiv.swap 0 a t.succ) ≠ x₀ := by
  have hcons : f ∘ Equiv.swap 0 a = Fin.cons x₀ (fun t => f (Equiv.swap 0 a t.succ)) :=
    funext (Fin.cases (by simp [ha]) fun _ => rfl)
  refine ⟨hcons, fun t ht => Fin.succ_ne_zero t ((hf.comp (Equiv.swap 0 a).injective) ?_)⟩
  simpa only [hcons, Fin.cons_succ, Fin.cons_zero] using ht

private def colZeroElimMat {R : Type*} [Zero R] [One R] {k : ℕ} (d₀ : R) (v : Fin k → R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases d₀ (fun _ => 0) j)
      (fun i' => Fin.cases (v i') (fun j' => if i' = j' then 1 else 0) j) i

private theorem det_colZeroElimMat {R : Type*} [CommRing R] {k : ℕ} (d₀ : R) (v : Fin k → R) :
    (colZeroElimMat d₀ v).det = d₀ := by
  let L := colZeroElimMat d₀ v
  have hL_tri : L.IsLowerTriangular := fun i j => by
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · rfl
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [L, colZeroElimMat, Matrix.of_apply, Fin.cases_succ, ite_eq_right_iff]
      rintro rfl
      exact absurd hij (lt_irrefl _)
  rw [Matrix.det_of_isLowerTriangular L hL_tri, Fin.prod_univ_succ]
  have hones : ∏ i' : Fin k, L i'.succ i'.succ = 1 :=
    Finset.prod_eq_one fun i' _ => by simp [L, colZeroElimMat]
  rw [hones, mul_one]
  rfl

private theorem det_succ_schur {R : Type*} [CommRing R] {k : ℕ}
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) R) {q : R} (hq : q * N 0 0 = 1) :
    N.det =
      N 0 0 * (Matrix.of fun i j : Fin k => N i.succ j.succ - q * N i.succ 0 * N 0 j.succ).det := by
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) R := colZeroElimMat 1 fun i' => -q * N i'.succ 0
  have hLN_det : N.det = (L * N).det := by
    rw [Matrix.det_mul, det_colZeroElimMat, one_mul]
  have hLN_00 : (L * N) 0 0 = N 0 0 := by
    simp [L, colZeroElimMat, Matrix.mul_apply, Fin.sum_univ_succ]
  have hLN_succ0 : ∀ i' : Fin k, (L * N) i'.succ 0 = 0 := fun i' => by
    simp only [L, colZeroElimMat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    calc -q * N i'.succ 0 * N 0 0 + N i'.succ 0 = (1 - q * N 0 0) * N i'.succ 0 := by ring
      _ = 0 := by rw [hq, sub_self, zero_mul]
  have hLN_sub : (L * N).submatrix Fin.succ Fin.succ =
      Matrix.of fun i' j' : Fin k => N i'.succ j'.succ - q * N i'.succ 0 * N 0 j'.succ := by
    ext i' j'
    simp only [L, colZeroElimMat, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hLN_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    hLN_00, Fin.succAbove_zero, hLN_sub,
    Finset.sum_eq_zero fun i' _ => by rw [hLN_succ0 i', mul_zero, zero_mul], add_zero]

private theorem tuPivot_involutive {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1) :
    tuPivot (tuPivot A i₀ j₀) i₀ j₀ = A := by
  have hp2 : A i₀ j₀ * A i₀ j₀ = 1 := by rcases hp with h | h <;> simp [h]
  ext i j
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀
  · subst i j
    simp
  · subst i
    rw [tuPivot_row_ne _ _ _ hj, tuPivot_self, tuPivot_row_ne _ _ _ hj]
    calc A i₀ j₀ * (A i₀ j₀ * A i₀ j) = (A i₀ j₀ * A i₀ j₀) * A i₀ j := by ring
      _ = A i₀ j := by rw [hp2, one_mul]
  · subst j
    rw [tuPivot_col_ne _ _ _ hi, tuPivot_self, tuPivot_col_ne _ _ _ hi]
    calc -A i₀ j₀ * (-A i₀ j₀ * A i j₀) = (A i₀ j₀ * A i₀ j₀) * A i j₀ := by ring
      _ = A i j₀ := by rw [hp2, one_mul]
  · rw [tuPivot_ne_ne _ _ _ hi hj, tuPivot_self, tuPivot_ne_ne _ _ _ hi hj,
      tuPivot_col_ne _ _ _ hi, tuPivot_row_ne _ _ _ hj]
    calc A i j - A i₀ j₀ * A i j₀ * A i₀ j -
          A i₀ j₀ * (-A i₀ j₀ * A i j₀) * (A i₀ j₀ * A i₀ j)
        = A i j + A i₀ j₀ * (A i₀ j₀ * A i₀ j₀ - 1) * A i j₀ * A i₀ j := by ring
      _ = A i j := by rw [hp2, sub_self, mul_zero, zero_mul, zero_mul, add_zero]

/-- Schur-complement determinant factorization relating a bordered minor of `A` around a `±1`
pivot `(i₀, j₀)` to the corresponding unbordered minor of `tuPivot A i₀ j₀`. -/
theorem det_cons_tuPivot {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1)
    (r' : Fin k → Fin m) (c' : Fin k → Fin n)
    (hr' : ∀ a, r' a ≠ i₀) (hc' : ∀ b, c' b ≠ j₀) :
    (A.submatrix (Fin.cons i₀ r') (Fin.cons j₀ c')).det =
      A i₀ j₀ * ((tuPivot A i₀ j₀).submatrix r' c').det := by
  have hp2 : A i₀ j₀ * A i₀ j₀ = 1 := by rcases hp with h | h <;> simp [h]
  have hschur :=
    det_succ_schur (A.submatrix (Fin.cons i₀ r') (Fin.cons j₀ c')) (q := A i₀ j₀) hp2
  simp only [Matrix.submatrix_apply, Fin.cons_zero, Fin.cons_succ] at hschur
  rw [hschur]
  congr 2
  ext a b
  rw [Matrix.of_apply, Matrix.submatrix_apply, tuPivot_ne_ne A i₀ j₀ (hr' a) (hc' b)]

private theorem tuPivot_row_only_minor {m n k' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1) (hTU : IsTotallyUnimodular A)
    {r : Fin (k' + 1) → Fin m} {c : Fin (k' + 1) → Fin n}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (a : Fin (k' + 1)) (ha : r a = i₀) (hcj : ∀ b, c b ≠ j₀) :
    IsTriSign ((tuPivot A i₀ j₀).submatrix r c).det := by
  let σ := Equiv.swap (0 : Fin (k' + 1)) a
  let r' : Fin k' → Fin m := fun t => r (σ t.succ)
  obtain ⟨hr0, hr'_ne⟩ := swap_zero_cons r hr a ha
  rw [← isTriSign_det_submatrix_equiv σ (Equiv.refl _) ((tuPivot A i₀ j₀).submatrix r c),
    Matrix.submatrix_submatrix, hr0]
  let L3 : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ :=
    colZeroElimMat (A i₀ j₀) fun x' => -A i₀ j₀ * A (r' x') j₀
  have hBM : (tuPivot A i₀ j₀).submatrix (Fin.cons i₀ r') (c ∘ Equiv.refl _) =
      L3 * A.submatrix (Fin.cons i₀ r') c := by
    ext x y
    refine Fin.cases ?_ (fun x' => ?_) x
    · simp only [L3, colZeroElimMat, Matrix.submatrix_apply, Fin.cons_zero, Equiv.refl_apply,
        Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply, Fin.cases_zero,
        Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero]
      exact tuPivot_row_ne A i₀ j₀ (hcj y)
    · simp only [L3, colZeroElimMat, Matrix.submatrix_apply, Fin.cons_succ, Fin.cons_zero,
        Equiv.refl_apply, Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [tuPivot_ne_ne A i₀ j₀ (hr'_ne x') (hcj y)]
      ring
  rw [hBM, Matrix.det_mul, det_colZeroElimMat]
  exact isTriSign_mul (by grind) (hTU (k' + 1) (Fin.cons i₀ r') c (hr0 ▸ hr.comp σ.injective) hc)

private theorem isTotallyUnimodular_tuPivot_of_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1) (hTU : IsTotallyUnimodular A) :
    IsTotallyUnimodular (tuPivot A i₀ j₀) := by
  have hp_tri : IsTriSign (A i₀ j₀) := by grind
  intro k r c hr hc
  let B := tuPivot A i₀ j₀
  by_cases hri : ∃ a : Fin k, r a = i₀ <;> by_cases hcj : ∃ b : Fin k, c b = j₀
  · obtain ⟨a, ha⟩ := hri
    obtain ⟨b, hb⟩ := hcj
    cases k with
    | zero => exact Fin.elim0 a
    | succ k' =>
      let σ := Equiv.swap (0 : Fin (k' + 1)) a
      let τ := Equiv.swap (0 : Fin (k' + 1)) b
      let r' : Fin k' → Fin m := fun t => r (σ t.succ)
      let c' : Fin k' → Fin n := fun t => c (τ t.succ)
      obtain ⟨hr0, hr'_ne⟩ := swap_zero_cons r hr a ha
      obtain ⟨hc0, hc'_ne⟩ := swap_zero_cons c hc b hb
      rw [← isTriSign_det_submatrix_equiv σ τ (B.submatrix r c), Matrix.submatrix_submatrix,
        hr0, hc0, det_cons_tuPivot B i₀ j₀ (by simpa [B] using hp) r' c' hr'_ne hc'_ne]
      dsimp only [B]
      rw [tuPivot_self, tuPivot_involutive A i₀ j₀ hp]
      exact isTriSign_mul hp_tri
        (hTU k' r' c' ((hr.comp σ.injective).comp Fin.strictMono_succ.injective)
          ((hc.comp τ.injective).comp Fin.strictMono_succ.injective))
  · obtain ⟨a, ha⟩ := hri
    push Not at hcj
    cases k with
    | zero => exact Fin.elim0 a
    | succ k' => exact tuPivot_row_only_minor A i₀ j₀ hp hTU hr hc a ha hcj
  · push Not at hri
    obtain ⟨b, hb⟩ := hcj
    cases k with
    | zero => exact Fin.elim0 b
    | succ k' =>
      let sr : Fin (k' + 1) → ℤ := fun x => if c x = j₀ then -1 else 1
      have hAT_tu : IsTotallyUnimodular A.transpose :=
        (isTotallyUnimodular_iff_mathlib_priv _).mpr
          ((isTotallyUnimodular_iff_mathlib_priv A).mp hTU).transpose
      have hsub_tr : B.transpose.submatrix c r =
          Matrix.of fun x y => sr x * (tuPivot A.transpose j₀ i₀).submatrix c r x y * 1 := by
        ext x y
        by_cases hj : c x = j₀ <;>
          simp [B, sr, hri y, hj, Matrix.transpose_apply]
        ring
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, hsub_tr]
      exact isTriSign_det_scale
        (fun x => by
          dsimp only [sr]
          split_ifs <;> grind)
        (fun _ => Or.inr (Or.inr rfl))
        (tuPivot_row_only_minor A.transpose j₀ i₀ hp hAT_tu hc hr b hb hri)
  · push Not at hri hcj
    have hp_abs : |A i₀ j₀| = 1 := by rcases hp with h | h <;> simp [h]
    have hbig := (isTriSign_iff_abs_le_one _).mp
      (hTU (k + 1) (Fin.cons i₀ r) (Fin.cons j₀ c)
        (Fin.cons_injective_of_injective (by simpa [Set.mem_range] using hri) hr)
        (Fin.cons_injective_of_injective (by simpa [Set.mem_range] using hcj) hc))
    rw [det_cons_tuPivot A i₀ j₀ hp r c hri hcj, abs_mul, hp_abs, one_mul] at hbig
    exact (isTriSign_iff_abs_le_one _).mpr hbig

private theorem appendRowVec_tu {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) (w : Fin n → ℤ)
    (hw : (∀ j, w j = 0) ∨ ∃ j₀ : Fin n, (w j₀ = 1 ∨ w j₀ = -1) ∧ ∀ j ≠ j₀, w j = 0) :
    IsTotallyUnimodular (appendRowVec A w) := by
  have hA := (isTotallyUnimodular_iff_mathlib_priv A).mp hTU
  let B : Matrix (Fin 1) (Fin n) ℤ := fun _ j => w j
  have hFB : _root_.Matrix.IsTotallyUnimodular (Matrix.fromRows A B) := by
    refine hA.fromRows_unitlike fun ⟨j_def⟩ _ => ?_
    rcases hw with hz | ⟨j₀, hj₀, hrest⟩
    · exact ⟨j_def, SignType.zero, funext fun j => by simp [B, hz j]⟩
    · obtain ⟨s, hs⟩ : ∃ s : SignType, (s : ℤ) = w j₀ :=
        (isTriSign_iff_range_signType _).mp (by grind)
      refine ⟨j₀, s, funext fun j => ?_⟩
      by_cases hj : j = j₀
      · subst hj
        simp [B, hs]
      · simp [B, hrest j hj, Pi.single_eq_of_ne hj]
  let f : Fin (m + 1) → Fin m ⊕ Fin 1 :=
    fun i => if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr 0
  have heq : appendRowVec A w = (Matrix.fromRows A B).submatrix f id := by
    ext i j
    simp only [appendRowVec, f, Matrix.submatrix_apply, id_eq]
    split_ifs <;> rfl
  rw [heq]
  exact (isTotallyUnimodular_iff_mathlib_priv _).mpr (hFB.submatrix f id)

/-- Complete closure algebra and involutive `±1` pivot invariance (`iff`) of
`IsTotallyUnimodular`: transpose, arbitrary submatrices, row/column permutations, `{-1, 0, 1}`
row/column scaling, appending zero or `±e_k` unit columns/rows, duplicating any column/row, and
Gaussian/Schur pivoting (`tuPivot`). -/
theorem isTotallyUnimodular_closure_and_pivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A.transpose ↔ IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A →
      ∀ {p q : ℕ} (r : Fin p → Fin m) (c : Fin q → Fin n),
        IsTotallyUnimodular (A.submatrix r c)) ∧
    (∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      IsTotallyUnimodular (A.submatrix σ τ) ↔ IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A →
      ∀ (sr : Fin m → ℤ) (sc : Fin n → ℤ),
        (∀ i, IsTriSign (sr i)) → (∀ j, IsTriSign (sc j)) →
        IsTotallyUnimodular (fun i j => sr i * A i j * sc j)) ∧
    (IsTotallyUnimodular A →
      ∀ v : Fin m → ℤ,
        ((∀ i, v i = 0) ∨ ∃ i₀ : Fin m, (v i₀ = 1 ∨ v i₀ = -1) ∧ ∀ i ≠ i₀, v i = 0) →
        IsTotallyUnimodular (appendColVec A v)) ∧
    (IsTotallyUnimodular A →
      ∀ w : Fin n → ℤ,
        ((∀ j, w j = 0) ∨ ∃ j₀ : Fin n, (w j₀ = 1 ∨ w j₀ = -1) ∧ ∀ j ≠ j₀, w j = 0) →
        IsTotallyUnimodular (appendRowVec A w)) ∧
    (IsTotallyUnimodular A →
      (∀ j₀ : Fin n, IsTotallyUnimodular (appendColVec A (fun i => A i j₀))) ∧
      (∀ i₀ : Fin m, IsTotallyUnimodular (appendRowVec A (fun j => A i₀ j)))) ∧
    (∀ (i₀ : Fin m) (j₀ : Fin n), A i₀ j₀ = 1 ∨ A i₀ j₀ = -1 →
      tuPivot (tuPivot A i₀ j₀) i₀ j₀ = A ∧
      (IsTotallyUnimodular (tuPivot A i₀ j₀) ↔ IsTotallyUnimodular A)) := by
  have htr : IsTotallyUnimodular A.transpose ↔ IsTotallyUnimodular A := by
    rw [isTotallyUnimodular_iff_mathlib_priv, isTotallyUnimodular_iff_mathlib_priv]
    exact _root_.Matrix.transpose_isTotallyUnimodular_iff A
  refine ⟨htr, ?_, ?_, ?_, ?_, fun hA w hw => appendRowVec_tu hA w hw, ?_, ?_⟩
  · intro hA _ _ r c
    exact (isTotallyUnimodular_iff_mathlib_priv _).mpr
      (((isTotallyUnimodular_iff_mathlib_priv A).mp hA).submatrix r c)
  · intro σ τ
    rw [isTotallyUnimodular_iff_mathlib_priv, isTotallyUnimodular_iff_mathlib_priv]
    exact _root_.Matrix.reindex_isTotallyUnimodular A σ.symm τ.symm
  · intro hA sr sc hsr hsc k r c hr hc
    exact isTriSign_det_scale (fun a => hsr (r a)) (fun b => hsc (c b)) (hA k r c hr hc)
  · intro hA v hv
    have heq : appendColVec A v = (appendRowVec A.transpose v).transpose := by
      ext i j
      simp [appendColVec, appendRowVec]
    rw [heq]
    exact (isTotallyUnimodular_iff_mathlib_priv _).mpr
      (((isTotallyUnimodular_iff_mathlib_priv _).mp (appendRowVec_tu (htr.mpr hA) v hv)).transpose)
  · intro hA
    have hAm := (isTotallyUnimodular_iff_mathlib_priv A).mp hA
    refine ⟨fun j₀ => ?_, fun i₀ => ?_⟩
    · let fc : Fin (n + 1) → Fin n := fun j => if h : j.val < n then ⟨j.val, h⟩ else j₀
      have heq : appendColVec A (fun i => A i j₀) = A.submatrix id fc := by
        ext i j
        simp only [appendColVec, fc, Matrix.submatrix_apply, id_eq]
        split_ifs <;> rfl
      exact heq ▸ (isTotallyUnimodular_iff_mathlib_priv _).mpr (hAm.submatrix id fc)
    · let fr : Fin (m + 1) → Fin m := fun i => if h : i.val < m then ⟨i.val, h⟩ else i₀
      have heq : appendRowVec A (fun j => A i₀ j) = A.submatrix fr id := by
        ext i j
        simp only [appendRowVec, fr, Matrix.submatrix_apply, id_eq]
        split_ifs <;> rfl
      exact heq ▸ (isTotallyUnimodular_iff_mathlib_priv _).mpr (hAm.submatrix fr id)
  · intro i₀ j₀ hp
    have hinv := tuPivot_involutive A i₀ j₀ hp
    refine ⟨hinv, ⟨fun hB => ?_, isTotallyUnimodular_tuPivot_of_tu A i₀ j₀ hp⟩⟩
    have hBB := isTotallyUnimodular_tuPivot_of_tu (tuPivot A i₀ j₀) i₀ j₀
      (by simpa [tuPivot_self] using hp) hB
    rwa [hinv] at hBB

end Cslib.Matrix.TotalUnimodularity
