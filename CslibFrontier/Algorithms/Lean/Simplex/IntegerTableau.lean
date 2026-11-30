/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact integer tableau pivoting and lexicographic minimum-ratio rule

This module implements division-exact (Bareiss-style) integer tableau pivoting and the
lexicographic minimum-ratio test for linear systems `A z = b`, `z ≥ 0`
([vonStengel2007], Sections 3.5–3.6, eqs. (3.11)–(3.19), Exercises 3.8 and 3.10).

Given an integer constraint matrix `A : Matrix (Fin r) ι ℤ` and right-hand side `b : Fin r → ℤ`,
an `IntegerTableau r ι` maintains an ordered array of basic variables `basis : Fin r → ι`, an
integer tableau matrix `mat : Matrix (Fin r) ι ℤ`, an integer right-hand side `rhs : Fin r → ℤ`,
and a positive basis determinant `detVal : ℤ`. The validity invariant (`IntegerTableau.IsValid`)
asserts that with `B := A.submatrix id T.basis` and `σ := B.det.sign`, `B.det ≠ 0`,
`detVal = σ * B.det > 0`, `mat = (σ • B.adjugate) * A`, and `rhs = (σ • B.adjugate) *ᵥ b`, so
that the basic columns of `mat` equal `detVal • 1` ([vonStengel2007], eq. (3.17)).

When pivoting on leaving row `pRow` and entering variable `enter` with positive pivot element
`p = T.mat pRow enter > 0`, row `pRow` is kept unchanged, and every other row `i ≠ pRow` is
replaced by `(p * row_i - T.mat i enter * row_pRow) / T.detVal` ([vonStengel2007], Exercise 3.8).
The algebraic identity `F * C = d • C'` proves that `T.detVal` divides every numerator exactly
(`IsValid.detVal_dvd_pivotMat`, `IsValid.detVal_dvd_pivotRhs`), that `pivot` preserves `IsValid`
(`IsValid.pivot`), and that all intermediate integer entries satisfy the factorial determinant
bound `r! * H ^ r` (`IsValid.abs_mat_le`, `IsValid.abs_rhs_le`).

When `A` contains an identity slack block `A.submatrix id slack = 1`, the cofactor matrix
`C = σ • B.adjugate` is stored verbatim in the slack columns `T.mat.submatrix id slack`
([vonStengel2007], eq. (3.19)). Ordering the augmented right-hand side rows `(rhs i, C i 0, ...,
C i (r - 1))` lexicographically (`lexRow`, `IsLexFeasible`) resolves degeneracy without cycling:
invertibility of `C` makes the integer cross-multiplied lexico-minimum ratio test
(`lexMinRatioRow?`, [vonStengel2007], Exercise 3.10) yield a unique leaving row whenever the
entering column has a positive entry (`IsValid.lexMinRatioRow?_eq_some_iff`), preserves
lexicographic feasibility (`IsValid.isLexFeasible_pivot`), depends only on the basis set
(`IsValid.lex_perm`), and is an exact involution (`IsValid.lexPivot_involutive`).

## Main definitions

* `Cslib.Algorithms.Lean.Simplex.LexLt`: computable strict lexicographic order on `Fin n → ℤ`.
* `Cslib.Algorithms.Lean.Simplex.IntegerTableau`: integer tableau with ordered basic-variable array.
* `Cslib.Algorithms.Lean.Simplex.IntegerTableau.init`, `pivot`: initialization and exact pivot.
* `Cslib.Algorithms.Lean.Simplex.IntegerTableau.IsValid`: cofactor/determinant invariant (3.17).
* `Cslib.Algorithms.Lean.Simplex.IntegerTableau.basicSolRat`: rational basic solution over `ℚ`.
* `Cslib.Algorithms.Lean.Simplex.IntegerTableau.lexRow`, `IsLexFeasible`, `lexRatioLt`,
  `lexMinRatioRow?`: lexicographic perturbation (3.19) and ratio test (Exercise 3.10).

## Main results

* `Cslib.Algorithms.Lean.Simplex.IntegerTableau.IsValid.detVal_dvd_pivotMat`,
  `IsValid.detVal_dvd_pivotRhs`: exact integer divisibility of pivot numerators (Section 3.5,
  Exercise 3.8).
* `Cslib.Algorithms.Lean.Simplex.IntegerTableau.IsValid.pivot`: pivoting preserves `IsValid`.
* `Cslib.Algorithms.Lean.Simplex.IntegerTableau.IsValid.abs_mat_le`, `IsValid.abs_rhs_le`:
  Leibniz/Cramer magnitude bound `r! * H ^ r` on all tableau entries.
* `Cslib.Algorithms.Lean.Simplex.IntegerTableau.IsValid.lexMinRatioRow?_eq_some_iff`,
  `IsValid.isLexFeasible_pivot`, `IsValid.lexPivot_involutive`: uniqueness, feasibility
  preservation, and exact reversibility of lexicographic integer pivoting (Section 3.6,
  Exercise 3.10).

## References

* [B. von Stengel, *Equilibrium Computation for Two-Player Games in Strategic and Extensive
  Form*][vonStengel2007], Sections 3.5–3.6 (pp. 63–66) and Exercises 3.8, 3.10 (p. 78)
-/

public section

namespace Cslib.Algorithms.Lean.Simplex

open Finset Matrix

/-! ### Computable lexicographic order on `Fin n → ℤ` -/

/-- Computable strict lexicographic order on integer tuples `Fin n → ℤ`. -/
@[expose] def LexLt {n : ℕ} (u v : Fin n → ℤ) : Prop :=
  ∃ k : Fin n, (∀ j : Fin n, j < k → u j = v j) ∧ u k < v k

/-- Computable lexicographic positivity on `Fin n → ℤ`: the first nonzero coordinate is positive. -/
@[expose] def IsLexPos {n : ℕ} (v : Fin n → ℤ) : Prop :=
  LexLt 0 v

instance instDecidableLexLt {n : ℕ} (u v : Fin n → ℤ) : Decidable (LexLt u v) :=
  Fintype.decidableExistsFintype

instance instDecidableIsLexPos {n : ℕ} (v : Fin n → ℤ) : Decidable (IsLexPos v) :=
  instDecidableLexLt 0 v

theorem lexLt_irrefl {n : ℕ} (u : Fin n → ℤ) : ¬ LexLt u u := by
  rintro ⟨k, -, hk⟩
  exact lt_irrefl _ hk

theorem lexLt_asymm {n : ℕ} {u v : Fin n → ℤ} (h : LexLt u v) : ¬ LexLt v u := by
  rintro ⟨k₂, h₂, hlt₂⟩
  obtain ⟨k₁, h₁, hlt₁⟩ := h
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := h₂ k₁ hlt
    linarith
  · linarith
  · have := h₁ k₂ hgt
    linarith

theorem lexLt_trans {n : ℕ} {u v w : Fin n → ℤ} (huv : LexLt u v) (hvw : LexLt v w) :
    LexLt u w := by
  obtain ⟨k₁, h₁, hlt₁⟩ := huv
  obtain ⟨k₂, h₂, hlt₂⟩ := hvw
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun j hj => (h₁ j hj).trans (h₂ j (hj.trans hlt)), ?_⟩
    rw [← h₂ k₁ hlt]
    exact hlt₁
  · exact ⟨k₁, fun j hj => (h₁ j hj).trans (h₂ j hj), hlt₁.trans hlt₂⟩
  · refine ⟨k₂, fun j hj => (h₁ j (hj.trans hgt)).trans (h₂ j hj), ?_⟩
    rw [h₁ k₂ hgt]
    exact hlt₂

theorem lexLt_trichotomous {n : ℕ} (u v : Fin n → ℤ) : LexLt u v ∨ u = v ∨ LexLt v u := by
  by_cases heq : u = v
  · exact Or.inr (Or.inl heq)
  · have hne : ∃ k : Fin n, u k ≠ v k := Function.ne_iff.1 heq
    have hfin : (Finset.univ.filter fun k : Fin n => u k ≠ v k).Nonempty := by
      obtain ⟨k, hk⟩ := hne
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
    let k₀ := (Finset.univ.filter fun k : Fin n => u k ≠ v k).min' hfin
    have hk₀_mem : k₀ ∈ Finset.univ.filter fun k : Fin n => u k ≠ v k := Finset.min'_mem _ hfin
    have hk₀_ne : u k₀ ≠ v k₀ := (Finset.mem_filter.1 hk₀_mem).2
    have hprefix : ∀ j : Fin n, j < k₀ → u j = v j := by
      intro j hj
      by_contra hju
      have hj_mem : j ∈ Finset.univ.filter fun k : Fin n => u k ≠ v k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ j, hju⟩
      exact not_le_of_gt hj (Finset.min'_le _ _ hj_mem)
    rcases lt_or_gt_of_ne hk₀_ne with hlt | hgt
    · exact Or.inl ⟨k₀, hprefix, hlt⟩
    · exact Or.inr (Or.inr ⟨k₀, fun j hj => (hprefix j hj).symm, hgt⟩)

theorem lexLt_iff_isLexPos_sub {n : ℕ} {u v : Fin n → ℤ} :
    LexLt u v ↔ IsLexPos (v - u) := by
  constructor
  · rintro ⟨k, hpref, hk⟩
    exact ⟨k, fun j hj => by simp [hpref j hj], by simpa using sub_pos.2 hk⟩
  · rintro ⟨k, hpref, hk⟩
    refine ⟨k, fun j hj => ?_, ?_⟩
    · have := hpref j hj
      simp only [Pi.zero_apply, Pi.sub_apply] at this
      linarith
    · simp only [Pi.zero_apply, Pi.sub_apply] at hk
      linarith

theorem isLexPos_smul_iff {n : ℕ} {c : ℤ} (hc : 0 < c) {v : Fin n → ℤ} :
    IsLexPos (c • v) ↔ IsLexPos v := by
  constructor
  · rintro ⟨k, hpref, hk⟩
    refine ⟨k, fun j hj => ?_, ?_⟩
    · have := hpref j hj
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
      exact ((mul_eq_zero.1 this.symm).resolve_left hc.ne').symm
    · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hk
      exact pos_of_mul_pos_right hk hc.le
  · rintro ⟨k, hpref, hk⟩
    refine ⟨k, fun j hj => ?_, ?_⟩
    · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, ← hpref j hj, mul_zero]
    · simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hc hk

theorem lexLt_smul_iff {n : ℕ} {c : ℤ} (hc : 0 < c) {u v : Fin n → ℤ} :
    LexLt (c • u) (c • v) ↔ LexLt u v := by
  rw [lexLt_iff_isLexPos_sub, ← smul_sub, isLexPos_smul_iff hc, ← lexLt_iff_isLexPos_sub]

theorem isLexPos_add {n : ℕ} {u v : Fin n → ℤ} (hu : IsLexPos u) (hv : IsLexPos v) :
    IsLexPos (u + v) := by
  obtain ⟨k₁, h₁, hlt₁⟩ := hu
  obtain ⟨k₂, h₂, hlt₂⟩ := hv
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · refine ⟨k₁, fun j hj => ?_, ?_⟩
    · simp only [Pi.zero_apply, Pi.add_apply, ← h₁ j hj, ← h₂ j (hj.trans hlt), add_zero]
    · simp only [Pi.zero_apply, Pi.add_apply, ← h₂ k₁ hlt, add_zero]
      exact hlt₁
  · refine ⟨k₁, fun j hj => ?_, ?_⟩
    · simp only [Pi.zero_apply, Pi.add_apply, ← h₁ j hj, ← h₂ j hj, add_zero]
    · simp only [Pi.zero_apply, Pi.add_apply]
      exact add_pos hlt₁ hlt₂
  · refine ⟨k₂, fun j hj => ?_, ?_⟩
    · simp only [Pi.zero_apply, Pi.add_apply, ← h₁ j (hj.trans hgt), ← h₂ j hj, add_zero]
    · simp only [Pi.zero_apply, Pi.add_apply, ← h₁ k₂ hgt, zero_add]
      exact hlt₂

theorem isLexPos_add_smul_nonneg {n : ℕ} {u v : Fin n → ℤ} {c : ℤ}
    (hu : IsLexPos u) (hv : IsLexPos v) (hc : 0 ≤ c) : IsLexPos (u + c • v) := by
  rcases hc.eq_or_lt with rfl | hpos
  · simpa using hu
  · exact isLexPos_add hu ((isLexPos_smul_iff hpos).2 hv)

theorem isLexPos_zero_le {n : ℕ} [NeZero n] {v : Fin n → ℤ} (hv : IsLexPos v) : 0 ≤ v 0 := by
  obtain ⟨k, hpref, hk⟩ := hv
  rcases eq_or_ne k 0 with rfl | hne
  · exact hk.le
  · have h0 : (0 : Fin n) < k := Fin.pos_iff_ne_zero.2 hne
    have h0eq := hpref 0 h0
    simp only [Pi.zero_apply] at h0eq
    linarith

/-! ### Exact integer tableau -/

private theorem int_sign_sq_of_ne_zero {z : ℤ} (hz : z ≠ 0) : z.sign * z.sign = 1 := by
  rcases lt_or_gt_of_ne hz with h | h
  · simp [Int.sign_eq_neg_one_of_neg h]
  · simp [Int.sign_eq_one_of_pos h]

/-- An exact integer pivoting tableau for `A z = b` with `r` rows and variable index type `ι`
([vonStengel2007], Sections 3.5–3.6, eqs. (3.17) and (3.19), Exercise 3.10). -/
@[ext]
structure IntegerTableau (r : ℕ) (ι : Type*) where
  /-- Ordered array of basic variables, one per row (`Exercise 3.10`). -/
  basis : Fin r → ι
  /-- Current integer tableau matrix `C * A`. -/
  mat : Matrix (Fin r) ι ℤ
  /-- Current integer right-hand side `C *ᵥ b`. -/
  rhs : Fin r → ℤ
  /-- Current positive basis determinant `|det (A.submatrix id basis)|`. -/
  detVal : ℤ

namespace IntegerTableau

variable {r : ℕ} {ι : Type*}

/-- Initialize an integer tableau from `(A, b)` and an initial identity basis `slack`. -/
@[expose] def init (A : Matrix (Fin r) ι ℤ) (b : Fin r → ℤ) (slack : Fin r → ι) :
    IntegerTableau r ι where
  basis := slack
  mat := A
  rhs := b
  detVal := 1

/-- Exact integer pivot on leaving row `pRow` and entering variable `enter`
([vonStengel2007], Section 3.5, Exercise 3.8): row `pRow` stays unchanged, and every row `i ≠ pRow`
is replaced by `(p * row_i - T.mat i enter * row_pRow) / T.detVal` where `p = T.mat pRow enter`. -/
@[expose] def pivot (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι) : IntegerTableau r ι :=
  let p := T.mat pRow enter
  let d := T.detVal
  { basis := Function.update T.basis pRow enter
    mat := Matrix.of fun i j =>
      if i = pRow then T.mat pRow j
      else (p * T.mat i j - T.mat i enter * T.mat pRow j) / d
    rhs := fun i =>
      if i = pRow then T.rhs pRow
      else (p * T.rhs i - T.mat i enter * T.rhs pRow) / d
    detVal := p }

@[simp]
theorem pivot_basis (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι) :
    (T.pivot pRow enter).basis = Function.update T.basis pRow enter :=
  rfl

@[simp]
theorem pivot_detVal (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι) :
    (T.pivot pRow enter).detVal = T.mat pRow enter :=
  rfl

@[simp]
theorem pivot_mat_self (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι) (j : ι) :
    (T.pivot pRow enter).mat pRow j = T.mat pRow j := by
  simp [pivot]

theorem pivot_mat_of_ne (T : IntegerTableau r ι) {pRow i : Fin r} (hi : i ≠ pRow) (enter j : ι) :
    (T.pivot pRow enter).mat i j =
      (T.mat pRow enter * T.mat i j - T.mat i enter * T.mat pRow j) / T.detVal := by
  simp [pivot, hi]

@[simp]
theorem pivot_rhs_self (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι) :
    (T.pivot pRow enter).rhs pRow = T.rhs pRow := by
  simp [pivot]

theorem pivot_rhs_of_ne (T : IntegerTableau r ι) {pRow i : Fin r} (hi : i ≠ pRow) (enter : ι) :
    (T.pivot pRow enter).rhs i =
      (T.mat pRow enter * T.rhs i - T.mat i enter * T.rhs pRow) / T.detVal := by
  simp [pivot, hi]

/-- The finite set of basic variables of `T`. -/
@[expose] def basisSet [DecidableEq ι] (T : IntegerTableau r ι) : Finset ι :=
  Finset.univ.image T.basis

/-- Validity invariant of an integer tableau for `(A, b)` ([vonStengel2007], eq. (3.17)):
with basis matrix `B = A.submatrix id T.basis` and sign `σ = B.det.sign`, `B.det ≠ 0`,
`detVal = σ * B.det > 0`, `mat = (σ • adjugate B) * A`, and `rhs = (σ • adjugate B) *ᵥ b`. -/
structure IsValid (A : Matrix (Fin r) ι ℤ) (b : Fin r → ℤ) (T : IntegerTableau r ι) : Prop where
  detVal_pos : 0 < T.detVal
  det_basis_ne_zero : (A.submatrix id T.basis).det ≠ 0
  detVal_eq : T.detVal = (A.submatrix id T.basis).det.sign * (A.submatrix id T.basis).det
  mat_eq : T.mat = ((A.submatrix id T.basis).det.sign • (A.submatrix id T.basis).adjugate) * A
  rhs_eq : T.rhs = ((A.submatrix id T.basis).det.sign • (A.submatrix id T.basis).adjugate) *ᵥ b

/-- `init` is valid whenever the initial slack columns form the identity matrix `1`. -/
theorem isValid_init {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1) : (init A b slack).IsValid A b where
  detVal_pos := zero_lt_one
  det_basis_ne_zero := by simp [init, hslack]
  detVal_eq := by simp [init, hslack]
  mat_eq := by simp [init, hslack]
  rhs_eq := by simp [init, hslack]

namespace IsValid

variable {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {T : IntegerTableau r ι}

private theorem mat_submatrix_eq (hT : T.IsValid A b) {s : ℕ} (cols : Fin s → ι) :
    T.mat.submatrix id cols =
      ((A.submatrix id T.basis).det.sign • (A.submatrix id T.basis).adjugate) *
        (A.submatrix id cols) := by
  rw [hT.mat_eq]
  ext i j
  simp [Matrix.mul_apply]

/-- The basic columns of `T.mat` form `T.detVal • 1`. -/
theorem mat_submatrix_basis (hT : T.IsValid A b) :
    T.mat.submatrix id T.basis = T.detVal • (1 : Matrix (Fin r) (Fin r) ℤ) := by
  rw [hT.mat_submatrix_eq T.basis, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul,
    ← hT.detVal_eq]

/-- Each basic column `T.basis j` equals `T.detVal` in row `j` and `0` elsewhere. -/
theorem mat_basis_apply (hT : T.IsValid A b) (i j : Fin r) :
    T.mat i (T.basis j) = if i = j then T.detVal else 0 := by
  have h := congrFun (congrFun hT.mat_submatrix_basis i) j
  simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h

/-- The basis array `T.basis` is injective. -/
theorem basis_injective (hT : T.IsValid A b) : Function.Injective T.basis := by
  intro i j hij
  have h := hT.mat_basis_apply i j
  rw [← hij, hT.mat_basis_apply i i, ite_eq_left rfl] at h
  by_contra hne
  rw [ite_eq_right hne] at h
  exact hT.detVal_pos.ne' h

/-- The basis set has cardinality `r`. -/
theorem card_basisSet [DecidableEq ι] (hT : T.IsValid A b) : T.basisSet.card = r := by
  rw [basisSet, Finset.card_image_of_injective _ hT.basis_injective, Finset.card_fin]

/-- When `A.submatrix id slack = 1`, the slack columns of `T.mat` store the cofactor matrix
`σ • adjugate B` ([vonStengel2007], eq. (3.19)). -/
theorem mat_submatrix_slack (hT : T.IsValid A b) {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1) :
    T.mat.submatrix id slack =
      (A.submatrix id T.basis).det.sign • (A.submatrix id T.basis).adjugate := by
  rw [hT.mat_submatrix_eq slack, hslack, Matrix.mul_one]

/-- Two valid tableaux with the same ordered basis are identical. -/
theorem eq_of_basis_eq {T₁ T₂ : IntegerTableau r ι} (h₁ : T₁.IsValid A b) (h₂ : T₂.IsValid A b)
    (hb : T₁.basis = T₂.basis) : T₁ = T₂ := by
  cases T₁; cases T₂
  dsimp only at hb
  subst hb
  have hdet := h₁.detVal_eq.trans h₂.detVal_eq.symm
  have hmat := h₁.mat_eq.trans h₂.mat_eq.symm
  have hrhs := h₁.rhs_eq.trans h₂.rhs_eq.symm
  congr

/-- Permuting the ordered basis permutes the rows of a valid tableau without changing `detVal`. -/
theorem of_basis_comp_perm {T₁ T₂ : IntegerTableau r ι} (h₁ : T₁.IsValid A b) (h₂ : T₂.IsValid A b)
    (π : Equiv.Perm (Fin r)) (hb : T₂.basis = T₁.basis ∘ π) :
    T₂.detVal = T₁.detVal ∧ (∀ i j, T₂.mat i j = T₁.mat (π i) j) ∧
      ∀ i, T₂.rhs i = T₁.rhs (π i) := by
  let B₁ := A.submatrix id T₁.basis
  let B₂ := A.submatrix id T₂.basis
  let C₁ := B₁.det.sign • B₁.adjugate
  let C₂ := B₂.det.sign • B₂.adjugate
  have hB₂ : B₂ = B₁.submatrix id π := by
    ext i j; simp [B₁, B₂, hb]
  have hdetVal : T₂.detVal = T₁.detVal := by
    rw [h₂.detVal_eq, h₁.detVal_eq, Int.sign_mul_self_eq_abs, Int.sign_mul_self_eq_abs]
    change |B₂.det| = |B₁.det|
    rw [hB₂, Matrix.det_permute', abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hC₂ : C₂ = C₁.submatrix π id := by
    have hC₁B₁ : C₁ * B₁ = T₁.detVal • (1 : Matrix (Fin r) (Fin r) ℤ) := by
      calc C₁ * B₁ = B₁.det.sign • (B₁.adjugate * B₁) := Matrix.smul_mul ..
        _ = B₁.det.sign • (B₁.det • 1) := by rw [Matrix.adjugate_mul]
        _ = T₁.detVal • 1 := by rw [smul_smul, ← h₁.detVal_eq]
    have hmul : (C₁.submatrix π id) * B₂ = T₁.detVal • (1 : Matrix (Fin r) (Fin r) ℤ) := by
      ext i j
      have h1 := congrFun (congrFun hC₁B₁ (π i)) (π j)
      simpa [Matrix.mul_apply, B₁, B₂, hb, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        π.injective.eq_iff] using h1
    have hmul₂ : C₂ * B₂ = T₁.detVal • (1 : Matrix (Fin r) (Fin r) ℤ) := by
      calc C₂ * B₂ = B₂.det.sign • (B₂.adjugate * B₂) := Matrix.smul_mul ..
        _ = B₂.det.sign • (B₂.det • 1) := by rw [Matrix.adjugate_mul]
        _ = T₂.detVal • 1 := by rw [smul_smul, ← h₂.detVal_eq]
        _ = T₁.detVal • 1 := by rw [hdetVal]
    have hright : (C₂ * B₂) * B₂.adjugate = ((C₁.submatrix π id) * B₂) * B₂.adjugate := by
      rw [hmul₂, hmul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one] at hright
    ext i j
    have hij := congrFun (congrFun hright i) j
    exact mul_left_cancel₀ h₂.det_basis_ne_zero
      (by simpa [Matrix.smul_apply, smul_eq_mul] using hij)
  refine ⟨hdetVal, fun i j => ?_, fun i => ?_⟩
  · rw [h₂.mat_eq, h₁.mat_eq]
    change (C₂ * A) i j = (C₁ * A) (π i) j
    rw [hC₂]
    simp [Matrix.mul_apply]
  · rw [h₂.rhs_eq, h₁.rhs_eq]
    change (C₂ *ᵥ b) i = (C₁ *ᵥ b) (π i)
    rw [hC₂]
    simp [Matrix.mulVec, dotProduct]

/-! ### Exact pivot divisibility and invariant preservation (Section 3.5, Exercise 3.8) -/

/-- Auxiliary integer row-operation matrix implementing the numerator step of `pivot`
([vonStengel2007], eqs. (3.12)–(3.15), Exercise 3.8). -/
private def pivotOp (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι) :
    Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i k =>
    if i = pRow then (if k = pRow then T.detVal else 0)
    else if k = i then T.mat pRow enter
    else if k = pRow then -T.mat i enter
    else 0

private theorem pivotOp_mul_apply {α : Type*} (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι)
    (M : Matrix (Fin r) α ℤ) (i : Fin r) (j : α) :
    (pivotOp T pRow enter * M) i j =
      if i = pRow then T.detVal * M pRow j
      else T.mat pRow enter * M i j - T.mat i enter * M pRow j := by
  by_cases hi : i = pRow
  · subst hi
    rw [ite_eq_left rfl, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [pivotOp]
    · intro k _ hk; simp [pivotOp, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hi, Matrix.mul_apply,
      ← Finset.sum_subset (s₁ := {i, pRow}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hi]
      have hne : pRow ≠ i := Ne.symm hi
      simp [pivotOp, hi, hne]
      ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [pivotOp, hi, hk.1, hk.2]

private theorem pivotOp_mulVec_apply (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι)
    (v : Fin r → ℤ) (i : Fin r) :
    (pivotOp T pRow enter *ᵥ v) i =
      if i = pRow then T.detVal * v pRow
      else T.mat pRow enter * v i - T.mat i enter * v pRow := by
  have h := pivotOp_mul_apply T pRow enter (Matrix.of fun k (_ : Unit) => v k) i ()
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

private theorem pivotOp_mul_C_eq_detVal_smul (hT : T.IsValid A b) (pRow : Fin r) (enter : ι)
    (hp : 0 < T.mat pRow enter) :
    let B := A.submatrix id T.basis
    let B' := A.submatrix id (Function.update T.basis pRow enter)
    let C := B.det.sign • B.adjugate
    let C' := B'.det.sign • B'.adjugate
    B'.det ≠ 0 ∧ B'.det.sign = B.det.sign ∧
      B'.det.sign * B'.det = T.mat pRow enter ∧
      pivotOp T pRow enter * C = T.detVal • C' := by
  intro B B' C C'
  set d := T.detVal with hd_def
  set p := T.mat pRow enter with hp_def
  set σ := B.det.sign with hσ_def
  have hσ_sq : σ * σ = 1 := int_sign_sq_of_ne_zero hT.det_basis_ne_zero
  let D : Matrix (Fin r) (Fin r) ℤ := Matrix.diagonal fun _ => d
  let E : Matrix (Fin r) (Fin r) ℤ := D.updateCol pRow (fun i => T.mat i enter)
  have hCB : C * B = D := by
    calc C * B = σ • (B.adjugate * B) := Matrix.smul_mul ..
      _ = σ • (B.det • 1) := by rw [Matrix.adjugate_mul]
      _ = d • 1 := by rw [smul_smul, ← hT.detVal_eq]
      _ = D := by
          ext i j
          simp [D, Matrix.diagonal, Matrix.smul_apply, Matrix.one_apply]
  have hCB' : C * B' = E := by
    ext i j
    rcases eq_or_ne j pRow with rfl | hj
    · have h1 : (C * B') i j = (C * A) i enter := by
        simp [B', Matrix.mul_apply]
      rw [h1, ← hT.mat_eq]
      simp [E]
    · have h1 : (C * B') i j = (C * B) i j := by
        simp [B', B, Matrix.mul_apply, hj]
      rw [h1, hCB]
      simp [E, hj]
  have hFE : pivotOp T pRow enter * E = (d * p) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    ext i j
    rw [pivotOp_mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rcases eq_or_ne i pRow with rfl | hi
    · rw [ite_eq_left rfl]
      rcases eq_or_ne j i with rfl | hj
      · simp [E, p, d]
      · simp [E, D, Matrix.diagonal, hj, Ne.symm hj]
    · rw [ite_eq_right hi]
      rcases eq_or_ne j pRow with rfl | hj
      · simp [E, hi, p]; ring
      · rcases eq_or_ne j i with rfl | hji
        · simp [E, D, Matrix.diagonal, hj, Ne.symm hi, p, d]
          ring
        · simp [E, D, Matrix.diagonal, hj, Ne.symm hji, Ne.symm hj]
  have hr : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) pRow.isLt)
  have hdetE : E.det = d ^ (r - 1) * p := by
    have hcr : E.det = Matrix.cramer D (fun i => T.mat i enter) pRow := by
      rw [Matrix.cramer_apply]
    rw [hcr, Matrix.cramer_eq_adjugate_mulVec]
    have hadj : D.adjugate = d ^ (r - 1) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
      have hmul : D.adjugate * D = (d ^ (r - 1) • (1 : Matrix (Fin r) (Fin r) ℤ)) * D := by
        have hDdet : D.det = d ^ r := by simp [D]
        rw [Matrix.adjugate_mul, hDdet, Matrix.smul_mul, Matrix.one_mul]
        ext i j
        simp only [D, Matrix.diagonal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.of_apply]
        rcases eq_or_ne i j with rfl | hij
        · simp only [↓reduceIte, mul_one]
          rw [← pow_succ, hr]
        · simp [hij]
      ext i j
      have hij := congrFun (congrFun hmul i) j
      have hmulD (M : Matrix (Fin r) (Fin r) ℤ) : (M * D) i j = M i j * d := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [D]
        · intro k _ hk; simp [D, hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmulD, hmulD] at hij
      exact mul_right_cancel₀ hT.detVal_pos.ne' hij
    rw [hadj, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hdetC : C.det = σ * d ^ (r - 1) := by
    have hdetCB := congrArg Matrix.det hCB
    rw [Matrix.det_mul, show D.det = d ^ r by simp [D]] at hdetCB
    have hBdet : B.det = σ * d := by
      calc B.det = (σ * σ) * B.det := by rw [hσ_sq, one_mul]
        _ = σ * d := by rw [mul_assoc, ← hT.detVal_eq]
    have hmul : C.det * (σ * d) = d ^ (r - 1) * d := by
      rw [← hBdet, hdetCB, ← pow_succ, hr]
    have h1 : C.det * σ = d ^ (r - 1) := mul_right_cancel₀ hT.detVal_pos.ne' (by linarith)
    calc C.det = C.det * (σ * σ) := by rw [hσ_sq, mul_one]
      _ = σ * (C.det * σ) := by ring
      _ = σ * d ^ (r - 1) := by rw [h1]
  have hσB' : σ * B'.det = p := by
    have h1 := congrArg Matrix.det hCB'
    rw [Matrix.det_mul, hdetC, hdetE] at h1
    have hpow_ne : d ^ (r - 1) ≠ 0 := pow_ne_zero _ hT.detVal_pos.ne'
    exact mul_left_cancel₀ hpow_ne (by linarith)
  have hB'_ne : B'.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hσB'
    exact hp.ne hσB'
  have hsign_eq : B'.det.sign = σ := by
    have hB'val : B'.det = σ * p := by
      calc B'.det = (σ * σ) * B'.det := by rw [hσ_sq, one_mul]
        _ = σ * p := by rw [mul_assoc, hσB']
    rw [hB'val]
    rcases lt_or_gt_of_ne hT.det_basis_ne_zero with hneg | hpos
    · have hσ : σ = -1 := Int.sign_eq_neg_one_of_neg hneg
      rw [hσ, neg_one_mul, Int.sign_eq_neg_one_of_neg (neg_lt_zero.2 hp)]
    · have hσ : σ = 1 := Int.sign_eq_one_of_pos hpos
      rw [hσ, one_mul, Int.sign_eq_one_of_pos hp]
  refine ⟨hB'_ne, hsign_eq, hsign_eq.symm ▸ hσB', ?_⟩
  have hleft : (pivotOp T pRow enter * C) * B' = (d • C') * B' := by
    rw [Matrix.mul_assoc, hCB', hFE, Matrix.smul_mul]
    calc (d * p) • (1 : Matrix (Fin r) (Fin r) ℤ)
        = d • (p • 1) := by rw [smul_smul]
      _ = d • ((B'.det.sign * B'.det) • 1) := by rw [hsign_eq, hσB']
      _ = d • (B'.det.sign • (B'.det • 1)) := by rw [← smul_smul]
      _ = d • (B'.det.sign • (B'.adjugate * B')) := by rw [Matrix.adjugate_mul]
      _ = d • (C' * B') := by rw [Matrix.smul_mul]
  have hright : B'.det • (pivotOp T pRow enter * C) = B'.det • (d • C') := by
    calc B'.det • (pivotOp T pRow enter * C)
        = (pivotOp T pRow enter * C) * (B'.det • (1 : Matrix (Fin r) (Fin r) ℤ)) := by
            rw [Matrix.mul_smul (pivotOp T pRow enter * C), Matrix.mul_one]
      _ = (pivotOp T pRow enter * C) * (B' * B'.adjugate) := by rw [Matrix.mul_adjugate]
      _ = ((pivotOp T pRow enter * C) * B') * B'.adjugate := by rw [← Matrix.mul_assoc]
      _ = ((d • C') * B') * B'.adjugate := by rw [hleft]
      _ = (d • C') * (B' * B'.adjugate) := by rw [Matrix.mul_assoc]
      _ = (d • C') * (B'.det • (1 : Matrix (Fin r) (Fin r) ℤ)) := by rw [Matrix.mul_adjugate]
      _ = B'.det • (d • C') := by rw [Matrix.mul_smul (d • C'), Matrix.mul_one]
  ext i j
  have hij := congrFun (congrFun hright i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hB'_ne hij

/-- **Exact integer divisibility of tableau pivot numerators** ([vonStengel2007], Section 3.5,
pp. 64–65, Exercise 3.8): for every non-pivot row `i ≠ pRow` and column `j`, the previous
determinant `T.detVal` divides `T.mat pRow enter * T.mat i j - T.mat i enter * T.mat pRow j`. -/
theorem detVal_dvd_pivotMat (hT : T.IsValid A b) {pRow i : Fin r} (hi : i ≠ pRow) (enter j : ι)
    (hp : 0 < T.mat pRow enter) :
    T.detVal ∣ T.mat pRow enter * T.mat i j - T.mat i enter * T.mat pRow j := by
  have hFC := (pivotOp_mul_C_eq_detVal_smul hT pRow enter hp).2.2.2
  let B' := A.submatrix id (Function.update T.basis pRow enter)
  let C' := B'.det.sign • B'.adjugate
  have hmat : pivotOp T pRow enter * T.mat = T.detVal • (C' * A) := by
    rw [hT.mat_eq, ← Matrix.mul_assoc, hFC, Matrix.smul_mul]
  have hij := congrFun (congrFun hmat i) j
  rw [pivotOp_mul_apply, ite_eq_right hi, Matrix.smul_apply, smul_eq_mul] at hij
  exact ⟨(C' * A) i j, hij⟩

/-- **Exact integer divisibility of right-hand side pivot numerators** ([vonStengel2007],
Section 3.5, Exercise 3.8). -/
theorem detVal_dvd_pivotRhs (hT : T.IsValid A b) {pRow i : Fin r} (hi : i ≠ pRow) (enter : ι)
    (hp : 0 < T.mat pRow enter) :
    T.detVal ∣ T.mat pRow enter * T.rhs i - T.mat i enter * T.rhs pRow := by
  have hFC := (pivotOp_mul_C_eq_detVal_smul hT pRow enter hp).2.2.2
  let B' := A.submatrix id (Function.update T.basis pRow enter)
  let C' := B'.det.sign • B'.adjugate
  have hrhs : pivotOp T pRow enter *ᵥ T.rhs = T.detVal • (C' *ᵥ b) := by
    rw [hT.rhs_eq, Matrix.mulVec_mulVec, hFC, Matrix.smul_mulVec]
  have hi_eq := congrFun hrhs i
  rw [pivotOp_mulVec_apply, ite_eq_right hi, Pi.smul_apply, smul_eq_mul] at hi_eq
  exact ⟨(C' *ᵥ b) i, hi_eq⟩

/-- **Integer pivoting preserves validity** ([vonStengel2007], Section 3.5, eq. (3.17)):
pivoting on a positive pivot element `T.mat pRow enter > 0` yields a valid tableau for `(A, b)`. -/
theorem pivot (hT : T.IsValid A b) (pRow : Fin r) (enter : ι) (hp : 0 < T.mat pRow enter) :
    (T.pivot pRow enter).IsValid A b := by
  obtain ⟨hB'_ne, -, hsignB', hFC⟩ := pivotOp_mul_C_eq_detVal_smul hT pRow enter hp
  let B' := A.submatrix id (Function.update T.basis pRow enter)
  let C' := B'.det.sign • B'.adjugate
  have hmat : pivotOp T pRow enter * T.mat = T.detVal • (C' * A) := by
    rw [hT.mat_eq, ← Matrix.mul_assoc, hFC, Matrix.smul_mul]
  have hrhs : pivotOp T pRow enter *ᵥ T.rhs = T.detVal • (C' *ᵥ b) := by
    rw [hT.rhs_eq, Matrix.mulVec_mulVec, hFC, Matrix.smul_mulVec]
  refine ⟨hp, hB'_ne, hsignB'.symm, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun hmat i) j
    rw [pivotOp_mul_apply, Matrix.smul_apply, smul_eq_mul] at hij
    change (T.pivot pRow enter).mat i j = (C' * A) i j
    rcases eq_or_ne i pRow with rfl | hi
    · rw [ite_eq_left rfl] at hij
      rw [pivot_mat_self]
      exact mul_left_cancel₀ hT.detVal_pos.ne' hij
    · rw [ite_eq_right hi] at hij
      rw [pivot_mat_of_ne T hi, hij, Int.mul_ediv_cancel_left _ hT.detVal_pos.ne']
  · funext i
    have hi_eq := congrFun hrhs i
    rw [pivotOp_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hi_eq
    change (T.pivot pRow enter).rhs i = (C' *ᵥ b) i
    rcases eq_or_ne i pRow with rfl | hi
    · rw [ite_eq_left rfl] at hi_eq
      rw [pivot_rhs_self]
      exact mul_left_cancel₀ hT.detVal_pos.ne' hi_eq
    · rw [ite_eq_right hi] at hi_eq
      rw [pivot_rhs_of_ne T hi, hi_eq, Int.mul_ediv_cancel_left _ hT.detVal_pos.ne']

/-- **Coefficient magnitude bound for integer tableau entries** ([vonStengel2007], Section 3.5,
p. 65): if every entry of `A` has absolute value at most `H`, then every entry of `T.mat` has
absolute value at most `r! * H ^ r`. -/
theorem abs_mat_le (hT : T.IsValid A b) {H : ℕ} (hA : ∀ i j, |A i j| ≤ H) (i : Fin r) (j : ι) :
    |T.mat i j| ≤ (Nat.factorial r * H ^ r : ℕ) := by
  rw [hT.mat_eq, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, abs_mul,
    Int.abs_sign_of_ne_zero hT.det_basis_ne_zero, one_mul]
  have hcr : ((A.submatrix id T.basis).adjugate * A) i j =
      Matrix.cramer (A.submatrix id T.basis) (fun k => A k j) i := by
    rw [Matrix.cramer_eq_adjugate_mulVec]
    rfl
  rw [hcr]
  simpa [Fintype.card_fin] using
    Matrix.abs_cramer_le (A := A.submatrix id T.basis) (b := fun k => A k j)
      (fun a c => hA a (T.basis c)) (fun a => hA a j) i

/-- **Coefficient magnitude bound for integer tableau right-hand sides** ([vonStengel2007],
Section 3.5, p. 65). -/
theorem abs_rhs_le (hT : T.IsValid A b) {H : ℕ} (hA : ∀ i j, |A i j| ≤ H) (hb : ∀ i, |b i| ≤ H)
    (i : Fin r) : |T.rhs i| ≤ (Nat.factorial r * H ^ r : ℕ) := by
  rw [hT.rhs_eq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul,
    Int.abs_sign_of_ne_zero hT.det_basis_ne_zero, one_mul, ← Matrix.cramer_eq_adjugate_mulVec]
  simpa [Fintype.card_fin] using
    Matrix.abs_cramer_le (A := A.submatrix id T.basis) (b := b)
      (fun a c => hA a (T.basis c)) hb i

end IsValid

/-! ### Rational basic solution and edge rays -/

/-- The rational basic solution `z : ι → ℚ` of `T`: `rhs i / detVal` on `basis i`, and `0` on
nonbasic variables. -/
@[expose] def basicSolRat [DecidableEq ι] (T : IntegerTableau r ι) (j : ι) : ℚ :=
  match (List.finRange r).find? fun i => decide (T.basis i = j) with
  | some i => (T.rhs i : ℚ) / (T.detVal : ℚ)
  | none => 0

private theorem IsValid.find_basis_eq_some [DecidableEq ι] {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} (hT : T.IsValid A b) (i : Fin r) :
    ((List.finRange r).find? fun k => decide (T.basis k = T.basis i)) = some i := by
  cases h : (List.finRange r).find? fun k => decide (T.basis k = T.basis i) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 h i (List.mem_finRange i)
    simp at this
  | some k =>
    have hk := List.find?_some h
    simp only [decide_eq_true_eq] at hk
    exact congrArg some (hT.basis_injective hk)

theorem IsValid.basicSolRat_basis [DecidableEq ι] {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} (hT : T.IsValid A b) (i : Fin r) :
    T.basicSolRat (T.basis i) = (T.rhs i : ℚ) / (T.detVal : ℚ) := by
  rw [basicSolRat, hT.find_basis_eq_some i]

theorem basicSolRat_of_notMem_basisSet [DecidableEq ι] (T : IntegerTableau r ι) {j : ι}
    (hj : j ∉ T.basisSet) : T.basicSolRat j = 0 := by
  unfold basicSolRat
  have hnone : ((List.finRange r).find? fun k => decide (T.basis k = j)) = none := by
    rw [List.find?_eq_none]
    intro k _ hk
    simp only [decide_eq_true_eq] at hk
    exact hj (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
  rw [hnone]

/-- The rational basic solution of a valid tableau satisfies `A *ᵥ z = b` over `ℚ`. -/
theorem IsValid.mulVec_basicSolRat [Fintype ι] [DecidableEq ι] {A : Matrix (Fin r) ι ℤ}
    {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b) :
    A.map (Int.cast : ℤ → ℚ) *ᵥ T.basicSolRat = fun i => (b i : ℚ) := by
  let B := A.submatrix id T.basis
  have hB_mul : B *ᵥ T.rhs = T.detVal • b := by
    rw [hT.rhs_eq, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      ← hT.detVal_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ j : ι, (A.map (Int.cast : ℤ → ℚ)) i j * T.basicSolRat j =
        ∑ k : Fin r, (A i (T.basis k) : ℚ) * ((T.rhs k : ℚ) / (T.detVal : ℚ)) := by
    rw [← Finset.sum_subset (s₁ := T.basisSet) (Finset.subset_univ _)]
    · rw [basisSet, Finset.sum_image (fun a _ c _ h => hT.basis_injective h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.map_apply, hT.basicSolRat_basis k]
    · intro j _ hj
      rw [basicSolRat_of_notMem_basisSet T hj, mul_zero]
  rw [hsum]
  have hd : (T.detVal : ℚ) ≠ 0 := Int.cast_ne_zero.2 hT.detVal_pos.ne'
  have hBi : ∑ k : Fin r, (A i (T.basis k) : ℚ) * (T.rhs k : ℚ) =
      (T.detVal : ℚ) * (b i : ℚ) := by
    have h := congrFun hB_mul i
    simp only [B, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.smul_apply,
      smul_eq_mul] at h
    exact_mod_cast h
  calc ∑ k : Fin r, (A i (T.basis k) : ℚ) * ((T.rhs k : ℚ) / (T.detVal : ℚ))
      = (∑ k : Fin r, (A i (T.basis k) : ℚ) * (T.rhs k : ℚ)) / (T.detVal : ℚ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ((T.detVal : ℚ) * (b i : ℚ)) / (T.detVal : ℚ) := by rw [hBi]
    _ = (b i : ℚ) := mul_div_cancel_left₀ _ hd

/-- The nonbasic ray direction `rayRat T enter` obtained by increasing a nonbasic variable `enter`:
it places `1` on `enter`, `-T.mat k enter / T.detVal` on `T.basis k`, and `0` elsewhere. -/
@[expose] def rayRat [DecidableEq ι] (T : IntegerTableau r ι) (enter : ι) (j : ι) : ℚ :=
  if j = enter then 1
  else match (List.finRange r).find? fun i => decide (T.basis i = j) with
    | some i => -(T.mat i enter : ℚ) / (T.detVal : ℚ)
    | none => 0

/-- For any nonbasic `enter ∉ T.basisSet`, `rayRat T enter` lies in the kernel of `A` over `ℚ`
and satisfies `rayRat T enter enter = 1`. -/
theorem IsValid.mulVec_rayRat_eq_zero [Fintype ι] [DecidableEq ι] {A : Matrix (Fin r) ι ℤ}
    {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b) {enter : ι}
    (henter : enter ∉ T.basisSet) :
    A.map (Int.cast : ℤ → ℚ) *ᵥ T.rayRat enter = 0 := by
  let B := A.submatrix id T.basis
  have hB_mul : B *ᵥ (fun k => T.mat k enter) = T.detVal • (fun i => A i enter) := by
    have h1 : B * T.mat = T.detVal • A := by
      rw [hT.mat_eq, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
        ← hT.detVal_eq, Matrix.smul_mul, Matrix.one_mul]
    funext i
    have hi := congrFun (congrFun h1 i) enter
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hi
  funext i
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hsum :
      ∑ j : ι, (A.map (Int.cast : ℤ → ℚ)) i j * T.rayRat enter j =
        (A i enter : ℚ) +
          ∑ k : Fin r, (A i (T.basis k) : ℚ) * (-(T.mat k enter : ℚ) / (T.detVal : ℚ)) := by
    rw [← Finset.sum_subset (s₁ := insert enter T.basisSet) (Finset.subset_univ _)]
    · rw [Finset.sum_insert henter, Matrix.map_apply, rayRat, ite_eq_left rfl, mul_one,
        basisSet, Finset.sum_image (fun a _ c _ h => hT.basis_injective h)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne : T.basis k ≠ enter := fun heq =>
        henter (Finset.mem_image.2 ⟨k, Finset.mem_univ k, heq⟩)
      rw [Matrix.map_apply, rayRat, ite_eq_right hne, hT.find_basis_eq_some k]
    · intro j _ hj
      simp only [Finset.mem_insert, not_or] at hj
      have hnone : ((List.finRange r).find? fun k => decide (T.basis k = j)) = none := by
        rw [List.find?_eq_none]
        intro k _ hk
        simp only [decide_eq_true_eq] at hk
        exact hj.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
      simp [rayRat, hj.1, hnone]
  rw [hsum]
  have hd : (T.detVal : ℚ) ≠ 0 := Int.cast_ne_zero.2 hT.detVal_pos.ne'
  have hBi : ∑ k : Fin r, (A i (T.basis k) : ℚ) * (T.mat k enter : ℚ) =
      (T.detVal : ℚ) * (A i enter : ℚ) := by
    have h := congrFun hB_mul i
    simp only [B, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.smul_apply,
      smul_eq_mul] at h
    exact_mod_cast h
  have hdiv :
      ∑ k : Fin r, (A i (T.basis k) : ℚ) * (-(T.mat k enter : ℚ) / (T.detVal : ℚ)) =
        -(∑ k : Fin r, (A i (T.basis k) : ℚ) * (T.mat k enter : ℚ)) / (T.detVal : ℚ) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiv, hBi, neg_div, mul_div_cancel_left₀ _ hd, add_neg_cancel]

/-- If the homogeneous cone `{z ≥ 0 | A z = 0}` is trivial, then every nonbasic column `enter`
has at least one strictly positive entry in any valid tableau. -/
theorem IsValid.exists_mat_pos_of_bounded [Fintype ι] [DecidableEq ι] {A : Matrix (Fin r) ι ℤ}
    {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b)
    (hrec : ∀ z : ι → ℚ, (∀ j, 0 ≤ z j) → A.map (Int.cast : ℤ → ℚ) *ᵥ z = 0 → z = 0)
    {enter : ι} (henter : enter ∉ T.basisSet) : ∃ i : Fin r, 0 < T.mat i enter := by
  by_contra h
  push Not at h
  have hnn : ∀ j : ι, 0 ≤ T.rayRat enter j := by
    intro j
    unfold rayRat
    split_ifs
    · exact zero_le_one
    · cases hfind : (List.finRange r).find? fun i => decide (T.basis i = j) with
      | none => exact le_rfl
      | some i =>
        have hi : (T.mat i enter : ℚ) ≤ 0 := Int.cast_nonpos.2 (h i)
        have hd : (0 : ℚ) < (T.detVal : ℚ) := Int.cast_pos.2 hT.detVal_pos
        exact div_nonneg (neg_nonneg.2 hi) hd.le
  have hzero := hrec (T.rayRat enter) hnn (hT.mulVec_rayRat_eq_zero henter)
  have h1 := congrFun hzero enter
  simp [rayRat] at h1

/-! ### Lexicographic perturbation and lexico-minimum ratio test (Section 3.6, Exercise 3.10) -/

/-- The `(r + 1)`-tuple `(T.rhs i, C i 0, ..., C i (r - 1))` representing the lexicographically
perturbed right-hand side of row `i` in eq. (3.19) of [vonStengel2007], where `C` is read directly
from the slack columns `T.mat i (slack k)`. -/
@[expose] def lexRow (T : IntegerTableau r ι) (slack : Fin r → ι) (i : Fin r) : Fin (r + 1) → ℤ :=
  Fin.cons (T.rhs i) fun k => T.mat i (slack k)

@[simp]
theorem lexRow_zero (T : IntegerTableau r ι) (slack : Fin r → ι) (i : Fin r) :
    T.lexRow slack i 0 = T.rhs i :=
  rfl

@[simp]
theorem lexRow_succ (T : IntegerTableau r ι) (slack : Fin r → ι) (i k : Fin r) :
    T.lexRow slack i k.succ = T.mat i (slack k) :=
  rfl

/-- Lexicographic feasibility of an integer tableau ([vonStengel2007], Section 3.6, eq. (3.19)):
every perturbed right-hand side row `(T.rhs i, C i 0, ..., C i (r - 1))` is lexicographically
positive. -/
@[expose] def IsLexFeasible (T : IntegerTableau r ι) (slack : Fin r → ι) : Prop :=
  ∀ i : Fin r, IsLexPos (T.lexRow slack i)

instance instDecidableIsLexFeasible (T : IntegerTableau r ι) (slack : Fin r → ι) :
    Decidable (T.IsLexFeasible slack) :=
  Fintype.decidableForallFintype

/-- Lexicographic feasibility implies ordinary nonnegativity `0 ≤ T.rhs i`. -/
theorem IsLexFeasible.rhs_nonneg {T : IntegerTableau r ι} {slack : Fin r → ι}
    (hlex : T.IsLexFeasible slack) (i : Fin r) : 0 ≤ T.rhs i :=
  isLexPos_zero_le (hlex i)

/-- Lexicographic feasibility implies ordinary nonnegativity `0 ≤ T.basicSolRat j`. -/
theorem IsLexFeasible.basicSolRat_nonneg [DecidableEq ι] {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hlex : T.IsLexFeasible slack) (j : ι) : 0 ≤ T.basicSolRat j := by
  unfold basicSolRat
  cases hfind : (List.finRange r).find? fun i => decide (T.basis i = j) with
  | none => exact le_rfl
  | some i =>
    exact div_nonneg (Int.cast_nonneg (hlex.rhs_nonneg i))
      (Int.cast_nonneg hT.detVal_pos.le)

/-- `init` is lexicographically feasible whenever `0 ≤ b` and `A.submatrix id slack = 1`. -/
theorem isLexFeasible_init {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {slack : Fin r → ι}
    (hslack : A.submatrix id slack = 1) (hb : ∀ i, 0 ≤ b i) :
    (init A b slack).IsLexFeasible slack := by
  intro i
  rcases (hb i).eq_or_lt with h0 | hpos
  · refine ⟨i.succ, fun j hj => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k hk => ?_) j hj
      · simp [init, lexRow, h0]
      · have hne : i ≠ k := (Fin.succ_lt_succ_iff.1 hk).ne'
        have h1 := congrFun (congrFun hslack i) k
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, ite_eq_right hne] at h1
        simp [init, lexRow, h1]
    · have h1 := congrFun (congrFun hslack i) i
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h1
      simp [init, lexRow, h1]
  · exact ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, hpos⟩

/-- Cross-multiplied integer lexicographic ratio comparison between rows `i₁` and `i₂` for
entering column `enter` ([vonStengel2007], Section 3.6, Exercise 3.10): represents
`(1 / T.mat i₁ enter) • lexRow i₁ <_{lex} (1 / T.mat i₂ enter) • lexRow i₂` without fractions. -/
@[expose] def lexRatioLt (T : IntegerTableau r ι) (slack : Fin r → ι) (enter : ι)
    (i₁ i₂ : Fin r) : Prop :=
  LexLt (T.mat i₂ enter • T.lexRow slack i₁) (T.mat i₁ enter • T.lexRow slack i₂)

instance instDecidableLexRatioLt (T : IntegerTableau r ι) (slack : Fin r → ι) (enter : ι)
    (i₁ i₂ : Fin r) : Decidable (T.lexRatioLt slack enter i₁ i₂) :=
  instDecidableLexLt _ _

theorem lexRatioLt_asymm {T : IntegerTableau r ι} {slack : Fin r → ι} {enter : ι}
    {i₁ i₂ : Fin r} (h : T.lexRatioLt slack enter i₁ i₂) :
    ¬ T.lexRatioLt slack enter i₂ i₁ :=
  lexLt_asymm h

theorem lexRatioLt_trans {T : IntegerTableau r ι} {slack : Fin r → ι} {enter : ι}
    {i₁ i₂ i₃ : Fin r} (hp₁ : 0 < T.mat i₁ enter) (hp₂ : 0 < T.mat i₂ enter)
    (hp₃ : 0 < T.mat i₃ enter) (h₁₂ : T.lexRatioLt slack enter i₁ i₂)
    (h₂₃ : T.lexRatioLt slack enter i₂ i₃) : T.lexRatioLt slack enter i₁ i₃ := by
  have h1 : LexLt ((T.mat i₂ enter * T.mat i₃ enter) • T.lexRow slack i₁)
      ((T.mat i₁ enter * T.mat i₃ enter) • T.lexRow slack i₂) := by
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using (lexLt_smul_iff hp₃).2 h₁₂
  have h2 : LexLt ((T.mat i₁ enter * T.mat i₃ enter) • T.lexRow slack i₂)
      ((T.mat i₁ enter * T.mat i₂ enter) • T.lexRow slack i₃) := by
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using (lexLt_smul_iff hp₁).2 h₂₃
  have h13 := lexLt_trans h1 h2
  exact (lexLt_smul_iff hp₂).1 (by
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using h13)

/-- Because the slack submatrix `C = σ • adjugate B` is nonsingular, no two distinct rows can tie
in the lexicographic ratio test. -/
theorem IsValid.lexRatio_ne_of_ne {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (enter : ι) {i₁ i₂ : Fin r} (hne : i₁ ≠ i₂)
    (hp₂ : 0 < T.mat i₂ enter) :
    T.mat i₂ enter • T.lexRow slack i₁ ≠ T.mat i₁ enter • T.lexRow slack i₂ := by
  intro heq
  let B := A.submatrix id T.basis
  let C := T.mat.submatrix id slack
  have hCB : C * B = T.detVal • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    rw [show C = B.det.sign • B.adjugate from hT.mat_submatrix_slack hslack,
      Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, ← hT.detVal_eq]
  have hrow : ∀ k : Fin r, T.mat i₂ enter * C i₁ k = T.mat i₁ enter * C i₂ k := by
    intro k
    have hk := congrFun heq k.succ
    simpa [C, lexRow, smul_eq_mul] using hk
  have hCB_eq : T.mat i₂ enter * (C * B) i₁ i₁ = T.mat i₁ enter * (C * B) i₂ i₁ := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, hrow k, mul_assoc]
  rw [hCB] at hCB_eq
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
    ite_eq_right hne.symm, mul_one, mul_zero] at hCB_eq
  exact (mul_pos hp₂ hT.detVal_pos).ne' hCB_eq

/-- Distinct positive-pivot rows are strictly ordered by `lexRatioLt`. -/
theorem IsValid.lexRatioLt_or_gt {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (enter : ι) {i₁ i₂ : Fin r} (hne : i₁ ≠ i₂)
    (hp₂ : 0 < T.mat i₂ enter) :
    T.lexRatioLt slack enter i₁ i₂ ∨ T.lexRatioLt slack enter i₂ i₁ := by
  rcases lexLt_trichotomous (T.mat i₂ enter • T.lexRow slack i₁)
      (T.mat i₁ enter • T.lexRow slack i₂) with h | h | h
  · exact Or.inl h
  · exact (hT.lexRatio_ne_of_ne hslack enter hne hp₂ h).elim
  · exact Or.inr h

/-- Computable lexicographic minimum-ratio leaving-row selector ([vonStengel2007], Section 3.6,
Exercise 3.10): returns the unique row minimizing `(1 / T.mat i enter) • lexRow i` lexicographically
among all rows with `0 < T.mat i enter`, or `none` if no positive pivot entry exists. -/
@[expose] def lexMinRatioRow? (T : IntegerTableau r ι) (slack : Fin r → ι) (enter : ι) :
    Option (Fin r) :=
  (List.finRange r).foldl (fun acc i =>
    if 0 < T.mat i enter then
      match acc with
      | none => some i
      | some best => if T.lexRatioLt slack enter i best then some i else some best
    else acc) none

private theorem foldl_lexMinRatio_spec {T : IntegerTableau r ι} {slack : Fin r → ι}
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (enter : ι) (l : List (Fin r)) (initAcc : Option (Fin r))
    (hinit : match initAcc with
      | none => True
      | some r₀ => 0 < T.mat r₀ enter) :
    match l.foldl (fun acc i =>
        if 0 < T.mat i enter then
          match acc with
          | none => some i
          | some best => if T.lexRatioLt slack enter i best then some i else some best
        else acc) initAcc with
    | none => initAcc = none ∧ ∀ i ∈ l, T.mat i enter ≤ 0
    | some pRow =>
      0 < T.mat pRow enter ∧
        (∀ r₀, initAcc = some r₀ → pRow = r₀ ∨ T.lexRatioLt slack enter pRow r₀) ∧
        ∀ i ∈ l, 0 < T.mat i enter → pRow = i ∨ T.lexRatioLt slack enter pRow i := by
  induction l generalizing initAcc with
  | nil =>
    cases initAcc with
    | none => exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | some r₀ =>
      exact ⟨hinit, fun _ h => Or.inl (Option.some.inj h),
        fun _ h => (List.not_mem_nil h).elim⟩
  | cons a tl ih =>
    simp only [List.foldl_cons]
    by_cases ha : 0 < T.mat a enter
    · rw [ite_eq_left ha]
      cases initAcc with
      | none =>
        have hstep := ih (some a) ha
        cases hres : tl.foldl _ (some a) with
        | none =>
          rw [hres] at hstep
          exact absurd hstep.1 (by simp)
        | some pRow =>
          rw [hres] at hstep
          refine ⟨hstep.1, fun _ h => by simp at h, fun i hi hpi => ?_⟩
          rcases List.mem_cons.1 hi with rfl | htl
          · exact hstep.2.1 i rfl
          · exact hstep.2.2 i htl hpi
      | some best =>
        by_cases hlt : T.lexRatioLt slack enter a best
        · dsimp only
          rw [ite_eq_left hlt]
          have hstep := ih (some a) ha
          cases hres : tl.foldl _ (some a) with
          | none =>
            rw [hres] at hstep
            exact absurd hstep.1 (by simp)
          | some pRow =>
            rw [hres] at hstep
            refine ⟨hstep.1, fun r₀ hr₀ => ?_, fun i hi hpi => ?_⟩
            · obtain rfl : best = r₀ := Option.some.inj hr₀
              rcases hstep.2.1 a rfl with rfl | hrow_a
              · exact Or.inr hlt
              · exact Or.inr (lexRatioLt_trans hstep.1 ha hinit hrow_a hlt)
            · rcases List.mem_cons.1 hi with rfl | htl
              · exact hstep.2.1 i rfl
              · exact hstep.2.2 i htl hpi
        · dsimp only
          rw [ite_eq_right hlt]
          have hstep := ih (some best) hinit
          cases hres : tl.foldl _ (some best) with
          | none =>
            rw [hres] at hstep
            exact absurd hstep.1 (by simp)
          | some pRow =>
            rw [hres] at hstep
            refine ⟨hstep.1, hstep.2.1, fun i hi hpi => ?_⟩
            rcases List.mem_cons.1 hi with rfl | htl
            · rcases eq_or_ne best i with rfl | hab
              · exact hstep.2.1 best rfl
              · have hba : T.lexRatioLt slack enter best i :=
                  (hT.lexRatioLt_or_gt hslack enter (Ne.symm hab) hinit).resolve_left hlt
                rcases hstep.2.1 best rfl with rfl | hrow_b
                · exact Or.inr hba
                · exact Or.inr (lexRatioLt_trans hstep.1 hinit ha hrow_b hba)
            · exact hstep.2.2 i htl hpi
    · rw [ite_eq_right ha]
      have hstep := ih initAcc hinit
      cases hres : tl.foldl _ initAcc with
      | none =>
        rw [hres] at hstep
        refine ⟨hstep.1, fun i hi => ?_⟩
        rcases List.mem_cons.1 hi with rfl | htl
        · exact le_of_not_gt ha
        · exact hstep.2 i htl
      | some pRow =>
        rw [hres] at hstep
        refine ⟨hstep.1, hstep.2.1, fun i hi hpi => ?_⟩
        rcases List.mem_cons.1 hi with rfl | htl
        · exact absurd hpi ha
        · exact hstep.2.2 i htl hpi

/-- Specification of `lexMinRatioRow?`: it returns `some pRow` iff `pRow` is the unique strict
lexicographic minimum-ratio row among rows with positive pivot entry
([vonStengel2007], Section 3.6, Exercise 3.10). -/
theorem IsValid.lexMinRatioRow?_eq_some_iff {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (enter : ι) (pRow : Fin r) :
    T.lexMinRatioRow? slack enter = some pRow ↔
      0 < T.mat pRow enter ∧
        ∀ i : Fin r, i ≠ pRow → 0 < T.mat i enter → T.lexRatioLt slack enter pRow i := by
  have hspec := foldl_lexMinRatio_spec hT hslack enter (List.finRange r) none trivial
  unfold lexMinRatioRow?
  cases hres : (List.finRange r).foldl _ none with
  | none =>
    rw [hres] at hspec
    constructor
    · intro h; simp at h
    · rintro ⟨hpos, -⟩
      exact absurd hpos (not_lt_of_ge (hspec.2 pRow (List.mem_finRange pRow)))
  | some best =>
    rw [hres] at hspec
    constructor
    · intro heq
      obtain rfl : best = pRow := Option.some.inj heq
      exact ⟨hspec.1, fun i hi hpi => (hspec.2.2 i (List.mem_finRange i) hpi).resolve_left hi.symm⟩
    · rintro ⟨hpos, hmin⟩
      congr 1
      by_contra hne
      have h1 := (hspec.2.2 pRow (List.mem_finRange pRow) hpos).resolve_left hne
      have h2 := hmin best hne hspec.1
      exact lexRatioLt_asymm h1 h2

theorem IsValid.lexMinRatioRow?_eq_none_iff {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (enter : ι) :
    T.lexMinRatioRow? slack enter = none ↔ ∀ i : Fin r, T.mat i enter ≤ 0 := by
  have hspec := foldl_lexMinRatio_spec hT hslack enter (List.finRange r) none trivial
  unfold lexMinRatioRow?
  cases hres : (List.finRange r).foldl _ none with
  | none =>
    rw [hres] at hspec
    exact ⟨fun _ i => hspec.2 i (List.mem_finRange i), fun _ => rfl⟩
  | some best =>
    rw [hres] at hspec
    exact ⟨fun h => by simp at h, fun hall => absurd hspec.1 (not_lt_of_ge (hall best))⟩

/-- In a bounded system, `lexMinRatioRow?` always selects a leaving row for any nonbasic entering
variable. -/
theorem IsValid.exists_lexMinRatioRow?_of_bounded [Fintype ι] [DecidableEq ι]
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} {T : IntegerTableau r ι} {slack : Fin r → ι}
    (hT : T.IsValid A b) (hslack : A.submatrix id slack = 1)
    (hrec : ∀ z : ι → ℚ, (∀ j, 0 ≤ z j) → A.map (Int.cast : ℤ → ℚ) *ᵥ z = 0 → z = 0)
    {enter : ι} (henter : enter ∉ T.basisSet) :
    ∃ pRow : Fin r, T.lexMinRatioRow? slack enter = some pRow := by
  cases h : T.lexMinRatioRow? slack enter with
  | some pRow => exact ⟨pRow, rfl⟩
  | none =>
    obtain ⟨i, hi⟩ := hT.exists_mat_pos_of_bounded hrec henter
    exact absurd hi (not_lt_of_ge ((hT.lexMinRatioRow?_eq_none_iff hslack enter).1 h i))

/-- Scaled update law for `lexRow` under an exact integer pivot: for `i ≠ pRow`,
`T.detVal • (T.pivot pRow enter).lexRow slack i =
  T.mat pRow enter • T.lexRow slack i - T.mat i enter • T.lexRow slack pRow`. -/
theorem IsValid.detVal_smul_pivot_lexRow {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b) {pRow i : Fin r}
    (hi : i ≠ pRow) (enter : ι) (hp : 0 < T.mat pRow enter) :
    T.detVal • (T.pivot pRow enter).lexRow slack i =
      T.mat pRow enter • T.lexRow slack i - T.mat i enter • T.lexRow slack pRow := by
  funext t
  refine Fin.cases ?_ (fun k => ?_) t
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, lexRow_zero, pivot_rhs_of_ne T hi]
    exact Int.mul_ediv_cancel' (hT.detVal_dvd_pivotRhs hi enter hp)
  · simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, lexRow_succ, pivot_mat_of_ne T hi]
    exact Int.mul_ediv_cancel' (hT.detVal_dvd_pivotMat hi enter (slack k) hp)

/-- **Lexicographic feasibility is preserved by a lexico-minimum-ratio pivot**
([vonStengel2007], Section 3.6, eq. (3.19)). -/
theorem IsValid.isLexFeasible_pivot {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (hlex : T.IsLexFeasible slack) (enter : ι) {pRow : Fin r}
    (hrow : T.lexMinRatioRow? slack enter = some pRow) :
    (T.pivot pRow enter).IsLexFeasible slack := by
  obtain ⟨hp, hmin⟩ := (hT.lexMinRatioRow?_eq_some_iff hslack enter pRow).1 hrow
  intro i
  rcases eq_or_ne i pRow with rfl | hi
  · have heq : (T.pivot i enter).lexRow slack i = T.lexRow slack i := by
      funext t
      refine Fin.cases ?_ (fun k => ?_) t <;> simp [lexRow]
    rw [heq]
    exact hlex i
  · rw [← isLexPos_smul_iff hT.detVal_pos, hT.detVal_smul_pivot_lexRow hi enter hp]
    rcases le_or_gt (T.mat i enter) 0 with hle | hpos
    · have hrew :
          T.mat pRow enter • T.lexRow slack i - T.mat i enter • T.lexRow slack pRow =
            T.mat pRow enter • T.lexRow slack i + (-T.mat i enter) • T.lexRow slack pRow := by
        funext t; simp [sub_eq_add_neg]
      rw [hrew]
      exact isLexPos_add_smul_nonneg ((isLexPos_smul_iff hp).2 (hlex i)) (hlex pRow)
        (neg_nonneg.2 hle)
    · exact lexLt_iff_isLexPos_sub.1 (hmin i hi hpos)

/-- **Exact involution of lexicographic integer pivoting**: if `enter` enters and `leave = T.basis
pRow` leaves via `lexMinRatioRow?`, then pivoting `leave` back into `T.pivot pRow enter` chooses
the exact same row `pRow` and restores the exact tableau `T`. -/
theorem IsValid.lexPivot_involutive {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (hlex : T.IsLexFeasible slack) (enter : ι) {pRow : Fin r}
    (hrow : T.lexMinRatioRow? slack enter = some pRow) :
    let T' := T.pivot pRow enter
    T'.lexMinRatioRow? slack (T.basis pRow) = some pRow ∧
      T'.pivot pRow (T.basis pRow) = T := by
  obtain ⟨hp, -⟩ := (hT.lexMinRatioRow?_eq_some_iff hslack enter pRow).1 hrow
  set T' := T.pivot pRow enter with hT'_def
  have hT' : T'.IsValid A b := hT.pivot pRow enter hp
  have hmat_self : T'.mat pRow (T.basis pRow) = T.detVal := by
    rw [hT'_def, pivot_mat_self, hT.mat_basis_apply pRow pRow, ite_eq_left rfl]
  have hmat_ne (i : Fin r) (hi : i ≠ pRow) : T'.mat i (T.basis pRow) = -T.mat i enter := by
    rw [hT'_def, pivot_mat_of_ne T hi, hT.mat_basis_apply i pRow, hT.mat_basis_apply pRow pRow,
      ite_eq_right hi, ite_eq_left rfl, mul_zero, zero_sub, ← neg_mul,
      Int.mul_ediv_cancel _ hT.detVal_pos.ne']
  have hback : T'.lexMinRatioRow? slack (T.basis pRow) = some pRow := by
    rw [hT'.lexMinRatioRow?_eq_some_iff hslack (T.basis pRow) pRow]
    refine ⟨hmat_self ▸ hT.detVal_pos, fun i hi hpi => ?_⟩
    rw [lexRatioLt, hmat_self, hmat_ne i hi, hT'_def, hT.detVal_smul_pivot_lexRow hi enter hp]
    have hrow_eq : (T.pivot pRow enter).lexRow slack pRow = T.lexRow slack pRow := by
      funext t
      refine Fin.cases ?_ (fun k => ?_) t <;> simp [lexRow]
    rw [hrow_eq, lexLt_iff_isLexPos_sub]
    have hdiff :
        (T.mat pRow enter • T.lexRow slack i - T.mat i enter • T.lexRow slack pRow) -
          (-T.mat i enter) • T.lexRow slack pRow = T.mat pRow enter • T.lexRow slack i := by
      funext t; simp
    rw [hdiff]
    exact (isLexPos_smul_iff hp).2 (hlex i)
  refine ⟨hback, ?_⟩
  have hT'' : (T'.pivot pRow (T.basis pRow)).IsValid A b :=
    hT'.pivot pRow (T.basis pRow) (hmat_self ▸ hT.detVal_pos)
  refine hT''.eq_of_basis_eq hT ?_
  funext i
  by_cases hi : i = pRow
  · subst hi; simp [T']
  · simp [T', hi]

/-- Lexicographic feasibility and the leaving variable chosen by `lexMinRatioRow?` are invariant
under permuting the ordered basis array. -/
theorem IsValid.lex_perm {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T₁ T₂ : IntegerTableau r ι} {slack : Fin r → ι} (h₁ : T₁.IsValid A b) (h₂ : T₂.IsValid A b)
    (hslack : A.submatrix id slack = 1) (π : Equiv.Perm (Fin r)) (hb : T₂.basis = T₁.basis ∘ π) :
    (T₂.IsLexFeasible slack ↔ T₁.IsLexFeasible slack) ∧
      ∀ enter : ι,
        (T₂.lexMinRatioRow? slack enter).map T₂.basis =
          (T₁.lexMinRatioRow? slack enter).map T₁.basis := by
  obtain ⟨-, hmat, hrhs⟩ := h₁.of_basis_comp_perm h₂ π hb
  have hlexRow (i : Fin r) : T₂.lexRow slack i = T₁.lexRow slack (π i) := by
    funext t
    refine Fin.cases ?_ (fun k => ?_) t
    · exact hrhs i
    · exact hmat i (slack k)
  constructor
  · exact ⟨fun h i => by simpa [hlexRow (π.symm i)] using h (π.symm i),
      fun h i => hlexRow i ▸ h (π i)⟩
  · intro enter
    cases h1 : T₁.lexMinRatioRow? slack enter with
    | none =>
      have hnone : T₂.lexMinRatioRow? slack enter = none := by
        rw [h₂.lexMinRatioRow?_eq_none_iff hslack enter]
        intro i
        rw [hmat i enter]
        exact (h₁.lexMinRatioRow?_eq_none_iff hslack enter).1 h1 (π i)
      simp [hnone]
    | some row₁ =>
      obtain ⟨hp₁, hmin₁⟩ := (h₁.lexMinRatioRow?_eq_some_iff hslack enter row₁).1 h1
      have h2 : T₂.lexMinRatioRow? slack enter = some (π.symm row₁) := by
        rw [h₂.lexMinRatioRow?_eq_some_iff hslack enter (π.symm row₁)]
        refine ⟨by simpa [hmat (π.symm row₁) enter] using hp₁, fun i hi hpi => ?_⟩
        rw [lexRatioLt, hmat i enter, hmat (π.symm row₁) enter, hlexRow (π.symm row₁), hlexRow i]
        simp only [Equiv.apply_symm_apply]
        exact hmin₁ (π i) (fun heq => hi (by simpa using congrArg π.symm heq))
          (by simpa [hmat i enter] using hpi)
      simp [h2, hb]

end IntegerTableau

end Cslib.Algorithms.Lean.Simplex
