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

theorem lexLt_irrefl {n : ℕ} (u : Fin n → ℤ) : ¬ LexLt u u :=
  fun ⟨_, _, hk⟩ => lt_irrefl _ hk

theorem lexLt_asymm {n : ℕ} {u v : Fin n → ℤ} (h : LexLt u v) : ¬ LexLt v u := by
  obtain ⟨k₁, h₁, hlt₁⟩ := h
  rintro ⟨k₂, h₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact lt_irrefl _ (h₂ k₁ hlt ▸ hlt₁)
  · exact lt_asymm hlt₁ hlt₂
  · exact lt_irrefl _ (h₁ k₂ hgt ▸ hlt₂)

theorem lexLt_trans {n : ℕ} {u v w : Fin n → ℤ} (huv : LexLt u v) (hvw : LexLt v w) :
    LexLt u w := by
  obtain ⟨k₁, h₁, hlt₁⟩ := huv
  obtain ⟨k₂, h₂, hlt₂⟩ := hvw
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact ⟨k₁, fun j hj => (h₁ j hj).trans (h₂ j (hj.trans hlt)), h₂ k₁ hlt ▸ hlt₁⟩
  · exact ⟨k₁, fun j hj => (h₁ j hj).trans (h₂ j hj), hlt₁.trans hlt₂⟩
  · exact ⟨k₂, fun j hj => (h₁ j (hj.trans hgt)).trans (h₂ j hj), (h₁ k₂ hgt).symm ▸ hlt₂⟩

theorem lexLt_trichotomous {n : ℕ} (u v : Fin n → ℤ) : LexLt u v ∨ u = v ∨ LexLt v u := by
  by_cases heq : u = v
  · exact Or.inr (Or.inl heq)
  · let s := Finset.univ.filter fun k : Fin n => u k ≠ v k
    have hs : s.Nonempty := (Function.ne_iff.1 heq).imp fun k hk =>
      Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
    let k₀ := s.min' hs
    have hpref : ∀ j : Fin n, j < k₀ → u j = v j := fun j hj => by
      by_contra hju
      exact not_le_of_gt hj (s.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hju⟩))
    rcases lt_or_gt_of_ne (Finset.mem_filter.1 (s.min'_mem hs)).2 with hlt | hgt
    · exact Or.inl ⟨k₀, hpref, hlt⟩
    · exact Or.inr (Or.inr ⟨k₀, fun j hj => (hpref j hj).symm, hgt⟩)

theorem lexLt_iff_isLexPos_sub {n : ℕ} {u v : Fin n → ℤ} :
    LexLt u v ↔ IsLexPos (v - u) :=
  ⟨fun ⟨k, hpref, hk⟩ => ⟨k, fun j hj => (sub_eq_zero.2 (hpref j hj).symm).symm, sub_pos.2 hk⟩,
   fun ⟨k, hpref, hk⟩ => ⟨k, fun j hj => (sub_eq_zero.1 (hpref j hj).symm).symm, sub_pos.1 hk⟩⟩

theorem isLexPos_smul_iff {n : ℕ} {c : ℤ} (hc : 0 < c) {v : Fin n → ℤ} :
    IsLexPos (c • v) ↔ IsLexPos v :=
  ⟨fun ⟨k, hpref, hk⟩ =>
      ⟨k, fun j hj => ((mul_eq_zero.1 (hpref j hj).symm).resolve_left hc.ne').symm,
        pos_of_mul_pos_right hk hc.le⟩,
   fun ⟨k, hpref, hk⟩ =>
      ⟨k, fun j hj => by rw [Pi.smul_apply, smul_eq_mul, ← hpref j hj, Pi.zero_apply, mul_zero],
        mul_pos hc hk⟩⟩

theorem lexLt_smul_iff {n : ℕ} {c : ℤ} (hc : 0 < c) {u v : Fin n → ℤ} :
    LexLt (c • u) (c • v) ↔ LexLt u v := by
  rw [lexLt_iff_isLexPos_sub, ← smul_sub, isLexPos_smul_iff hc, ← lexLt_iff_isLexPos_sub]

theorem isLexPos_add {n : ℕ} {u v : Fin n → ℤ} (hu : IsLexPos u) (hv : IsLexPos v) :
    IsLexPos (u + v) := by
  obtain ⟨k, hpref, hk⟩ := hv
  exact lexLt_trans hu ⟨k, fun j hj => by rw [Pi.add_apply, ← hpref j hj, Pi.zero_apply, add_zero],
    lt_add_of_pos_right (u k) hk⟩

theorem isLexPos_add_smul_nonneg {n : ℕ} {u v : Fin n → ℤ} {c : ℤ}
    (hu : IsLexPos u) (hv : IsLexPos v) (hc : 0 ≤ c) : IsLexPos (u + c • v) := by
  rcases hc.eq_or_lt with rfl | hpos
  · simpa using hu
  · exact isLexPos_add hu ((isLexPos_smul_iff hpos).2 hv)

theorem isLexPos_zero_le {n : ℕ} [NeZero n] {v : Fin n → ℤ} (hv : IsLexPos v) : 0 ≤ v 0 := by
  obtain ⟨k, hpref, hk⟩ := hv
  rcases eq_or_ne k 0 with rfl | hne
  · exact hk.le
  · exact le_of_eq (hpref 0 (Fin.pos_iff_ne_zero.2 hne))

/-! ### Exact integer tableau -/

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
  ext i j
  simp [hT.mat_eq, Matrix.mul_apply]

private theorem signedAdjugate_mul (B : Matrix (Fin r) (Fin r) ℤ) :
    (B.det.sign • B.adjugate) * B = (B.det.sign * B.det) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]

private theorem eq_of_mul_right_of_det_ne_zero {B M N : Matrix (Fin r) (Fin r) ℤ}
    (hB : B.det ≠ 0) (h : M * B = N * B) : M = N := by
  have h1 : B.det • M = B.det • N := by
    simpa only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] using
      congrArg (· * B.adjugate) h
  ext i j
  exact mul_left_cancel₀ hB (by simpa using congrFun (congrFun h1 i) j)

/-- The basic columns of `T.mat` form `T.detVal • 1`. -/
theorem mat_submatrix_basis (hT : T.IsValid A b) :
    T.mat.submatrix id T.basis = T.detVal • (1 : Matrix (Fin r) (Fin r) ℤ) := by
  rw [hT.mat_submatrix_eq T.basis, signedAdjugate_mul, ← hT.detVal_eq]

/-- Each basic column `T.basis j` equals `T.detVal` in row `j` and `0` elsewhere. -/
theorem mat_basis_apply (hT : T.IsValid A b) (i j : Fin r) :
    T.mat i (T.basis j) = if i = j then T.detVal else 0 := by
  simpa [Matrix.one_apply] using congrFun (congrFun hT.mat_submatrix_basis i) j

/-- The basis array `T.basis` is injective. -/
theorem basis_injective (hT : T.IsValid A b) : Function.Injective T.basis := by
  intro i j hij
  by_contra hne
  have h := hT.mat_basis_apply i j
  rw [← hij, hT.mat_basis_apply i i, ite_eq_left rfl, ite_eq_right hne] at h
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
    (hb : T₁.basis = T₂.basis) : T₁ = T₂ :=
  IntegerTableau.ext hb (h₁.mat_eq.trans (hb ▸ h₂.mat_eq.symm))
    (h₁.rhs_eq.trans (hb ▸ h₂.rhs_eq.symm)) (h₁.detVal_eq.trans (hb ▸ h₂.detVal_eq.symm))

/-- Permuting the ordered basis permutes the rows of a valid tableau without changing `detVal`. -/
theorem of_basis_comp_perm {T₁ T₂ : IntegerTableau r ι} (h₁ : T₁.IsValid A b) (h₂ : T₂.IsValid A b)
    (π : Equiv.Perm (Fin r)) (hb : T₂.basis = T₁.basis ∘ π) :
    T₂.detVal = T₁.detVal ∧ (∀ i j, T₂.mat i j = T₁.mat (π i) j) ∧
      ∀ i, T₂.rhs i = T₁.rhs (π i) := by
  let B₁ := A.submatrix id T₁.basis
  let B₂ := A.submatrix id T₂.basis
  have hB₂ : B₂ = B₁.submatrix id π := by ext i j; simp [B₁, B₂, hb]
  have hdetVal : T₂.detVal = T₁.detVal := by
    rw [h₂.detVal_eq, h₁.detVal_eq, Int.sign_mul_self_eq_abs, Int.sign_mul_self_eq_abs]
    change |B₂.det| = |B₁.det|
    rw [hB₂, Matrix.det_permute', abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hC₂ : (A.submatrix id T₂.basis).det.sign • (A.submatrix id T₂.basis).adjugate =
      ((A.submatrix id T₁.basis).det.sign • (A.submatrix id T₁.basis).adjugate).submatrix π id :=
    eq_of_mul_right_of_det_ne_zero h₂.det_basis_ne_zero <| by
      rw [signedAdjugate_mul, ← h₂.detVal_eq, hdetVal]
      ext i j
      have h1 := congrFun (congrFun (signedAdjugate_mul B₁) (π i)) (π j)
      simpa [B₁, hb, Matrix.mul_apply, Matrix.one_apply, ← h₁.detVal_eq,
        π.injective.eq_iff] using h1.symm
  refine ⟨hdetVal, fun i j => ?_, fun i => ?_⟩
  · rw [h₂.mat_eq, h₁.mat_eq, hC₂]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  · rw [h₂.rhs_eq, h₁.rhs_eq, hC₂]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]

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
    simp [pivotOp, Matrix.mul_apply]
  · rw [ite_eq_right hi, Matrix.mul_apply,
      ← Finset.sum_subset (s₁ := {i, pRow}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hi]
      simp [pivotOp, hi, Ne.symm hi]
      ring
    · intro k _ hk
      simp_all [pivotOp]

private theorem pivotOp_mulVec_apply (T : IntegerTableau r ι) (pRow : Fin r) (enter : ι)
    (v : Fin r → ℤ) (i : Fin r) :
    (pivotOp T pRow enter *ᵥ v) i =
      if i = pRow then T.detVal * v pRow
      else T.mat pRow enter * v i - T.mat i enter * v pRow := by
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
    pivotOp_mul_apply T pRow enter (Matrix.of fun k (_ : Unit) => v k) i ()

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
  set d := T.detVal
  set p := T.mat pRow enter
  let D : Matrix (Fin r) (Fin r) ℤ := d • (1 : Matrix (Fin r) (Fin r) ℤ)
  let E : Matrix (Fin r) (Fin r) ℤ := D.updateCol pRow (fun i => T.mat i enter)
  have hCB : C * B = D := by rw [signedAdjugate_mul, ← hT.detVal_eq]
  have hCB' : C * B' = E := by
    ext i j
    rcases eq_or_ne j pRow with rfl | hj
    · simp [B', B, C, E, hT.mat_eq, Matrix.mul_apply]
    · simpa [B', B, E, Matrix.mul_apply, hj] using congrFun (congrFun hCB i) j
  have hFE : pivotOp T pRow enter * E = (d * p) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    ext i j
    rw [pivotOp_mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hj : j = pRow
    · subst hj
      by_cases hi : i = j <;> simp [E, hi, p, d, mul_comm]
    · simp only [E, Matrix.updateCol_ne hj, D, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        ite_eq_right (Ne.symm hj), mul_zero, sub_zero, mul_ite]
      by_cases hi : i = pRow
      · simp [hi, Ne.symm hj]
      · simp only [ite_eq_right hi]
        split_ifs <;> ring
  have hdetE : E.det = d ^ (r - 1) * p := by
    rw [show E.det = Matrix.cramer D (fun i => T.mat i enter) pRow from
        (Matrix.cramer_apply ..).symm,
      Matrix.cramer_eq_adjugate_mulVec, Matrix.adjugate_smul, Matrix.adjugate_one,
      Fintype.card_fin, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hdet_rel : d * B'.det = p * B.det := by
    have h1 : C.det * B.det = d ^ (r - 1) * d := by
      rw [← Matrix.det_mul, hCB, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
        ← pow_succ, Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) pRow.isLt)]
    have h2 : C.det * B'.det = d ^ (r - 1) * p := by rw [← Matrix.det_mul, hCB', hdetE]
    exact mul_left_cancel₀ (pow_ne_zero (r - 1) hT.detVal_pos.ne') <| by
      calc d ^ (r - 1) * (d * B'.det) = (C.det * B.det) * B'.det := by rw [← mul_assoc, h1]
        _ = (C.det * B'.det) * B.det := by ring
        _ = d ^ (r - 1) * (p * B.det) := by rw [h2, mul_assoc]
  have hσB' : B.det.sign * B'.det = p :=
    mul_right_cancel₀ hT.det_basis_ne_zero (by rw [mul_right_comm, ← hT.detVal_eq, hdet_rel])
  have hB'_ne : B'.det ≠ 0 := fun h0 => hp.ne (by simp [← hσB', h0])
  have hsign_eq : B'.det.sign = B.det.sign := by
    simpa [Int.sign_mul, Int.sign_eq_one_of_pos (show 0 < d from hT.detVal_pos),
      Int.sign_eq_one_of_pos hp] using congrArg Int.sign hdet_rel
  refine ⟨hB'_ne, hsign_eq, hsign_eq.symm ▸ hσB', eq_of_mul_right_of_det_ne_zero hB'_ne ?_⟩
  rw [Matrix.mul_assoc, hCB', hFE, Matrix.smul_mul, signedAdjugate_mul, smul_smul, hsign_eq, hσB']

private theorem pivotOp_mul_mat (hT : T.IsValid A b) (pRow : Fin r) (enter : ι)
    (hp : 0 < T.mat pRow enter) :
    pivotOp T pRow enter * T.mat =
      T.detVal • (((A.submatrix id (Function.update T.basis pRow enter)).det.sign •
        (A.submatrix id (Function.update T.basis pRow enter)).adjugate) * A) := by
  rw [hT.mat_eq, ← Matrix.mul_assoc, (pivotOp_mul_C_eq_detVal_smul hT pRow enter hp).2.2.2,
    Matrix.smul_mul]

private theorem pivotOp_mulVec_rhs (hT : T.IsValid A b) (pRow : Fin r) (enter : ι)
    (hp : 0 < T.mat pRow enter) :
    pivotOp T pRow enter *ᵥ T.rhs =
      T.detVal • (((A.submatrix id (Function.update T.basis pRow enter)).det.sign •
        (A.submatrix id (Function.update T.basis pRow enter)).adjugate) *ᵥ b) := by
  rw [hT.rhs_eq, Matrix.mulVec_mulVec, (pivotOp_mul_C_eq_detVal_smul hT pRow enter hp).2.2.2,
    Matrix.smul_mulVec]

/-- **Exact integer divisibility of tableau pivot numerators** ([vonStengel2007], Section 3.5,
pp. 64–65, Exercise 3.8): for every non-pivot row `i ≠ pRow` and column `j`, the previous
determinant `T.detVal` divides `T.mat pRow enter * T.mat i j - T.mat i enter * T.mat pRow j`. -/
theorem detVal_dvd_pivotMat (hT : T.IsValid A b) {pRow i : Fin r} (hi : i ≠ pRow) (enter j : ι)
    (hp : 0 < T.mat pRow enter) :
    T.detVal ∣ T.mat pRow enter * T.mat i j - T.mat i enter * T.mat pRow j := by
  have hij := congrFun (congrFun (pivotOp_mul_mat hT pRow enter hp) i) j
  rw [pivotOp_mul_apply, ite_eq_right hi, Matrix.smul_apply, smul_eq_mul] at hij
  exact ⟨_, hij⟩

/-- **Exact integer divisibility of right-hand side pivot numerators** ([vonStengel2007],
Section 3.5, Exercise 3.8). -/
theorem detVal_dvd_pivotRhs (hT : T.IsValid A b) {pRow i : Fin r} (hi : i ≠ pRow) (enter : ι)
    (hp : 0 < T.mat pRow enter) :
    T.detVal ∣ T.mat pRow enter * T.rhs i - T.mat i enter * T.rhs pRow := by
  have hi_eq := congrFun (pivotOp_mulVec_rhs hT pRow enter hp) i
  rw [pivotOp_mulVec_apply, ite_eq_right hi, Pi.smul_apply, smul_eq_mul] at hi_eq
  exact ⟨_, hi_eq⟩

/-- **Integer pivoting preserves validity** ([vonStengel2007], Section 3.5, eq. (3.17)):
pivoting on a positive pivot element `T.mat pRow enter > 0` yields a valid tableau for `(A, b)`. -/
theorem pivot (hT : T.IsValid A b) (pRow : Fin r) (enter : ι) (hp : 0 < T.mat pRow enter) :
    (T.pivot pRow enter).IsValid A b := by
  obtain ⟨hB'_ne, -, hsignB', -⟩ := pivotOp_mul_C_eq_detVal_smul hT pRow enter hp
  refine ⟨hp, hB'_ne, hsignB'.symm, ?_, ?_⟩
  · ext i j
    have hij := congrFun (congrFun (pivotOp_mul_mat hT pRow enter hp) i) j
    rw [pivotOp_mul_apply] at hij
    rcases eq_or_ne i pRow with rfl | hi
    · exact mul_left_cancel₀ hT.detVal_pos.ne' (by simpa using hij)
    · simp only [ite_eq_right hi, Matrix.smul_apply, smul_eq_mul] at hij
      rw [pivot_basis, pivot_mat_of_ne T hi, hij, Int.mul_ediv_cancel_left _ hT.detVal_pos.ne']
  · funext i
    have hi_eq := congrFun (pivotOp_mulVec_rhs hT pRow enter hp) i
    rw [pivotOp_mulVec_apply] at hi_eq
    rcases eq_or_ne i pRow with rfl | hi
    · exact mul_left_cancel₀ hT.detVal_pos.ne' (by simpa using hi_eq)
    · simp only [ite_eq_right hi, Pi.smul_apply, smul_eq_mul] at hi_eq
      rw [pivot_basis, pivot_rhs_of_ne T hi, hi_eq, Int.mul_ediv_cancel_left _ hT.detVal_pos.ne']

/-- **Coefficient magnitude bound for integer tableau entries** ([vonStengel2007], Section 3.5,
p. 65): if every entry of `A` has absolute value at most `H`, then every entry of `T.mat` has
absolute value at most `r! * H ^ r`. -/
theorem abs_mat_le (hT : T.IsValid A b) {H : ℕ} (hA : ∀ i j, |A i j| ≤ H) (i : Fin r) (j : ι) :
    |T.mat i j| ≤ (Nat.factorial r * H ^ r : ℕ) := by
  rw [hT.mat_eq, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, abs_mul,
    Int.abs_sign_of_ne_zero hT.det_basis_ne_zero, one_mul]
  change |((A.submatrix id T.basis).adjugate *ᵥ fun k => A k j) i| ≤ _
  rw [← Matrix.cramer_eq_adjugate_mulVec]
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
  | none => simpa using List.find?_eq_none.1 h i (List.mem_finRange i)
  | some k =>
    have hk := List.find?_some h
    exact congrArg some (hT.basis_injective (of_decide_eq_true hk))

theorem IsValid.basicSolRat_basis [DecidableEq ι] {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} (hT : T.IsValid A b) (i : Fin r) :
    T.basicSolRat (T.basis i) = (T.rhs i : ℚ) / (T.detVal : ℚ) := by
  rw [basicSolRat, hT.find_basis_eq_some i]

private theorem find_basis_eq_none [DecidableEq ι] (T : IntegerTableau r ι) {j : ι}
    (hj : j ∉ T.basisSet) :
    ((List.finRange r).find? fun k => decide (T.basis k = j)) = none :=
  List.find?_eq_none.2 fun k _ hk =>
    hj (Finset.mem_image.2 ⟨k, Finset.mem_univ k, of_decide_eq_true hk⟩)

theorem basicSolRat_of_notMem_basisSet [DecidableEq ι] (T : IntegerTableau r ι) {j : ι}
    (hj : j ∉ T.basisSet) : T.basicSolRat j = 0 := by
  rw [basicSolRat, find_basis_eq_none T hj]

/-- The rational basic solution of a valid tableau satisfies `A *ᵥ z = b` over `ℚ`. -/
theorem IsValid.mulVec_basicSolRat [Fintype ι] [DecidableEq ι] {A : Matrix (Fin r) ι ℤ}
    {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b) :
    A.map (Int.cast : ℤ → ℚ) *ᵥ T.basicSolRat = fun i => (b i : ℚ) := by
  have hB_mul : A.submatrix id T.basis *ᵥ T.rhs = T.detVal • b := by
    rw [hT.rhs_eq, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      ← hT.detVal_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext i
  have hBi : ∑ k : Fin r, (A i (T.basis k) : ℚ) * (T.rhs k : ℚ) = (T.detVal : ℚ) * (b i : ℚ) := by
    exact_mod_cast congrFun hB_mul i
  calc (A.map (Int.cast : ℤ → ℚ) *ᵥ T.basicSolRat) i
      = ∑ j ∈ T.basisSet, (A i j : ℚ) * T.basicSolRat j :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          rw [basicSolRat_of_notMem_basisSet T hj, mul_zero]).symm
    _ = (∑ k : Fin r, (A i (T.basis k) : ℚ) * (T.rhs k : ℚ)) / (T.detVal : ℚ) := by
        rw [basisSet, Finset.sum_image (fun _ _ _ _ h => hT.basis_injective h),
          div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by
          rw [hT.basicSolRat_basis k, div_eq_mul_inv, mul_assoc]
    _ = (b i : ℚ) := by rw [hBi, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hT.detVal_pos.ne')]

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
  have hB_mat : A.submatrix id T.basis * T.mat = T.detVal • A := by
    rw [hT.mat_eq, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
      ← hT.detVal_eq, Matrix.smul_mul, Matrix.one_mul]
  funext i
  have hBi : ∑ k : Fin r, (A i (T.basis k) : ℚ) * (T.mat k enter : ℚ) =
      (T.detVal : ℚ) * (A i enter : ℚ) := by
    exact_mod_cast congrFun (congrFun hB_mat i) enter
  calc (A.map (Int.cast : ℤ → ℚ) *ᵥ T.rayRat enter) i
      = ∑ j ∈ insert enter T.basisSet, (A i j : ℚ) * T.rayRat enter j :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          simp only [Finset.mem_insert, not_or] at hj
          simp [rayRat, hj.1, find_basis_eq_none T hj.2]).symm
    _ = (A i enter : ℚ) -
          (∑ k : Fin r, (A i (T.basis k) : ℚ) * (T.mat k enter : ℚ)) / (T.detVal : ℚ) := by
        rw [Finset.sum_insert henter, rayRat, ite_eq_left rfl, mul_one, basisSet,
          Finset.sum_image (fun _ _ _ _ h => hT.basis_injective h), sub_eq_add_neg, ← neg_div,
          ← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne : T.basis k ≠ enter := fun heq =>
          henter (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
        simp only [rayRat, ite_eq_right hne, hT.find_basis_eq_some k]
        ring
    _ = 0 := by rw [hBi, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hT.detVal_pos.ne'), sub_self]

/-- If the homogeneous cone `{z ≥ 0 | A z = 0}` is trivial, then every nonbasic column `enter`
has at least one strictly positive entry in any valid tableau. -/
theorem IsValid.exists_mat_pos_of_bounded [Fintype ι] [DecidableEq ι] {A : Matrix (Fin r) ι ℤ}
    {b : Fin r → ℤ} {T : IntegerTableau r ι} (hT : T.IsValid A b)
    (hrec : ∀ z : ι → ℚ, (∀ j, 0 ≤ z j) → A.map (Int.cast : ℤ → ℚ) *ᵥ z = 0 → z = 0)
    {enter : ι} (henter : enter ∉ T.basisSet) : ∃ i : Fin r, 0 < T.mat i enter := by
  by_contra h
  push Not at h
  have hzero := hrec (T.rayRat enter) (fun j => ?_) (hT.mulVec_rayRat_eq_zero henter)
  · simpa [rayRat] using congrFun hzero enter
  · unfold rayRat
    split_ifs
    · exact zero_le_one
    · cases (List.finRange r).find? fun i => decide (T.basis i = j) with
      | none => exact le_rfl
      | some i =>
        exact div_nonneg (neg_nonneg.2 (Int.cast_nonpos.2 (h i)))
          (Int.cast_nonneg hT.detVal_pos.le)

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
    · refine Fin.cases (by simp [init, lexRow, h0]) (fun k hk => ?_) j hj
      have h1 := congrFun (congrFun hslack i) k
      simpa [init, lexRow, Matrix.one_apply, (Fin.succ_lt_succ_iff.1 hk).ne'] using h1.symm
    · have h1 : A i (slack i) = 1 := by simpa using congrFun (congrFun hslack i) i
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
    (h₂₃ : T.lexRatioLt slack enter i₂ i₃) : T.lexRatioLt slack enter i₁ i₃ :=
  (lexLt_smul_iff hp₂).1 <| by
    have h1 := (lexLt_smul_iff hp₃).2 h₁₂
    have h2 := (lexLt_smul_iff hp₁).2 h₂₃
    rw [smul_smul, smul_smul, mul_comm (T.mat i₃ enter)] at h1
    rw [smul_smul, smul_smul, mul_comm (T.mat i₁ enter) (T.mat i₃ enter)] at h2
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using lexLt_trans h1 h2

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
      IsValid.signedAdjugate_mul, ← hT.detVal_eq]
  have hrow (k : Fin r) : T.mat i₂ enter * C i₁ k = T.mat i₁ enter * C i₂ k := by
    simpa [C, lexRow] using congrFun heq k.succ
  have hCB_eq : T.mat i₂ enter * (C * B) i₁ i₁ = T.mat i₁ enter * (C * B) i₂ i₁ := by
    simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc, hrow]
  simp only [hCB, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte,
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

private theorem lexMinRatioRow?_spec {T : IntegerTableau r ι} {slack : Fin r → ι}
    {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (enter : ι) :
    match T.lexMinRatioRow? slack enter with
    | none => ∀ i : Fin r, T.mat i enter ≤ 0
    | some pRow =>
      0 < T.mat pRow enter ∧
        ∀ i : Fin r, 0 < T.mat i enter → pRow = i ∨ T.lexRatioLt slack enter pRow i := by
  let step (acc : Option (Fin r)) (i : Fin r) : Option (Fin r) :=
    if 0 < T.mat i enter then
      match acc with
      | none => some i
      | some best => if T.lexRatioLt slack enter i best then some i else some best
    else acc
  let Inv (S : Fin r → Prop) : Option (Fin r) → Prop
    | none => ∀ i, S i → T.mat i enter ≤ 0
    | some best =>
      0 < T.mat best enter ∧
        ∀ i, S i → 0 < T.mat i enter → best = i ∨ T.lexRatioLt slack enter best i
  have hstep {S : Fin r → Prop} {acc : Option (Fin r)} (a : Fin r) (hinv : Inv S acc) :
      Inv (fun i => i = a ∨ S i) (step acc a) := by
    cases acc with
    | none =>
      by_cases ha : 0 < T.mat a enter <;> simp only [step, ha, ↓reduceIte]
      · exact ⟨ha, fun i hi hpi => hi.elim (fun h => Or.inl h.symm)
          fun hS => absurd hpi (not_lt_of_ge (hinv i hS))⟩
      · exact fun i hi => hi.elim (· ▸ le_of_not_gt ha) (hinv i)
    | some best =>
      by_cases ha : 0 < T.mat a enter <;> simp only [step, ha, ↓reduceIte]
      · split_ifs with hlt
        · exact ⟨ha, fun i hi hpi => hi.elim (fun h => Or.inl h.symm) fun hS =>
            (hinv.2 i hS hpi).elim (fun h => Or.inr (h ▸ hlt))
              fun hbi => Or.inr (lexRatioLt_trans ha hinv.1 hpi hlt hbi)⟩
        · exact ⟨hinv.1, fun i hi hpi => hi.elim (fun h => h ▸ (eq_or_ne best a).imp_right
            fun hne => (hT.lexRatioLt_or_gt hslack enter hne.symm hinv.1).resolve_left hlt)
            (hinv.2 i · hpi)⟩
      · exact ⟨hinv.1, fun i hi hpi => hi.elim (fun h => absurd (h ▸ hpi) ha) (hinv.2 i · hpi)⟩
  let rec hfold : ∀ (l : List (Fin r)) (S : Fin r → Prop) (acc : Option (Fin r)),
      Inv S acc → Inv (fun i => i ∈ l ∨ S i) (l.foldl step acc)
    | [], S, acc, hinv => by
      simpa [show (fun i : Fin r => i ∈ ([] : List (Fin r)) ∨ S i) = S from
        funext fun _ => propext (by simp)] using hinv
    | a :: tl, S, acc, hinv => by
      rw [show (fun i => i ∈ a :: tl ∨ S i) = (fun i => i ∈ tl ∨ (i = a ∨ S i)) from
        funext fun _ => propext (by simp [or_left_comm, or_assoc])]
      exact hfold tl _ _ (hstep a hinv)
  have hres := hfold (List.finRange r) (fun _ => False) none fun _ h => h.elim
  change Inv (fun i => i ∈ List.finRange r ∨ False) (T.lexMinRatioRow? slack enter) at hres
  cases h : T.lexMinRatioRow? slack enter <;> rw [h] at hres
  · exact fun i => hres i (Or.inl (List.mem_finRange i))
  · exact ⟨hres.1, fun i hpi => hres.2 i (Or.inl (List.mem_finRange i)) hpi⟩

/-- Specification of `lexMinRatioRow?`: it returns `some pRow` iff `pRow` is the unique strict
lexicographic minimum-ratio row among rows with positive pivot entry
([vonStengel2007], Section 3.6, Exercise 3.10). -/
theorem IsValid.lexMinRatioRow?_eq_some_iff {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (enter : ι) (pRow : Fin r) :
    T.lexMinRatioRow? slack enter = some pRow ↔
      0 < T.mat pRow enter ∧
        ∀ i : Fin r, i ≠ pRow → 0 < T.mat i enter → T.lexRatioLt slack enter pRow i := by
  have hspec := lexMinRatioRow?_spec hT hslack enter
  cases hres : T.lexMinRatioRow? slack enter <;> rw [hres] at hspec
  · exact ⟨by simp, fun ⟨hpos, _⟩ => absurd hpos (not_lt_of_ge (hspec pRow))⟩
  · refine ⟨fun heq => Option.some.inj heq ▸
        ⟨hspec.1, fun i hi hpi => (hspec.2 i hpi).resolve_left hi.symm⟩,
      fun ⟨hpos, hmin⟩ => congrArg some <| by_contra fun hne =>
        lexRatioLt_asymm ((hspec.2 pRow hpos).resolve_left hne) (hmin _ hne hspec.1)⟩

theorem IsValid.lexMinRatioRow?_eq_none_iff {A : Matrix (Fin r) ι ℤ} {b : Fin r → ℤ}
    {T : IntegerTableau r ι} {slack : Fin r → ι} (hT : T.IsValid A b)
    (hslack : A.submatrix id slack = 1) (enter : ι) :
    T.lexMinRatioRow? slack enter = none ↔ ∀ i : Fin r, T.mat i enter ≤ 0 := by
  have hspec := lexMinRatioRow?_spec hT hslack enter
  cases hres : T.lexMinRatioRow? slack enter <;> rw [hres] at hspec
  · exact ⟨fun _ => hspec, fun _ => rfl⟩
  · exact ⟨by simp, fun hall => absurd hspec.1 (not_lt_of_ge (hall _))⟩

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
      T.mat pRow enter • T.lexRow slack i - T.mat i enter • T.lexRow slack pRow :=
  funext <| Fin.cases
    (by
      simpa [pivot_rhs_of_ne T hi] using
        Int.mul_ediv_cancel' (hT.detVal_dvd_pivotRhs hi enter hp))
    fun k => by
      simpa [pivot_mat_of_ne T hi] using
        Int.mul_ediv_cancel' (hT.detVal_dvd_pivotMat hi enter (slack k) hp)

@[local simp]
private theorem pivot_lexRow_self (T : IntegerTableau r ι) (slack : Fin r → ι) (pRow : Fin r)
    (enter : ι) : (T.pivot pRow enter).lexRow slack pRow = T.lexRow slack pRow :=
  funext <| Fin.cases (by simp) fun _ => by simp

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
  · simpa using hlex i
  · rw [← isLexPos_smul_iff hT.detVal_pos, hT.detVal_smul_pivot_lexRow hi enter hp]
    rcases le_or_gt (T.mat i enter) 0 with hle | hpos
    · simpa [sub_eq_add_neg] using
        isLexPos_add_smul_nonneg ((isLexPos_smul_iff hp).2 (hlex i)) (hlex pRow) (neg_nonneg.2 hle)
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
  set T' := T.pivot pRow enter
  have hT' : T'.IsValid A b := hT.pivot pRow enter hp
  have hmat_self : T'.mat pRow (T.basis pRow) = T.detVal := by simp [T', hT.mat_basis_apply]
  have hmat_ne (i : Fin r) (hi : i ≠ pRow) : T'.mat i (T.basis pRow) = -T.mat i enter := by
    rw [pivot_mat_of_ne T hi, hT.mat_basis_apply, hT.mat_basis_apply]
    simp [hi, ← neg_mul, Int.mul_ediv_cancel _ hT.detVal_pos.ne']
  refine ⟨(hT'.lexMinRatioRow?_eq_some_iff hslack (T.basis pRow) pRow).2
      ⟨hmat_self ▸ hT.detVal_pos, fun i hi _ => ?_⟩,
    (hT'.pivot pRow (T.basis pRow) (hmat_self ▸ hT.detVal_pos)).eq_of_basis_eq hT
      (funext fun i => by by_cases hi : i = pRow <;> simp [T', hi])⟩
  rw [lexRatioLt, hmat_self, hmat_ne i hi, hT.detVal_smul_pivot_lexRow hi enter hp,
    lexLt_iff_isLexPos_sub]
  simpa [T'] using (isLexPos_smul_iff hp).2 (hlex i)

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
  have hlexRow (i : Fin r) : T₂.lexRow slack i = T₁.lexRow slack (π i) :=
    funext <| Fin.cases (hrhs i) fun k => hmat i (slack k)
  refine ⟨⟨fun h i => by simpa [hlexRow (π.symm i)] using h (π.symm i),
      fun h i => hlexRow i ▸ h (π i)⟩, fun enter => ?_⟩
  cases h1 : T₁.lexMinRatioRow? slack enter with
  | none =>
    simp [(h₂.lexMinRatioRow?_eq_none_iff hslack enter).2 fun i =>
      hmat i enter ▸ (h₁.lexMinRatioRow?_eq_none_iff hslack enter).1 h1 (π i)]
  | some row₁ =>
    obtain ⟨hp₁, hmin₁⟩ := (h₁.lexMinRatioRow?_eq_some_iff hslack enter row₁).1 h1
    have h2 : T₂.lexMinRatioRow? slack enter = some (π.symm row₁) :=
      (h₂.lexMinRatioRow?_eq_some_iff hslack enter (π.symm row₁)).2
        ⟨by simpa [hmat] using hp₁, fun i hi hpi => by
          simpa [lexRatioLt, hmat, hlexRow] using
            hmin₁ (π i) (fun heq => hi (by simpa using congrArg π.symm heq))
              (by simpa [hmat] using hpi)⟩
    simp [h2, hb]

end IntegerTableau

end Cslib.Algorithms.Lean.Simplex
