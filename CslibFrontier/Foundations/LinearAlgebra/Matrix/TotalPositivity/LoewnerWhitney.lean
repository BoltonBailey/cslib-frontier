/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Fekete
import CslibFrontier.Tactic.FinIndex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Loewner–Whitney elementary bidiagonal factorization

Canonical `n²`-parameter elementary Jacobi bidiagonal factorization of square totally positive
matrices over arbitrary linearly ordered fields (Whitney 1952, Loewner 1955, Gasca–Peña 1992):
every `n × n` matrix is totally positive if and only if it is assembled from strictly positive
lower and upper Jacobi bidiagonal shears and a strictly positive diagonal matrix, and the
strictly positive factorization parameters are unique.

## Main definitions

* `Cslib.LinearAlgebra.TotalPositivity.lowerJacobiShear`,
  `Cslib.LinearAlgebra.TotalPositivity.upperJacobiShear`: elementary bidiagonal shears
  `1 + c E_{i+1, i}` and `1 + c E_{i, i+1}`.
* `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData`: canonical `n²`-parameter bidiagonal
  factorization data (`lower`, `diag`, `upper`).
* `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.IsPositive`,
  `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.IsNonnegative`: `Prop`-valued
  structures asserting strict positivity and nonnegativity of all parameters.
* `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.toMatrix`: matrix assembled from the
  factorization data.

## Main results

* `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.isTotallyNonnegative`: nonnegative
  Loewner–Whitney parameters always produce a totally nonnegative matrix.
* `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_iff_loewnerWhitney`: strict total
  positivity holds if and only if a matrix admits a strictly positive Loewner–Whitney
  factorization.
* `Cslib.LinearAlgebra.TotalPositivity.LoewnerWhitneyData.eq_of_toMatrix_eq`: uniqueness of
  strictly positive Loewner–Whitney parameters.

## Implementation notes

* The upper shear product is the transpose of the corresponding lower shear product
  (`upperJacobiProd_eq_transpose`), allowing row and column arguments to be proved once and
  transported by transposition.
* Inductive peeling (`lwData_toMatrix_succ`) splits `P.toMatrix` on `Fin (m + 1)` into
  `stageZeroLower ℓ * blockCons d₀ B * (stageZeroLower u).transpose`, whose initial-contiguous
  minors factor cleanly as `A_{a, 0}` (or `A_{0, b}`) times the corresponding minor of `B`
  (`orderedMinor_stageZero_initialCol`, `orderedMinor_stageZero_initialRow`).
* Neville elimination (`neville_stageZero_elim`) inverts the outer bidiagonal shears via
  `lowerBidiagInv` and invokes the Gasca–Peña initial-minor criterion from `Fekete.lean` to show
  that the peeled `(m × m)` block `B` remains totally positive.
* `assert_not_exists Real` guards the strictly ordered-field scope.

## References

* A. M. Whitney, *J. Analyse Math.* (1952), and C. Loewner, *Math. Z.* (1955), elementary
  bidiagonal factorization of totally positive matrices (exact locators not verified offline).
* M. Gasca & J. M. Peña, *Linear Algebra Appl.* (1992), Neville elimination and total positivity
  (exact locators not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.LinearAlgebra.TotalPositivity

open Finset _root_.Matrix

/-! ### 1. Elementary Jacobi bidiagonal shears and Loewner–Whitney data -/

section Definitions

/-- Elementary lower Jacobi bidiagonal shear `1 + c E_{i+1, i}` on `Fin n`. -/
@[expose] def lowerJacobiShear {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (c : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ c

/-- Elementary upper Jacobi bidiagonal shear `1 + c E_{i, i+1}` on `Fin n`. -/
@[expose] def upperJacobiShear {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin (n - 1)) (c : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ c

/-- Canonical `n²`-parameter Loewner–Whitney / Neville bidiagonal factorization data for an
`n × n` matrix. -/
structure LoewnerWhitneyData (n : ℕ) (R : Type*) where
  /-- Lower Neville multiplier at stage `s` and step `t`. -/
  lower : (s : Fin n) → Fin (n - 1 - s.val) → R
  /-- Diagonal pivot entries `d_0, …, d_{n-1}`. -/
  diag : Fin n → R
  /-- Upper Neville multiplier at stage `s` and step `t`. -/
  upper : (s : Fin n) → Fin (n - 1 - s.val) → R

/-- Strict positivity of all Loewner–Whitney parameters. -/
structure LoewnerWhitneyData.IsPositive {R : Type*} [LinearOrder R] [Zero R] {n : ℕ}
    (P : LoewnerWhitneyData n R) : Prop where
  /-- Every lower Neville multiplier is strictly positive. -/
  lower_pos : ∀ s t, 0 < P.lower s t
  /-- Every diagonal pivot entry is strictly positive. -/
  diag_pos : ∀ s, 0 < P.diag s
  /-- Every upper Neville multiplier is strictly positive. -/
  upper_pos : ∀ s t, 0 < P.upper s t

/-- Nonnegativity of all Loewner–Whitney parameters. -/
structure LoewnerWhitneyData.IsNonnegative {R : Type*} [LinearOrder R] [Zero R] {n : ℕ}
    (P : LoewnerWhitneyData n R) : Prop where
  /-- Every lower Neville multiplier is nonnegative. -/
  lower_nonneg : ∀ s t, 0 ≤ P.lower s t
  /-- Every diagonal pivot entry is nonnegative. -/
  diag_nonneg : ∀ s, 0 ≤ P.diag s
  /-- Every upper Neville multiplier is nonnegative. -/
  upper_nonneg : ∀ s t, 0 ≤ P.upper s t

/-- Matrix assembled from elementary Jacobi bidiagonal shears and diagonal pivots. -/
@[expose] def LoewnerWhitneyData.toMatrix {R : Type*} [CommRing R] {n : ℕ}
    (P : LoewnerWhitneyData n R) : Matrix (Fin n) (Fin n) R :=
  (((List.finRange n).map fun s =>
    ((List.finRange (n - 1 - s.val)).map fun t =>
      lowerJacobiShear ⟨n - 2 - t.val, by omega⟩ (P.lower s t)).prod).prod) *
  Matrix.diagonal P.diag *
  (((List.finRange n).reverse.map fun s =>
    ((List.finRange (n - 1 - s.val)).reverse.map fun t =>
      upperJacobiShear ⟨n - 2 - t.val, by omega⟩ (P.upper s t)).prod).prod)

end Definitions

/-! ### 2. Transpose symmetry and total nonnegativity of elementary shears -/

section ShearSymmetry

variable {R : Type*} [CommRing R]

private theorem lowerJacobiShear_apply {n : ℕ} (i : Fin (n - 1)) (c : R) (a b : Fin n) :
    lowerJacobiShear i c a b =
      (if a = b then 1 else 0) +
        if (⟨i.val + 1, by omega⟩ : Fin n) = a ∧ (⟨i.val, by omega⟩ : Fin n) = b then c else 0 := by
  simp [lowerJacobiShear, Matrix.transvection, Matrix.one_apply, Matrix.single_apply]

private theorem upperJacobiShear_eq_transpose {n : ℕ} (i : Fin (n - 1)) (c : R) :
    upperJacobiShear i c = (lowerJacobiShear i c).transpose := by
  ext a b
  simp [upperJacobiShear, lowerJacobiShear, Matrix.transvection, Matrix.one_apply,
    Matrix.single_apply, eq_comm, and_comm]

private theorem list_prod_transpose {n : ℕ} (L : List (Matrix (Fin n) (Fin n) R)) :
    L.prod.transpose = (L.reverse.map Matrix.transpose).prod := by
  induction L with
  | nil => simp
  | cons M rest ih =>
    simp [List.prod_cons, Matrix.transpose_mul, ih, List.reverse_cons, List.map_append,
      List.prod_append]

/-- The reversed product of upper Jacobi bidiagonal shears is the transpose of the corresponding
lower Jacobi bidiagonal shear product. -/
theorem upperJacobiProd_eq_transpose {n : ℕ}
    (f : ∀ s : Fin n, Fin (n - 1 - s.val) → R) :
    ((List.finRange n).reverse.map fun s =>
      ((List.finRange (n - 1 - s.val)).reverse.map fun t =>
        upperJacobiShear (n := n) ⟨n - 2 - t.val, by omega⟩
          (f s t)).prod).prod =
    (((List.finRange n).map fun s =>
      ((List.finRange (n - 1 - s.val)).map fun t =>
        lowerJacobiShear (n := n) ⟨n - 2 - t.val, by omega⟩
          (f s t)).prod).prod).transpose := by
  rw [list_prod_transpose, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, list_prod_transpose, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  exact upperJacobiShear_eq_transpose _ _

end ShearSymmetry

section TotalNonnegativity

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem isTotallyNonnegative_lowerJacobiShear {n : ℕ} (i : Fin (n - 1)) {c : R}
    (hc : 0 ≤ c) : IsTotallyNonnegative (lowerJacobiShear i c) := by
  intro I J hIJ
  unfold orderedMinor
  set f := I.orderEmbOfFin rfl
  set g := J.orderEmbOfFin hIJ.symm
  set r₁ : Fin n := ⟨i.val + 1, by omega⟩
  set r₀ : Fin n := ⟨i.val, by omega⟩
  by_cases hr₁ : r₁ ∈ I
  · -- Row `r₁` is present: split row `a₀` by multilinearity into the identity and shifted minors.
    obtain ⟨a₀, ha₀⟩ : r₁ ∈ Set.range f := by rwa [Finset.range_orderEmbOfFin]
    let M₁ : Matrix (Fin I.card) (Fin I.card) R := (1 : Matrix (Fin n) (Fin n) R).submatrix f g
    let u : Fin I.card → R := fun b => if r₁ = g b then 1 else 0
    let v : Fin I.card → R := fun b => if r₀ = g b then 1 else 0
    have hsplit : (lowerJacobiShear i c).submatrix f g = M₁.updateRow a₀ (u + c • v) := by
      ext a b
      by_cases ha : a = a₀
      · subst ha
        by_cases hgb : r₀ = g b <;>
          simp [Matrix.submatrix_apply, ha₀, lowerJacobiShear_apply, Matrix.updateRow_self,
            u, v, r₁, r₀, hgb]
      · have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ f a :=
          fun h => ha (f.injective (h.symm.trans ha₀.symm))
        simp [Matrix.submatrix_apply, lowerJacobiShear_apply, Matrix.updateRow_ne ha, M₁,
          Matrix.one_apply, hne]
    have hM1eq : M₁.updateRow a₀ u = M₁ := by
      ext a b
      by_cases ha : a = a₀ <;> simp [ha, M₁, Matrix.one_apply, u, ha₀]
    rw [hsplit, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hM1eq]
    have h1 : 0 ≤ M₁.det := Matrix.IsTotallyNonneg.one f.strictMono g.strictMono
    have h2 : 0 ≤ (M₁.updateRow a₀ v).det := by
      by_cases hr₀ : r₀ ∈ I
      · obtain ⟨a₁, ha₁⟩ : r₀ ∈ Set.range f := by rwa [Finset.range_orderEmbOfFin]
        have ha01 : a₀ ≠ a₁ := fun h => by
          have hv := congrArg Fin.val (ha₀.symm.trans (h ▸ ha₁))
          dsimp [r₁, r₀] at hv
          omega
        have hrows : (M₁.updateRow a₀ v) a₀ = (M₁.updateRow a₀ v) a₁ := by
          ext b
          simp [Matrix.updateRow_self, Matrix.updateRow_ne ha01.symm, M₁, Matrix.one_apply, v, ha₁]
        rw [Matrix.det_zero_of_row_eq ha01 hrows]
      · -- Replacing `r₁` with `r₀` preserves strict monotonicity since `r₀ ∉ I` and `r₁ = r₀ + 1`.
        let f' : Fin I.card → Fin n := Function.update f a₀ r₀
        have hf'_mono : StrictMono f' := fun a b hab => by
          by_cases ha : a = a₀
          · have hne : b ≠ a₀ := ne_of_gt (ha ▸ hab)
            simp only [f', ha, Function.update_self, Function.update_of_ne hne]
            exact lt_trans (Fin.mk_lt_mk.mpr (by omega)) (ha₀ ▸ f.strictMono (ha ▸ hab))
          · by_cases hb : b = a₀
            · simp only [f', hb, Function.update_self, Function.update_of_ne ha]
              have hlt : f a < r₁ := ha₀ ▸ f.strictMono (hb ▸ hab)
              have hlt_val : (f a).val < i.val + 1 := hlt
              have hne : (f a).val ≠ i.val := fun hv =>
                hr₀ ((Fin.ext hv : f a = r₀) ▸ Finset.orderEmbOfFin_mem I rfl a)
              refine Fin.lt_def.mpr ?_
              dsimp only [r₀]
              omega
            · simp only [f', Function.update_of_ne ha, Function.update_of_ne hb]
              exact f.strictMono hab
        have hM2eq : M₁.updateRow a₀ v = (1 : Matrix (Fin n) (Fin n) R).submatrix f' g := by
          ext a b
          by_cases ha : a = a₀ <;> simp [ha, f', M₁, v, Matrix.one_apply]
        rw [hM2eq]
        exact Matrix.IsTotallyNonneg.one hf'_mono g.strictMono
    exact add_nonneg h1 (mul_nonneg hc h2)
  · -- Row `r₁` is absent: the submatrix agrees entrywise with the identity matrix.
    have hsub : (lowerJacobiShear i c).submatrix f g =
        (1 : Matrix (Fin n) (Fin n) R).submatrix f g := by
      ext a b
      have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ f a := fun h => by
        have hmem := Finset.orderEmbOfFin_mem I rfl a
        rw [← h] at hmem
        exact hr₁ hmem
      simp [lowerJacobiShear_apply, Matrix.one_apply, hne]
    rw [hsub]
    exact Matrix.IsTotallyNonneg.one f.strictMono g.strictMono

private theorem isTotallyNonnegative_list_prod {n : ℕ} (L : List (Matrix (Fin n) (Fin n) R))
    (hL : ∀ M ∈ L, IsTotallyNonnegative M) : IsTotallyNonnegative L.prod := by
  induction L with
  | nil =>
    exact fun I J hIJ =>
      Matrix.IsTotallyNonneg.one
        (I.orderEmbOfFin rfl).strictMono (J.orderEmbOfFin hIJ.symm).strictMono
  | cons M rest ih =>
    rw [List.prod_cons]
    exact (hL M List.mem_cons_self).mul (ih fun X hX => hL X (List.mem_cons_of_mem M hX))

/-- Nonnegative Loewner–Whitney parameters always yield a totally nonnegative matrix. -/
theorem LoewnerWhitneyData.isTotallyNonnegative {n : ℕ} {P : LoewnerWhitneyData n R}
    (hP : P.IsNonnegative) : IsTotallyNonnegative P.toMatrix := by
  have hlow : ∀ (f : ∀ s : Fin n, Fin (n - 1 - s.val) → R), (∀ s t, 0 ≤ f s t) →
      IsTotallyNonnegative
        (((List.finRange n).map fun s =>
          ((List.finRange (n - 1 - s.val)).map fun t =>
            lowerJacobiShear (n := n) ⟨n - 2 - t.val, by omega⟩
              (f s t)).prod).prod) := fun f hf =>
    isTotallyNonnegative_list_prod _ fun M hM => by
      rcases List.mem_map.mp hM with ⟨s, _, rfl⟩
      refine isTotallyNonnegative_list_prod _ fun X hX => ?_
      rcases List.mem_map.mp hX with ⟨t, _, rfl⟩
      exact isTotallyNonnegative_lowerJacobiShear _ (hf s t)
  unfold LoewnerWhitneyData.toMatrix
  rw [upperJacobiProd_eq_transpose P.upper]
  have hdiag : IsTotallyNonnegative (Matrix.diagonal P.diag) := fun I J hIJ =>
    Matrix.IsTotallyNonneg.diagonal hP.diag_nonneg
      (I.orderEmbOfFin rfl).strictMono (J.orderEmbOfFin hIJ.symm).strictMono
  exact ((hlow P.lower hP.lower_nonneg).mul hdiag).mul
    (hlow P.upper hP.upper_nonneg).transpose

end TotalNonnegativity

/-! ### 3. Stage-zero bidiagonal peeling, inverse, and initial-minor factoring -/

section StageZeroDecomposition

variable {R : Type*} [CommRing R]

private def stageZeroLower {m : ℕ} (ℓ : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  ((List.finRange m).map fun t =>
    lowerJacobiShear ⟨m - 1 - t.val, by omega⟩ (ℓ t)).prod

private def lowerBidiagInv {m : ℕ} (ℓ : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : i.val = j.val + 1 then -(ℓ ⟨m - 1 - j.val, by omega⟩)
    else 0

private def partialLower {m : ℕ} (ℓ : Fin m → R) (k : ℕ) (hk : k ≤ m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  ((List.finRange k).map fun t =>
    lowerJacobiShear ⟨m - 1 - t.val, by omega⟩ (ℓ ⟨t.val, by omega⟩)).prod

private def partialBidiagInv {m : ℕ} (ℓ : Fin m → R) (k : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if i = j then 1
    else if h : i.val = j.val + 1 ∧ m - k ≤ j.val then
      -(ℓ ⟨m - 1 - j.val, by omega⟩)
    else 0

private theorem lowerJacobiShear_mul_neg {n : ℕ} (i : Fin (n - 1)) (c : R) :
    lowerJacobiShear i (-c) * lowerJacobiShear i c = 1 := by
  have hne : (⟨i.val + 1, by omega⟩ : Fin n) ≠ ⟨i.val, by omega⟩ :=
    Fin.ne_of_val_ne (Nat.succ_ne_self i.val)
  simp [lowerJacobiShear, Matrix.transvection_mul_transvection_same, hne]

private theorem lowerJacobiShear_neg_mul {n : ℕ} (i : Fin (n - 1)) (c : R) :
    lowerJacobiShear i c * lowerJacobiShear i (-c) = 1 := by
  simpa using lowerJacobiShear_mul_neg i (-c)

private theorem partialBidiagInv_succ {m : ℕ} (ℓ : Fin m → R) (k : ℕ) (hk : k < m) :
    partialBidiagInv ℓ (k + 1) =
      lowerJacobiShear ⟨m - 1 - k, by omega⟩ (-(ℓ ⟨k, hk⟩)) * partialBidiagInv ℓ k := by
  ext i j
  dsimp only [lowerJacobiShear]
  set r₁ : Fin (m + 1) := ⟨m - 1 - k + 1, by omega⟩
  set r₀ : Fin (m + 1) := ⟨m - 1 - k, by omega⟩
  by_cases hi : i = r₁
  · subst hi
    rw [Matrix.transvection_mul_apply_same]
    simp only [partialBidiagInv, Matrix.of_apply]
    have h1 : ¬ (r₁.val = j.val + 1 ∧ m - k ≤ j.val) := by
      dsimp only [r₁]
      omega
    have h2 : ¬ (r₀.val = j.val + 1 ∧ m - k ≤ j.val) := by
      dsimp only [r₀]
      omega
    simp only [h1, h2, ↓reduceDIte]
    by_cases hj1 : r₁ = j
    · subst hj1
      have hne : r₀ ≠ r₁ := Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_self _))
      simp [hne]
    · by_cases hj0 : r₀ = j
      · subst hj0
        have hcond : r₁.val = r₀.val + 1 ∧ m - (k + 1) ≤ r₀.val := by
          dsimp only [r₁, r₀]
          omega
        have hidx : (⟨m - 1 - r₀.val, by omega⟩ : Fin m) = ⟨k, hk⟩ :=
          Fin.ext (Nat.sub_sub_self (by omega))
        simp [hj1, hcond, hidx]
      · have hcond : ¬ (r₁.val = j.val + 1 ∧ m - (k + 1) ≤ j.val) := fun ⟨hv, _⟩ =>
          hj0 (Fin.ext (Nat.succ.inj hv))
        rw [ite_eq_right hj1, ite_eq_right hj1, ite_eq_right hj0, dite_eq_right hcond]
        ring
  · have hmul : (Matrix.transvection r₁ r₀ (-(ℓ ⟨k, hk⟩)) * partialBidiagInv ℓ k) i j =
        partialBidiagInv ℓ k i j := by
      simp [Matrix.transvection, Matrix.add_mul, hi]
    rw [hmul]
    simp only [partialBidiagInv, Matrix.of_apply]
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right hij, ite_eq_right hij]
      by_cases hcond : i.val = j.val + 1 ∧ m - k ≤ j.val
      · rw [dite_eq_left ⟨hcond.left, by omega⟩, dite_eq_left hcond]
      · have hne : i.val ≠ m - 1 - k + 1 := fun hv => hi (Fin.ext hv)
        have hcond' : ¬ (i.val = j.val + 1 ∧ m - (k + 1) ≤ j.val) := fun ⟨h1, h2⟩ =>
          hcond ⟨h1, by omega⟩
        rw [dite_eq_right hcond', dite_eq_right hcond]

private theorem partialLower_inv_both {m : ℕ} (ℓ : Fin m → R) (k : ℕ) (hk : k ≤ m) :
    partialBidiagInv ℓ k * partialLower ℓ k hk = 1 ∧
      partialLower ℓ k hk * partialBidiagInv ℓ k = 1 := by
  induction k with
  | zero =>
    have h1 : partialLower ℓ 0 hk = 1 := by simp [partialLower]
    have h2 : partialBidiagInv ℓ 0 = 1 := by
      ext i j
      simp only [partialBidiagInv, Matrix.of_apply, Matrix.one_apply, Nat.sub_zero]
      by_cases hij : i = j
      · simp [hij]
      · have hcond : ¬ (i.val = j.val + 1 ∧ m ≤ j.val) := by
          rintro ⟨h1, h2⟩
          have := i.isLt
          omega
        simp [hij, hcond]
    simp [h1, h2]
  | succ k ih =>
    have hklt : k < m := by omega
    have hpl : partialLower ℓ (k + 1) hk =
        partialLower ℓ k (by omega) * lowerJacobiShear ⟨m - 1 - k, by omega⟩ (ℓ ⟨k, hklt⟩) := by
      unfold partialLower
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.map_map]
      rfl
    have hpb := partialBidiagInv_succ ℓ k hklt
    rcases ih (by omega) with ⟨ihl, ihr⟩
    constructor
    · rw [hpb, hpl, Matrix.mul_assoc, ← Matrix.mul_assoc (partialBidiagInv ℓ k), ihl,
        Matrix.one_mul, lowerJacobiShear_mul_neg]
    · rw [hpl, hpb, Matrix.mul_assoc, ← Matrix.mul_assoc (lowerJacobiShear _ _),
        lowerJacobiShear_neg_mul, Matrix.one_mul, ihr]

private theorem lowerBidiagInv_mul_stageZeroLower {m : ℕ} (ℓ : Fin m → R) :
    lowerBidiagInv ℓ * stageZeroLower ℓ = 1 := by
  have h1 : lowerBidiagInv ℓ = partialBidiagInv ℓ m :=
    Matrix.ext fun i j => by simp [lowerBidiagInv, partialBidiagInv]
  rw [h1]
  exact (partialLower_inv_both ℓ m le_rfl).left

private theorem stageZeroLower_mul_lowerBidiagInv {m : ℕ} (ℓ : Fin m → R) :
    stageZeroLower ℓ * lowerBidiagInv ℓ = 1 := by
  have h1 : lowerBidiagInv ℓ = partialBidiagInv ℓ m :=
    Matrix.ext fun i j => by simp [lowerBidiagInv, partialBidiagInv]
  rw [h1]
  exact (partialLower_inv_both ℓ m le_rfl).right

private theorem lowerBidiagInv_mul_apply_zero {m n : ℕ}
    (ℓ : Fin m → R) (A : Matrix (Fin (m + 1)) (Fin n) R) (j : Fin n) :
    (lowerBidiagInv ℓ * A) 0 j = A 0 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [lowerBidiagInv]
  · intro x _ hx
    simp [lowerBidiagInv, hx.symm]
  · simp

private theorem lowerBidiagInv_mul_apply_succ {m n : ℕ}
    (ℓ : Fin m → R) (A : Matrix (Fin (m + 1)) (Fin n) R) (i : Fin m) (j : Fin n) :
    (lowerBidiagInv ℓ * A) i.succ j =
      A i.succ j - ℓ ⟨m - 1 - i.val, by omega⟩ * A i.castSucc j := by
  rw [Matrix.mul_apply]
  have hne : i.succ ≠ i.castSucc := Fin.ne_of_val_ne (by simp)
  rw [← Finset.sum_subset (Finset.subset_univ ({i.succ, i.castSucc} : Finset (Fin (m + 1))))]
  · rw [Finset.sum_pair hne, lowerBidiagInv, Matrix.of_apply, ite_eq_left rfl,
      Matrix.of_apply, ite_eq_right hne, dite_eq_left (by simp : i.succ.val = i.castSucc.val + 1)]
    simp only [Fin.val_castSucc]
    ring
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hval : i.succ.val ≠ x.val + 1 := fun hv => hx.right (Fin.ext (by fin_index))
    simp only [lowerBidiagInv, Matrix.of_apply, ite_eq_right (Ne.symm hx.left),
      dite_eq_right hval, zero_mul]

/-- Unit lower-triangular matrix predicate for internal determinant calculations. -/
private structure IsUnitLowerTri {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop where
  upper_zero : ∀ i j : Fin n, i < j → M i j = 0
  diag_one : ∀ i : Fin n, M i i = 1

private theorem isUnitLowerTri_one {n : ℕ} :
    IsUnitLowerTri (1 : Matrix (Fin n) (Fin n) R) where
  upper_zero _ _ h := by simp [ne_of_lt h]
  diag_one _ := by simp

private theorem isUnitLowerTri_mul {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : IsUnitLowerTri A) (hB : IsUnitLowerTri B) :
    IsUnitLowerTri (A * B) where
  upper_zero i j hij :=
    Matrix.BlockTriangular.mul (b := OrderDual.toDual) hA.upper_zero hB.upper_zero hij
  diag_one i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.diag_one i, hB.diag_one i, one_mul]
    · intro x _ hxi
      rcases lt_or_gt_of_ne hxi with hlt | hgt
      · rw [hB.upper_zero x i hlt, mul_zero]
      · rw [hA.upper_zero i x hgt, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h

private theorem isUnitLowerTri_lowerJacobiShear {n : ℕ} (i : Fin (n - 1)) (c : R) :
    IsUnitLowerTri (lowerJacobiShear i c) where
  upper_zero a b hab := by
    have hnot : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) = a ∧ (⟨i.val, by omega⟩ : Fin n) = b) := by
      rintro ⟨ha, hb⟩
      exact absurd (ha ▸ hb ▸ hab) (not_lt.mpr (Fin.mk_le_mk.mpr (by omega)))
    simp [lowerJacobiShear, Matrix.transvection, ne_of_lt hab, hnot]
  diag_one a := by
    have hnot : ¬ ((⟨i.val + 1, by omega⟩ : Fin n) = a ∧ (⟨i.val, by omega⟩ : Fin n) = a) := by
      rintro ⟨h1, h2⟩
      exact absurd (congrArg Fin.val (h1.trans h2.symm)) (by simp)
    simp [lowerJacobiShear, Matrix.transvection, hnot]

private theorem isUnitLowerTri_stageZeroLower {m : ℕ} (ℓ : Fin m → R) :
    IsUnitLowerTri (stageZeroLower ℓ) := by
  have hprod : ∀ L : List (Matrix (Fin (m + 1)) (Fin (m + 1)) R),
      (∀ X ∈ L, IsUnitLowerTri X) → IsUnitLowerTri L.prod := by
    intro L hL
    induction L with
    | nil => exact isUnitLowerTri_one
    | cons X rest ih =>
      rw [List.prod_cons]
      exact isUnitLowerTri_mul (hL X List.mem_cons_self)
        (ih fun Y hY => hL Y (List.mem_cons_of_mem X hY))
  refine hprod _ fun X hX => ?_
  rcases List.mem_map.mp hX with ⟨t, _, rfl⟩
  exact isUnitLowerTri_lowerJacobiShear _ _

private theorem det_of_isUnitLowerTri {n : ℕ} {M : Matrix (Fin n) (Fin n) R}
    (hM : IsUnitLowerTri M) : M.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular M hM.upper_zero]
  exact Finset.prod_eq_one fun i _ => hM.diag_one i

private theorem isUnitLowerTri_lowerBidiagInv {m : ℕ} (ℓ : Fin m → R) :
    IsUnitLowerTri (lowerBidiagInv ℓ) where
  upper_zero i j hij := by
    have hne : i ≠ j := ne_of_lt hij
    have hnv : i.val ≠ j.val + 1 := by
      have : i.val < j.val := hij
      omega
    simp [lowerBidiagInv, hne, hnv]
  diag_one i := by simp [lowerBidiagInv]

private def blockCons {m : ℕ} (d₀ : R) (B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases d₀ (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => B i' j') j) i

private theorem blockCons_succ_zero {m : ℕ} (d₀ : R) (B : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    blockCons d₀ B i.succ 0 = 0 :=
  rfl

private theorem blockCons_succ_succ {m : ℕ} (d₀ : R) (B : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    blockCons d₀ B i.succ j.succ = B i j :=
  rfl

private theorem blockCons_one {m : ℕ} :
    blockCons (1 : R) (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockCons]
  · simp [blockCons, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
  · simp [blockCons, Matrix.one_apply, Fin.succ_ne_zero i']
  · simp [blockCons, Matrix.one_apply]

private theorem blockCons_mul {m : ℕ} (d₁ d₂ : R) (B₁ B₂ : Matrix (Fin m) (Fin m) R) :
    blockCons d₁ B₁ * blockCons d₂ B₂ = blockCons (d₁ * d₂) (B₁ * B₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockCons]
  · simp [blockCons]
  · simp [blockCons]
  · simp [blockCons, Matrix.mul_apply]

private theorem blockCons_transpose {m : ℕ} (d₀ : R) (B : Matrix (Fin m) (Fin m) R) :
    (blockCons d₀ B).transpose = blockCons d₀ B.transpose := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> rfl

private theorem blockCons_diagonal {m : ℕ} (d : Fin (m + 1) → R) :
    Matrix.diagonal d = blockCons (d 0) (Matrix.diagonal (d ∘ Fin.succ)) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockCons]
  · simp [blockCons, Matrix.diagonal_apply, (Fin.succ_ne_zero j').symm]
  · simp [blockCons, Matrix.diagonal_apply, Fin.succ_ne_zero i']
  · simp [blockCons, Matrix.diagonal_apply]

private theorem blockCons_lowerJacobiShear {m : ℕ} (i : Fin (m - 1)) (c : R) :
    blockCons (1 : R) (lowerJacobiShear i c) =
      lowerJacobiShear (n := m + 1) ⟨i.val + 1, by omega⟩ c := by
  ext a b
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
  · have hne : (⟨i.val + 1 + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simp [blockCons, lowerJacobiShear, Matrix.transvection, Matrix.single_apply, hne]
  · have hne : (⟨i.val + 1 + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simp [blockCons, lowerJacobiShear, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
      hne, (Fin.succ_ne_zero b').symm]
  · have hne : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simp [blockCons, lowerJacobiShear, Matrix.transvection, Matrix.one_apply, Matrix.single_apply,
      hne, Fin.succ_ne_zero a']
  · rw [blockCons_succ_succ, lowerJacobiShear_apply, lowerJacobiShear_apply]
    have h1 : (⟨i.val + 1 + 1, by omega⟩ : Fin (m + 1)) = a'.succ ↔
        (⟨i.val + 1, by omega⟩ : Fin m) = a' := by
      simp [Fin.ext_iff]
    have h2 : (⟨i.val + 1, by omega⟩ : Fin (m + 1)) = b'.succ ↔
        (⟨i.val, by omega⟩ : Fin m) = b' := by
      simp [Fin.ext_iff]
    simp [Fin.succ_inj, h1, h2]

end StageZeroDecomposition

section DataPeeling

variable {R : Type*} {m : ℕ}

private def lwLower0 (P : LoewnerWhitneyData (m + 1) R) : Fin m → R :=
  fun t => P.lower 0 (Fin.cast (by simp) t)

private def lwUpper0 (P : LoewnerWhitneyData (m + 1) R) : Fin m → R :=
  fun t => P.upper 0 (Fin.cast (by simp) t)

private theorem sub_succ_eq_sub (s : Fin m) :
    (m + 1) - 1 - s.succ.val = m - 1 - s.val := by
  fin_index

private def lwTail (P : LoewnerWhitneyData (m + 1) R) :
    LoewnerWhitneyData m R where
  lower s t := P.lower s.succ (Fin.cast (sub_succ_eq_sub s).symm t)
  diag s := P.diag s.succ
  upper s t := P.upper s.succ (Fin.cast (sub_succ_eq_sub s).symm t)

private def lwCons (ℓ : Fin m → R) (d₀ : R) (u : Fin m → R)
    (P : LoewnerWhitneyData m R) : LoewnerWhitneyData (m + 1) R where
  lower s := Fin.cases (motive := fun s => Fin ((m + 1) - 1 - s.val) → R)
    (fun t => ℓ (Fin.cast (by simp) t)) (fun s' t => P.lower s' (Fin.cast (sub_succ_eq_sub s') t)) s
  diag := Fin.cons d₀ P.diag
  upper s := Fin.cases (motive := fun s => Fin ((m + 1) - 1 - s.val) → R)
    (fun t => u (Fin.cast (by simp) t)) (fun s' t => P.upper s' (Fin.cast (sub_succ_eq_sub s') t)) s

private theorem lwLower0_lwCons (ℓ : Fin m → R) (d₀ : R) (u : Fin m → R)
    (P : LoewnerWhitneyData m R) : lwLower0 (lwCons ℓ d₀ u P) = ℓ := by
  funext t
  dsimp only [lwLower0, lwCons]
  rw [Fin.cases_zero]
  rfl

private theorem lwUpper0_lwCons (ℓ : Fin m → R) (d₀ : R) (u : Fin m → R)
    (P : LoewnerWhitneyData m R) : lwUpper0 (lwCons ℓ d₀ u P) = u := by
  funext t
  dsimp only [lwUpper0, lwCons]
  rw [Fin.cases_zero]
  rfl

private theorem lwTail_lwCons (ℓ : Fin m → R) (d₀ : R) (u : Fin m → R)
    (P : LoewnerWhitneyData m R) : lwTail (lwCons ℓ d₀ u P) = P := by
  cases P
  dsimp only [lwTail, lwCons]
  congr 1

end DataPeeling

section StageZeroCommRing

variable {R : Type*} [CommRing R]

private abbrev stageZeroStep {m : ℕ} (ℓ u : Fin m → R) (d₀ : R)
    (B : Matrix (Fin m) (Fin m) R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  stageZeroLower ℓ * blockCons d₀ B * (stageZeroLower u).transpose

private theorem lwData_toMatrix_succ {m : ℕ} (P : LoewnerWhitneyData (m + 1) R) :
    P.toMatrix = stageZeroStep (lwLower0 P) (lwUpper0 P) (P.diag 0) (lwTail P).toMatrix := by
  have hblockProd : ∀ (L : List (Matrix (Fin m) (Fin m) R)),
      (L.map (blockCons (1 : R))).prod = blockCons (1 : R) L.prod := by
    intro L
    induction L with
    | nil => simp [blockCons_one]
    | cons X rest ih =>
      rw [List.map_cons, List.prod_cons, ih, blockCons_mul, one_mul, List.prod_cons]
  have hmap_cast : ∀ {a b : ℕ} (h : a = b) (f : Fin a → Matrix (Fin (m + 1)) (Fin (m + 1)) R),
      ((List.finRange a).map f).prod =
        ((List.finRange b).map fun t => f (Fin.cast h.symm t)).prod := by
    rintro a _ rfl f
    rfl
  -- Peel stage `0` off the lower shear product and lift the remaining stages via `blockCons 1`.
  have hlower_eq : ∀ (f : ∀ s : Fin (m + 1), Fin ((m + 1) - 1 - s.val) → R),
      (((List.finRange (m + 1)).map fun s =>
        ((List.finRange ((m + 1) - 1 - s.val)).map fun t =>
          lowerJacobiShear (n := m + 1) ⟨(m + 1) - 2 - t.val, by omega⟩
            (f s t)).prod).prod) =
      stageZeroLower (fun t => f 0 (Fin.cast (by simp) t)) *
        blockCons (1 : R)
          (((List.finRange m).map fun s =>
            ((List.finRange (m - 1 - s.val)).map fun t =>
              lowerJacobiShear (n := m) ⟨m - 2 - t.val, by omega⟩
                (f s.succ (Fin.cast (sub_succ_eq_sub s).symm t))).prod).prod) := by
    intro f
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    congr 1
    rw [← hblockProd, List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    rw [hmap_cast (sub_succ_eq_sub s)]
    rw [← hblockProd, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply]
    rw [blockCons_lowerJacobiShear]
    congr 1
    ext
    dsimp
    omega
  have hupper_eq :
      (((List.finRange (m + 1)).reverse.map fun s =>
        ((List.finRange ((m + 1) - 1 - s.val)).reverse.map fun t =>
          upperJacobiShear ⟨(m + 1) - 2 - t.val, by omega⟩
            (P.upper s t)).prod).prod) =
      blockCons (1 : R)
        (((List.finRange m).reverse.map fun s =>
          ((List.finRange (m - 1 - s.val)).reverse.map fun t =>
            upperJacobiShear ⟨m - 2 - t.val, by omega⟩
              ((lwTail P).upper s t)).prod).prod) *
      (stageZeroLower (lwUpper0 P)).transpose := by
    rw [upperJacobiProd_eq_transpose P.upper, upperJacobiProd_eq_transpose (lwTail P).upper,
      hlower_eq P.upper, Matrix.transpose_mul, blockCons_transpose]
    rfl
  unfold LoewnerWhitneyData.toMatrix stageZeroStep
  rw [hlower_eq P.lower, hupper_eq, blockCons_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockCons (1 : R) _), blockCons_mul, one_mul,
    ← Matrix.mul_assoc (blockCons (P.diag 0) _), blockCons_mul, mul_one]
  exact congrArg (stageZeroLower (lwLower0 P) * ·)
    (congrArg (· * (stageZeroLower (lwUpper0 P)).transpose)
      (congrArg (blockCons (P.diag 0)) (Matrix.mul_assoc _ _ _)))

private theorem blockCons_mul_stageZeroLower_transpose_col0 {m : ℕ}
    (u : Fin m → R) (d₀ : R) (B : Matrix (Fin m) (Fin m) R) (i : Fin (m + 1)) :
    (blockCons d₀ B * (stageZeroLower u).transpose) i 0 = if i = 0 then d₀ else 0 := by
  have hU := isUnitLowerTri_stageZeroLower u
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
  · rw [Matrix.transpose_apply, hU.diag_one 0, mul_one]
    refine Fin.cases rfl (fun i' => by simp [blockCons]) i
  · intro x _ hx
    rw [Matrix.transpose_apply, hU.upper_zero 0 x (Fin.pos_of_ne_zero hx), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem stageZeroStep_firstCol_and_row {m : ℕ}
    (ℓ u : Fin m → R) (d₀ : R) (B : Matrix (Fin m) (Fin m) R) :
    stageZeroStep ℓ u d₀ B 0 0 = d₀ ∧
      (∀ i : Fin m, stageZeroStep ℓ u d₀ B i.succ 0 =
        ℓ ⟨m - 1 - i.val, by omega⟩ * stageZeroStep ℓ u d₀ B i.castSucc 0) ∧
      (∀ j : Fin m, stageZeroStep ℓ u d₀ B 0 j.succ =
        u ⟨m - 1 - j.val, by omega⟩ * stageZeroStep ℓ u d₀ B 0 j.castSucc) := by
  have hcol : ∀ (ℓ' u' : Fin m → R) (B' : Matrix (Fin m) (Fin m) R),
      stageZeroStep ℓ' u' d₀ B' 0 0 = d₀ ∧
        ∀ i : Fin m, stageZeroStep ℓ' u' d₀ B' i.succ 0 =
          ℓ' ⟨m - 1 - i.val, by omega⟩ * stageZeroStep ℓ' u' d₀ B' i.castSucc 0 := by
    intro ℓ' u' B'
    have hL := isUnitLowerTri_stageZeroLower ℓ'
    have hA00 : stageZeroStep ℓ' u' d₀ B' 0 0 = d₀ := by
      unfold stageZeroStep
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))]
      · rw [blockCons_mul_stageZeroLower_transpose_col0, ite_eq_left rfl, hL.diag_one 0, one_mul]
      · intro x _ hx
        rw [blockCons_mul_stageZeroLower_transpose_col0, ite_eq_right hx, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    refine ⟨hA00, fun i => ?_⟩
    have hmul : lowerBidiagInv ℓ' * stageZeroStep ℓ' u' d₀ B' =
        blockCons d₀ B' * (stageZeroLower u').transpose := by
      simp only [stageZeroStep, ← Matrix.mul_assoc, lowerBidiagInv_mul_stageZeroLower,
        Matrix.one_mul]
    have h0 : (lowerBidiagInv ℓ' * stageZeroStep ℓ' u' d₀ B') i.succ 0 = 0 := by
      rw [hmul, blockCons_mul_stageZeroLower_transpose_col0, ite_eq_right (Fin.succ_ne_zero i)]
    rw [lowerBidiagInv_mul_apply_succ] at h0
    exact sub_eq_zero.mp h0
  rcases hcol ℓ u B with ⟨hA00, hcol_rel⟩
  have hAT : (stageZeroStep ℓ u d₀ B).transpose = stageZeroStep u ℓ d₀ B.transpose := by
    simp only [stageZeroStep, Matrix.transpose_mul, Matrix.transpose_transpose,
      blockCons_transpose, Matrix.mul_assoc]
  have hrow_rel : ∀ j : Fin m, stageZeroStep ℓ u d₀ B 0 j.succ =
      u ⟨m - 1 - j.val, by omega⟩ * stageZeroStep ℓ u d₀ B 0 j.castSucc := by
    have h := (hcol u ℓ B.transpose).right
    simpa [← hAT, Matrix.transpose_apply] using h
  exact ⟨hA00, hcol_rel, hrow_rel⟩

private theorem orderedMinor_stageZero_initialCol {m : ℕ}
    (ℓ u : Fin m → R) (d₀ : R) (B : Matrix (Fin m) (Fin m) R)
    (a k : ℕ) (ha : a + (k + 1) ≤ m + 1) :
    orderedMinor (stageZeroStep ℓ u d₀ B) (blockFinset a (k + 1)) (blockFinset 0 (k + 1))
        (by rw [card_blockFinset _ _ ha, card_blockFinset _ _ (by omega)]) =
      stageZeroStep ℓ u d₀ B ⟨a, by omega⟩ 0 *
        orderedMinor B (blockFinset a k) (blockFinset 0 k)
          (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ (by omega)]) := by
  set A := stageZeroStep ℓ u d₀ B
  rw [orderedMinor_blockFinset A a 0 (k + 1) ha (by omega),
    orderedMinor_blockFinset B a 0 k (by omega) (by omega)]
  -- Eliminate column `0` below row `0` of the `(k + 1) × (k + 1)` block via `lowerBidiagInv ℓ'`.
  set M_A : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    A.submatrix (fun r : Fin (k + 1) => ⟨a + r.val, by omega⟩)
      (fun c : Fin (k + 1) => ⟨0 + c.val, by omega⟩)
  let ℓ' : Fin k → R := fun t => ℓ ⟨m - 1 - (a + (k - 1 - t.val)), by omega⟩
  let S : Matrix (Fin (k + 1)) (Fin (k + 1)) R := lowerBidiagInv ℓ'
  have hSdet : S.det = 1 := det_of_isUnitLowerTri (isUnitLowerTri_lowerBidiagInv ℓ')
  have hMA : M_A.det = (S * M_A).det := by rw [Matrix.det_mul, hSdet, one_mul]
  let A₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R := blockCons d₀ B * (stageZeroLower u).transpose
  have hLA : lowerBidiagInv ℓ * A = A₁ := by
    simp only [A, stageZeroStep, A₁, ← Matrix.mul_assoc, lowerBidiagInv_mul_stageZeroLower,
      Matrix.one_mul]
  have hSM_zero : ∀ c : Fin (k + 1),
      (S * M_A) 0 c = A ⟨a, by omega⟩ ⟨c.val, by omega⟩ := fun c => by
    rw [lowerBidiagInv_mul_apply_zero]
    simp [M_A]
  have hSM_succ : ∀ (r : Fin k) (c : Fin (k + 1)),
      (S * M_A) r.succ c = A₁ ⟨a + r.val + 1, by omega⟩ ⟨c.val, by omega⟩ := fun r c => by
    rw [lowerBidiagInv_mul_apply_succ]
    have hidx : (⟨m - 1 - (a + (k - 1 - (k - 1 - r.val))), by omega⟩ : Fin m) =
        ⟨m - 1 - (a + r.val), by omega⟩ := Fin.ext (by fin_index)
    have h1 : (⟨a + r.val, by omega⟩ : Fin m).succ = ⟨a + r.val + 1, by omega⟩ :=
      Fin.ext (by fin_index)
    have h2 : (⟨a + r.val, by omega⟩ : Fin m).castSucc = ⟨a + r.val, by omega⟩ :=
      Fin.ext (by fin_index)
    have h3 : (⟨a + (r.val + 1), by omega⟩ : Fin (m + 1)) = ⟨a + r.val + 1, by omega⟩ :=
      Fin.ext (by fin_index)
    dsimp only [ℓ', M_A]
    rw [hidx, Matrix.submatrix_apply, Matrix.submatrix_apply]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.zero_add]
    rw [← hLA, ← h1, lowerBidiagInv_mul_apply_succ, h1, h2, h3]
  have hU := isUnitLowerTri_stageZeroLower u
  have hA1_col0 : ∀ r : Fin k, A₁ ⟨a + r.val + 1, by omega⟩ 0 = 0 := fun r => by
    dsimp only [A₁]
    rw [blockCons_mul_stageZeroLower_transpose_col0]
    exact ite_eq_right (Fin.ne_of_val_ne (by simp))
  -- Expand `(S * M_A).det` along column `0` and factor out the unit upper-triangular block `U_sub`.
  rw [hMA, Matrix.det_succ_column (S * M_A) 0, Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp only [Fin.val_zero, add_zero, pow_zero, one_mul, hSM_zero 0]
    congr 1
    let U_sub : Matrix (Fin k) (Fin k) R :=
      Matrix.of fun p q => (stageZeroLower u).transpose ⟨p.val + 1, by omega⟩ ⟨q.val + 1, by omega⟩
    have hUsub_det : U_sub.det = 1 := by
      rw [← Matrix.det_transpose]
      exact det_of_isUnitLowerTri
        ⟨fun p q hpq => hU.upper_zero _ _ (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hpq 1)),
         fun p => hU.diag_one _⟩
    have hprod :
        (S * M_A).submatrix (0 : Fin (k + 1)).succAbove (0 : Fin (k + 1)).succAbove =
        B.submatrix (fun r : Fin k => ⟨a + r.val, by omega⟩)
          (fun c : Fin k => ⟨0 + c.val, by omega⟩) * U_sub := by
      ext r c
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hSM_succ r c.succ, Fin.val_succ, A₁]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hsucc : (⟨a + r.val + 1, by omega⟩ : Fin (m + 1)) =
          (⟨a + r.val, by omega⟩ : Fin m).succ := Fin.ext (by fin_index)
      have hkm : k ≤ m := by omega
      rw [Fin.sum_univ_succ, hsucc, blockCons_succ_zero, zero_mul, zero_add,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hkm))),
        Finset.sum_map]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp only [U_sub, Matrix.of_apply, blockCons_succ_succ, Fin.castLEEmb_apply, Nat.zero_add]
        rfl
      · intro x _ hx
        have hge : k ≤ x.val := by
          by_contra! hlt
          exact hx (Finset.mem_map.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        rw [Matrix.transpose_apply, hU.upper_zero _ _ (Fin.mk_lt_mk.mpr (by fin_index)), mul_zero]
    rw [hprod, Matrix.det_mul, hUsub_det, mul_one]
  · intro r _ hr
    obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr
    simp [hSM_succ, hA1_col0]
  · simp

private theorem orderedMinor_stageZero_initialRow {m : ℕ}
    (ℓ u : Fin m → R) (d₀ : R) (B : Matrix (Fin m) (Fin m) R)
    (b k : ℕ) (hb : b + (k + 1) ≤ m + 1) :
    orderedMinor (stageZeroStep ℓ u d₀ B) (blockFinset 0 (k + 1)) (blockFinset b (k + 1))
        (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ hb]) =
      stageZeroStep ℓ u d₀ B 0 ⟨b, by omega⟩ *
        orderedMinor B (blockFinset 0 k) (blockFinset b k)
          (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ (by omega)]) := by
  have hAT : (stageZeroStep ℓ u d₀ B).transpose = stageZeroStep u ℓ d₀ B.transpose := by
    simp only [stageZeroStep, Matrix.transpose_mul, Matrix.transpose_transpose,
      blockCons_transpose, Matrix.mul_assoc]
  have h := orderedMinor_stageZero_initialCol u ℓ d₀ B.transpose b k hb
  rw [← hAT, orderedMinor_transpose, orderedMinor_transpose] at h
  simpa [Matrix.transpose_apply] using h

end StageZeroCommRing

/-! ### 4. Loewner–Whitney characterization and parameter uniqueness -/

private theorem entry_pos_of_isTotallyPositive {R : Type*} [CommRing R] [LinearOrder R]
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) R}
    (hA : IsTotallyPositive A) (i : Fin m) (j : Fin n) : 0 < A i j := by
  have hpos := hA {i} {j} (by simp) (Finset.singleton_nonempty i)
  have heq : orderedMinor A {i} {j} (by simp) = A i j := by
    rw [orderedMinor_eq_det_of_strictMono A {i} {j} (by simp) (Finset.card_singleton i)
      (f := fun _ : Fin 1 => i) (fun _ => Finset.mem_singleton_self i)
      (fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _))
      (g := fun _ : Fin 1 => j) (fun _ => Finset.mem_singleton_self j)
      (fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)),
      Matrix.det_fin_one]
    rfl
  rwa [heq] at hpos

section FactorizationAndUniqueness

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem isTotallyPositive_toMatrix_of_isPositive {n : ℕ} (P : LoewnerWhitneyData n K)
    (hP : P.IsPositive) : IsTotallyPositive P.toMatrix := by
  induction n with
  | zero =>
    intro I _ _ hI
    rcases hI with ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    have htail : (lwTail P).IsPositive :=
      ⟨fun s t => hP.lower_pos s.succ _, fun s => hP.diag_pos s.succ,
        fun s t => hP.upper_pos s.succ _⟩
    have hB : IsTotallyPositive (lwTail P).toMatrix := ih (lwTail P) htail
    rw [lwData_toMatrix_succ P]
    set A := stageZeroStep (lwLower0 P) (lwUpper0 P) (P.diag 0) (lwTail P).toMatrix
    rcases stageZeroStep_firstCol_and_row (lwLower0 P) (lwUpper0 P) (P.diag 0)
      (lwTail P).toMatrix with ⟨hA00, hcol_rel, hrow_rel⟩
    -- First column and first row of `A` are strictly positive by induction from `A 0 0 = P.diag 0`.
    have hcol_pos : ∀ i : Fin (m + 1), 0 < A i 0 := fun i =>
      Fin.induction
        (by simpa only [A, hA00] using hP.diag_pos 0)
        (fun i' hi' => by
          simpa only [A, hcol_rel i', lwLower0] using mul_pos (hP.lower_pos 0 _) hi') i
    have hrow_pos : ∀ j : Fin (m + 1), 0 < A 0 j := fun j =>
      Fin.induction
        (by simpa only [A, hA00] using hP.diag_pos 0)
        (fun j' hj' => by
          simpa only [A, hrow_rel j', lwUpper0] using mul_pos (hP.upper_pos 0 _) hj') j
    -- Verify all initial-contiguous minors of `A` and conclude via Gasca–Peña.
    rw [isTotallyPositive_iff_initialContiguous]
    intro I J hIJ hIne hIc hJc hinit
    have hJne : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hIne)
    rcases exists_blockFinset_of_isContiguous hIne hIc with ⟨ha, hIeq⟩
    rcases exists_blockFinset_of_isContiguous hJne hJc with ⟨hb, hJeq⟩
    have hk1 : 1 ≤ I.card := Finset.card_pos.mpr hIne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : I.card ≠ 0)
    have ha' : (I.min' hIne).val + (k + 1) ≤ m + 1 := by omega
    have hb' : (J.min' hJne).val + (k + 1) ≤ m + 1 := by omega
    have hIeq' : I = blockFinset (I.min' hIne).val (k + 1) := by rwa [hk] at hIeq
    have hJeq' : J = blockFinset (J.min' hJne).val (k + 1) := by rwa [← hIJ, hk] at hJeq
    have hcore : ∀ (a₀ b₀ : ℕ) (ha₀ : a₀ + k ≤ m) (hb₀ : b₀ + k ≤ m),
        0 < orderedMinor (lwTail P).toMatrix (blockFinset a₀ k) (blockFinset b₀ k)
          (by rw [card_blockFinset _ _ ha₀, card_blockFinset _ _ hb₀]) := fun a₀ b₀ ha₀ hb₀ => by
      cases k with
      | zero =>
        rw [orderedMinor_blockFinset (ha := ha₀) (hb := hb₀), Matrix.det_isEmpty]
        exact zero_lt_one
      | succ k' =>
        exact hB _ _ _ (blockFinset_nonempty _ _ (by omega) (by omega))
    rcases hinit with hinitI | hinitJ
    · have ha0 : (I.min' hIne).val = 0 :=
        (isInitialFinset_blockFinset_iff _ _ ha' (by omega)).mp (hIeq' ▸ hinitI)
      rw [orderedMinor_congr A (ha0 ▸ hIeq') hJeq' hIJ
          (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ hb']),
        orderedMinor_stageZero_initialRow (hb := hb')]
      exact mul_pos (hrow_pos _) (hcore 0 _ (by omega) (by omega))
    · have hb0 : (J.min' hJne).val = 0 :=
        (isInitialFinset_blockFinset_iff _ _ hb' (by omega)).mp (hJeq' ▸ hinitJ)
      rw [orderedMinor_congr A hIeq' (hb0 ▸ hJeq') hIJ
          (by rw [card_blockFinset _ _ ha', card_blockFinset _ _ (by omega)]),
        orderedMinor_stageZero_initialCol (ha := ha')]
      exact mul_pos (hcol_pos _) (hcore _ 0 (by omega) (by omega))

/-- One stage of Neville elimination on an `(m + 1) × (m + 1)` totally positive matrix peels off
strictly positive outer shears and pivot `d₀`, leaving a totally positive `m × m` core `B`. -/
private theorem neville_stageZero_elim {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hA : IsTotallyPositive A) :
    ∃ (ℓ u : Fin m → K) (d₀ : K) (B : Matrix (Fin m) (Fin m) K),
      (∀ t, 0 < ℓ t) ∧ 0 < d₀ ∧ (∀ t, 0 < u t) ∧
      A = stageZeroStep ℓ u d₀ B ∧ IsTotallyPositive B := by
  have hEntryPos : ∀ i j : Fin (m + 1), 0 < A i j := entry_pos_of_isTotallyPositive hA
  let d₀ : K := A 0 0
  let ℓ : Fin m → K := fun t => A ⟨m - t.val, by omega⟩ 0 / A ⟨m - 1 - t.val, by omega⟩ 0
  let u : Fin m → K := fun t => A 0 ⟨m - t.val, by omega⟩ / A 0 ⟨m - 1 - t.val, by omega⟩
  have hd₀ : 0 < d₀ := hEntryPos 0 0
  have hℓ : ∀ t, 0 < ℓ t := fun t => div_pos (hEntryPos _ _) (hEntryPos _ _)
  have hu : ∀ t, 0 < u t := fun t => div_pos (hEntryPos _ _) (hEntryPos _ _)
  let M := lowerBidiagInv ℓ * A * (lowerBidiagInv u).transpose
  let B : Matrix (Fin m) (Fin m) K := M.submatrix Fin.succ Fin.succ
  -- `lowerBidiagInv ℓ` and `(lowerBidiagInv u)ᵀ` clear column `0` and row `0` outside `(0, 0)`.
  have hmul_col0 : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (v : Fin m → K)
      (i : Fin (m + 1)), (X * (lowerBidiagInv v).transpose) i 0 = X i 0 := fun X v i => by
    rw [← Matrix.transpose_apply (X * _), Matrix.transpose_mul, Matrix.transpose_transpose,
      lowerBidiagInv_mul_apply_zero, Matrix.transpose_apply]
  have hkill_col0 : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
      (hX : ∀ i : Fin (m + 1), X i 0 ≠ 0) (i : Fin m),
      (lowerBidiagInv (fun t : Fin m =>
        X ⟨m - t.val, by omega⟩ 0 / X ⟨m - 1 - t.val, by omega⟩ 0) * X) i.succ 0 = 0 := by
    intro X hX i
    rw [lowerBidiagInv_mul_apply_succ]
    have h1 : (⟨m - (m - 1 - i.val), by omega⟩ : Fin (m + 1)) = i.succ := Fin.ext (by fin_index)
    have h2 : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin (m + 1)) = i.castSucc :=
      Fin.ext (by fin_index)
    simp only [h1, h2]
    rw [div_mul_cancel₀ _ (hX i.castSucc), sub_self]
  have hMblock : M = blockCons d₀ B := by
    ext i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · dsimp only [M]
      rw [hmul_col0, lowerBidiagInv_mul_apply_zero]
      rfl
    · have hT : M.transpose = lowerBidiagInv u * A.transpose * (lowerBidiagInv ℓ).transpose := by
        simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.transpose_apply M j'.succ 0, hT, hmul_col0]
      exact hkill_col0 A.transpose (fun r => ne_of_gt (hEntryPos 0 r)) j'
    · dsimp only [M]
      rw [hmul_col0]
      exact hkill_col0 A (fun r => ne_of_gt (hEntryPos r 0)) i'
    · rfl
  have hA_eq : A = stageZeroStep ℓ u d₀ B := by
    have hUT : (lowerBidiagInv u).transpose * (stageZeroLower u).transpose = 1 := by
      rw [← Matrix.transpose_mul, stageZeroLower_mul_lowerBidiagInv, Matrix.transpose_one]
    simp only [stageZeroStep, ← hMblock, M, Matrix.mul_assoc, hUT, Matrix.mul_one]
    simp only [← Matrix.mul_assoc, stageZeroLower_mul_lowerBidiagInv, Matrix.one_mul]
  -- Initial-contiguous minors of `B` inherit positivity from those of `A`.
  have hB : IsTotallyPositive B := by
    rw [isTotallyPositive_iff_initialContiguous]
    intro I J hIJ hIne hIc hJc hinit
    obtain ⟨a, b, ha, hb, hrest⟩ :=
      exists_orderedMinor_blockFinset_of_isContiguous B hIJ hIne hIc hJc
    obtain ⟨_, hiI, hiJ, hEq⟩ := hrest
    rw [hEq]
    rcases hinit with hinitI | hinitJ
    · obtain rfl := hiI hinitI
      have hrel := orderedMinor_stageZero_initialRow ℓ u d₀ B b I.card (by omega)
      rw [← hA_eq] at hrel
      have hposA : 0 < orderedMinor A (blockFinset 0 (I.card + 1)) (blockFinset b (I.card + 1))
          (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ (by omega)]) :=
        hA _ _ _ (blockFinset_nonempty _ _ (by omega) (by omega))
      exact pos_of_mul_pos_right (hrel ▸ hposA) (le_of_lt (hEntryPos 0 _))
    · obtain rfl := hiJ hinitJ
      have hrel := orderedMinor_stageZero_initialCol ℓ u d₀ B a I.card (by omega)
      rw [← hA_eq] at hrel
      have hposA : 0 < orderedMinor A (blockFinset a (I.card + 1)) (blockFinset 0 (I.card + 1))
          (by rw [card_blockFinset _ _ (by omega), card_blockFinset _ _ (by omega)]) :=
        hA _ _ _ (blockFinset_nonempty _ _ (by omega) (by omega))
      exact pos_of_mul_pos_right (hrel ▸ hposA) (le_of_lt (hEntryPos _ 0))
  exact ⟨ℓ, u, d₀, B, hℓ, hd₀, hu, hA_eq, hB⟩

/-- **Loewner–Whitney bidiagonal factorization theorem:** a square matrix over an ordered field
is totally positive iff it is `P.toMatrix` for strictly positive `LoewnerWhitneyData`. -/
theorem isTotallyPositive_iff_loewnerWhitney {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    IsTotallyPositive A ↔ ∃ P : LoewnerWhitneyData n K, P.IsPositive ∧ P.toMatrix = A := by
  constructor
  · induction n with
    | zero =>
      intro _
      refine ⟨⟨fun s => Fin.elim0 s, Fin.elim0, fun s => Fin.elim0 s⟩,
        ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s⟩,
        Subsingleton.elim _ _⟩
    | succ m ih =>
      intro hA
      obtain ⟨ℓ, u, d₀, B, hrest⟩ := neville_stageZero_elim hA
      obtain ⟨hℓ, hd₀, hu, hA_eq, hB⟩ := hrest
      rcases ih B hB with ⟨PB, hPBpos, hPBeq⟩
      refine ⟨lwCons ℓ d₀ u PB, ?_, ?_⟩
      · refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
        · refine Fin.cases (motive := fun s => ∀ t, 0 < (lwCons ℓ d₀ u PB).lower s t)
            (fun t => hℓ _) (fun s' t => hPBpos.lower_pos s' _) s
        · refine Fin.cases hd₀ hPBpos.diag_pos s
        · refine Fin.cases (motive := fun s => ∀ t, 0 < (lwCons ℓ d₀ u PB).upper s t)
            (fun t => hu _) (fun s' t => hPBpos.upper_pos s' _) s
      · rw [lwData_toMatrix_succ, lwLower0_lwCons, lwUpper0_lwCons, lwTail_lwCons, hPBeq]
        exact hA_eq.symm
  · rintro ⟨P, hP, rfl⟩
    exact isTotallyPositive_toMatrix_of_isPositive P hP

/-- Uniqueness of strictly positive Loewner–Whitney bidiagonal factorization parameters. -/
theorem LoewnerWhitneyData.eq_of_toMatrix_eq {n : ℕ} {P₁ P₂ : LoewnerWhitneyData n K}
    (h₁ : P₁.IsPositive) (h₂ : P₂.IsPositive) (heq : P₁.toMatrix = P₂.toMatrix) :
    P₁ = P₂ := by
  induction n with
  | zero =>
    cases P₁
    cases P₂
    congr <;> funext s <;> exact Fin.elim0 s
  | succ m ih =>
    have hA : IsTotallyPositive P₁.toMatrix := isTotallyPositive_toMatrix_of_isPositive P₁ h₁
    have hEntryPos : ∀ i j : Fin (m + 1), 0 < P₁.toMatrix i j := entry_pos_of_isTotallyPositive hA
    rcases stageZeroStep_firstCol_and_row (lwLower0 P₁) (lwUpper0 P₁) (P₁.diag 0)
      (lwTail P₁).toMatrix with ⟨h1_00, h1_col, h1_row⟩
    rcases stageZeroStep_firstCol_and_row (lwLower0 P₂) (lwUpper0 P₂) (P₂.diag 0)
      (lwTail P₂).toMatrix with ⟨h2_00, h2_col, h2_row⟩
    rw [← lwData_toMatrix_succ P₁] at h1_00 h1_col h1_row
    rw [← lwData_toMatrix_succ P₂] at h2_00 h2_col h2_row
    -- Stage-zero pivot and outer multipliers are uniquely determined by column `0` and row `0`.
    have hdiag0 : P₁.diag 0 = P₂.diag 0 := h1_00.symm.trans (by rw [heq, h2_00])
    have hparam_eq : ∀ {f₁ f₂ : Fin m → K} {v : Fin (m + 1) → K},
        (∀ i : Fin m, 0 < v i.castSucc) →
        (∀ i : Fin m, v i.succ = f₁ ⟨m - 1 - i.val, by omega⟩ * v i.castSucc) →
        (∀ i : Fin m, v i.succ = f₂ ⟨m - 1 - i.val, by omega⟩ * v i.castSucc) →
        f₁ = f₂ := fun hv h1' h2' => funext fun t => by
      let i : Fin m := ⟨m - 1 - t.val, by omega⟩
      have hi : (⟨m - 1 - i.val, by omega⟩ : Fin m) = t := Fin.ext (by dsimp [i]; omega)
      exact mul_right_cancel₀ (ne_of_gt (hv i)) (hi ▸ (h1' i).symm.trans (h2' i))
    have hlower0 : lwLower0 P₁ = lwLower0 P₂ :=
      hparam_eq (v := fun i => P₁.toMatrix i 0) (fun i => hEntryPos i.castSucc 0)
        h1_col (fun i => by simpa [heq] using h2_col i)
    have hupper0 : lwUpper0 P₁ = lwUpper0 P₂ :=
      hparam_eq (v := fun j => P₁.toMatrix 0 j) (fun j => hEntryPos 0 j.castSucc)
        h1_row (fun j => by simpa [heq] using h2_row j)
    -- Cancel the matching outer shears to equate `(lwTail P₁).toMatrix` and `(lwTail P₂).toMatrix`.
    have htail_mat : (lwTail P₁).toMatrix = (lwTail P₂).toMatrix := by
      rw [lwData_toMatrix_succ P₁, lwData_toMatrix_succ P₂, hlower0, hupper0] at heq
      have hcancel := congrArg (fun X => lowerBidiagInv (lwLower0 P₂) * X *
        (lowerBidiagInv (lwUpper0 P₂)).transpose) heq
      have hUT : (stageZeroLower (lwUpper0 P₂)).transpose *
          (lowerBidiagInv (lwUpper0 P₂)).transpose = 1 := by
        rw [← Matrix.transpose_mul, lowerBidiagInv_mul_stageZeroLower, Matrix.transpose_one]
      simp only [stageZeroStep, Matrix.mul_assoc, hUT, Matrix.mul_one] at hcancel
      simp only [← Matrix.mul_assoc, lowerBidiagInv_mul_stageZeroLower, Matrix.one_mul] at hcancel
      ext i j
      simpa [blockCons_succ_succ] using congrFun (congrFun hcancel i.succ) j.succ
    have htail_eq : lwTail P₁ = lwTail P₂ :=
      ih ⟨fun s t => h₁.lower_pos s.succ _, fun s => h₁.diag_pos s.succ,
          fun s t => h₁.upper_pos s.succ _⟩
        ⟨fun s t => h₂.lower_pos s.succ _, fun s => h₂.diag_pos s.succ,
          fun s t => h₂.upper_pos s.succ _⟩
        htail_mat
    have hcons_eq : ∀ P : LoewnerWhitneyData (m + 1) K,
        lwCons (lwLower0 P) (P.diag 0) (lwUpper0 P) (lwTail P) = P := by
      rintro ⟨l, d, u⟩
      dsimp only [lwCons, lwLower0, lwUpper0, lwTail]
      congr 1
      · funext s
        refine Fin.cases (motive := fun s => _ = l s) ?_ (fun _ => ?_) s <;>
          exact funext fun _ => rfl
      · exact funext fun s => Fin.cases rfl (fun _ => rfl) s
      · funext s
        refine Fin.cases (motive := fun s => _ = u s) ?_ (fun _ => ?_) s <;>
          exact funext fun _ => rfl
    rw [← hcons_eq P₁, ← hcons_eq P₂, hlower0, hdiag0, hupper0, htail_eq]

end FactorizationAndUniqueness

end Cslib.LinearAlgebra.TotalPositivity
