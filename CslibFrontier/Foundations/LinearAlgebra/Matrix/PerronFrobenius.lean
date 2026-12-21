/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebrasBrauerGroupAndFrobeniusDivAlg
import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.RealClosedPolynomialCalculus
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Charpoly.TraceExponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GershgorinAndMMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegMulVec
import Mathlib.Tactic.Linarith

/-!
# Algebraic Perron–Frobenius Theory over Real-Closed Ordered Fields

This module proves the Perron–Frobenius theory of irreducible (`Matrix.IsIrreducible` from
`Mathlib.LinearAlgebra.Matrix.Irreducible.Defs`) and general nonnegative matrices over any
real-closed ordered field `R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]
[IsRealClosed R]`), with complexified spectral bounds stated over `QuadraticAlgebra R (-1) 0`
(which is a field via `Cslib.Algebra.BrauerAndCentralSimple.instFactNotSqNegOne`); the
`perronFrobeniusRoot` interface theorems and `perron_frobenius_irreducible_nonneg_eigenvalue_eq`
hold without `[IsRealClosed R]` over any linearly ordered field.

The development is completely algebraic and topology-free (`0 Real`, `0 Complex`, `0 Topology`):
it defines the algebraic Perron root `perronFrobeniusRoot` as the maximum root in `R` of all
nonempty principal characteristic polynomials, establishes resolvent positivity via the
Fiedler–Pták `M`-matrix theorem (`Cslib.LinearAlgebra.GershgorinAndMMatrix`), proves algebraic
simplicity via Jacobi's formula (`Matrix.derivative_det_adjugate`), and deduces the general
nonnegative Perron root theorem (including spectral dominance for all nonnegative matrices,
reducible or irreducible) by strong induction along block-triangular partitions.

## Main definitions

- `Cslib.LinearAlgebra.PerronFrobenius.perronFrobeniusRoot`: algebraic Perron–Frobenius root
  `ρ(A)` (the sole `noncomputable` definition in this module), with interface theorems
  `perronFrobeniusRoot_fin_one`, `perronFrobeniusRoot_transpose`, and
  `perronFrobeniusRoot_eq_max_of_block_zero`.

## Main results

- `Cslib.LinearAlgebra.PerronFrobenius.perronFrobeniusRoot_fin_one`,
  `Cslib.LinearAlgebra.PerronFrobenius.perronFrobeniusRoot_transpose`,
  `Cslib.LinearAlgebra.PerronFrobenius.perronFrobeniusRoot_eq_max_of_block_zero`: `1 × 1`
  evaluation, transpose invariance, and block-triangular maximum identity for `perronFrobeniusRoot`.
- `Cslib.LinearAlgebra.PerronFrobenius.perron_frobenius_irreducible_root_and_resolvent`:
  `ρ(A)` is a strictly positive eigenvalue of any irreducible matrix `A` (`1 ≤ n`), with entrywise
  strictly positive resolvent `(s • 1 - A)⁻¹` for every `s > ρ(A)`.
- `Cslib.LinearAlgebra.PerronFrobenius.perron_frobenius_irreducible_eigenvector_existsUnique`:
  existence and uniqueness (`∃!`) of the normalized strictly positive right eigenvector.
- `Cslib.LinearAlgebra.PerronFrobenius.perron_frobenius_irreducible_nonneg_eigenvalue_eq`:
  `ρ(A)` is the unique eigenvalue admitting a nonzero nonnegative eigenvector.
- `Cslib.LinearAlgebra.PerronFrobenius.perron_frobenius_irreducible_simple`:
  `0 < A.charpoly.derivative.eval ρ(A)`, `¬ ((X - C ρ(A)) ^ 2 ∣ A.charpoly)`, and
  1-dimensional eigenspace.
- `Cslib.LinearAlgebra.PerronFrobenius.perron_frobenius_collatz_wielandt`:
  Collatz–Wielandt min–max bounds and equality characterizations.
- `Cslib.LinearAlgebra.PerronFrobenius.perron_frobenius_pos_spectral_gap`:
  Perron's strict spectral gap for entrywise strictly positive matrices.
- `Cslib.LinearAlgebra.PerronFrobenius.perron_frobenius_strict_mono`:
  Frobenius strict monotonicity `0 ≤ B ≤ A`, `B ≠ A` → `ρ(B) < ρ(A)` for irreducible `A`.
- `Cslib.LinearAlgebra.PerronFrobenius.nonneg_perron_root_spec`:
  general nonnegative Perron root theorem (`0 ≤ ρ(A)`, root of `A.charpoly`, nonzero nonnegative
  right eigenvector, and complexified spectral dominance `norm μ ≤ ρ(A) ^ 2`).

## References

Historical credits below record standard bibliographic metadata; exact section/theorem locators
for Perron (1907), Frobenius (1912), Collatz (1942), and Wielandt (1950) were not directly
verified against primary PDFs.

- O. Perron, "Zur Theorie der Matrices", Math. Ann. 64 (1907), 248–263.
- G. Frobenius, "Über Matrizen aus nicht negativen Elementen", Sitzungsber. Königl. Preuss.
  Akad. Wiss. (1912), 456–477.
- L. Collatz, "Einschließungssatz für die charakteristischen Zahlen von Matrizen", Math. Z. 48
  (1942), 221–226.
- H. Wielandt, "Unzerlegbare, nicht negative Matrizen", Math. Z. 52 (1950), 642–648.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (2006) (Def. 1.6, p. 18,
  via Mathlib's `Matrix.IsIrreducible`).
-/

public section

namespace Cslib.LinearAlgebra.PerronFrobenius

open scoped BigOperators Matrix
open Cslib.LinearAlgebra.GershgorinAndMMatrix

universe u

/-! ### 1. Definitions and principal-minor machinery -/

private noncomputable abbrev matPrincipalCharpoly {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) : Polynomial R :=
  (A.submatrix (fun i : S => i.val) (fun j : S => j.val)).charpoly

private noncomputable def principalMinorRootFinset {R : Type u} [Field R] [DecidableEq R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Finset R :=
  ((Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty).biUnion fun S =>
    (matPrincipalCharpoly A S).roots.toFinset

private theorem smul_one_sub_offDiag_nonpos {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (s : R) (i j : Fin n) (hij : i ≠ j) :
    (s • (1 : Matrix (Fin n) (Fin n) R) - A) i j ≤ 0 := by
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
    mul_zero, zero_sub, neg_nonpos] using hA i j

private theorem ne_zero_of_pos_at {R : Type u} [Field R] [LinearOrder R] {n : ℕ}
    {v : Fin n → R} {i : Fin n} (h : 0 < v i) : v ≠ 0 :=
  fun h0 => h.ne' (congrFun h0 i)

private theorem exists_pos_of_nonneg_ne_zero {R : Type u} [Ring R] [LinearOrder R]
    {α : Type*} {v : α → R} (hv : ∀ i, 0 ≤ v i) (hne : v ≠ 0) : ∃ i, 0 < v i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨i, lt_of_le_of_ne (hv i) (Ne.symm hi)⟩

private theorem mulVec_pos_of_entry_pos {R : Type u} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {M : Matrix (Fin n) (Fin n) R} {v : Fin n → R}
    (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ j, 0 ≤ v j) {i j : Fin n} (hMij : 0 < M i j)
    (hvj : 0 < v j) : 0 < (M *ᵥ v) i :=
  (mul_pos hMij hvj).trans_le
    (Finset.single_le_sum (fun r _ => mul_nonneg (hM i r) (hv r)) (Finset.mem_univ j))

private theorem pow_mulVec_of_mulVec_eq_smul {R : Type u} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {u : Fin n → R} {ρ : R} (heig : A *ᵥ u = ρ • u) :
    ∀ k : ℕ, (A ^ k) *ᵥ u = ρ ^ k • u
  | 0 => by simp only [pow_zero, Matrix.one_mulVec, one_smul]
  | k + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_mulVec_of_mulVec_eq_smul heig k,
      Matrix.mulVec_smul, heig, smul_smul, ← pow_succ]

private theorem charpoly_submatrix_equiv {R : Type u} [CommRing R] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).charpoly = M.charpoly :=
  Matrix.charpoly_reindex e.symm M

private theorem eval_charpoly_eq_det {R : Type u} [CommRing R] {α : Type*} [Fintype α]
    [DecidableEq α] (A : Matrix α α R) (t : R) :
    A.charpoly.eval t = (t • (1 : Matrix α α R) - A).det := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]

private theorem mulVec_adjugate_col_of_eval_charpoly_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {ρ : R} (hρ : A.charpoly.eval ρ = 0) (i₀ : Fin n) :
    A *ᵥ (fun i => (Matrix.adjugate (ρ • 1 - A)) i i₀) =
      ρ • (fun i => (Matrix.adjugate (ρ • 1 - A)) i i₀) := by
  have hmul : (ρ • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ
      (fun i => (Matrix.adjugate (ρ • 1 - A)) i i₀) = 0 := funext fun i => by
    have h := congrFun (congrFun (Matrix.mul_adjugate (ρ • 1 - A)) i) i₀
    rwa [← eval_charpoly_eq_det, hρ, zero_smul, Matrix.zero_apply] at h
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
  exact (sub_eq_zero.mp hmul).symm

private theorem eval_matPrincipalCharpoly {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (t : R) :
    (matPrincipalCharpoly A S).eval t =
      ((t • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix
        (fun i : S => i.val) (fun j : S => j.val)).det := by
  rw [matPrincipalCharpoly, eval_charpoly_eq_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply,
      Subtype.ext_iff])

private theorem matPrincipalCharpoly_univ {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    matPrincipalCharpoly A Finset.univ = A.charpoly :=
  charpoly_submatrix_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) A

private theorem matPrincipalCharpoly_singleton {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    matPrincipalCharpoly A {i} = Polynomial.X - Polynomial.C (A i i) := by
  let _ : Unique ({i} : Finset (Fin n)) :=
    ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.mp x.property)⟩
  simp only [matPrincipalCharpoly, Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, RingHom.mapMatrix_apply,
    Matrix.map_apply, Matrix.submatrix_apply]
  rfl

private theorem matPrincipalCharpoly_empty_eval {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (t : R) :
    (matPrincipalCharpoly A ∅).eval t = 1 :=
  eval_matPrincipalCharpoly A ∅ t ▸ Matrix.det_isEmpty

private theorem sum_equiv_finset {R : Type u} [AddCommMonoid R] {n : ℕ}
    {S : Finset (Fin n)} (e : Fin S.card ≃ S) (f : Fin n → R) :
    ∑ j : Fin S.card, f (e j).val = ∑ j ∈ S, f j :=
  (Equiv.sum_comp e fun j : S => f j.val).trans (Finset.sum_coe_sort S f)

private theorem matPrincipalCharpoly_submatrix_image {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (T : Finset (Fin n)) (e : Fin T.card ≃ T)
    (U : Finset (Fin T.card)) :
    matPrincipalCharpoly (A.submatrix (fun i => (e i).val) (fun j => (e j).val)) U =
      matPrincipalCharpoly A (U.image fun i => (e i).val) := by
  let f : Fin T.card → Fin n := fun i => (e i).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let g : U ≃ U.image f :=
    { toFun := fun x => ⟨f x.val, Finset.mem_image_of_mem f x.property⟩
      invFun := fun y =>
        ⟨Classical.choose (Finset.mem_image.mp y.property),
          (Classical.choose_spec (Finset.mem_image.mp y.property)).1⟩
      left_inv := fun x => Subtype.ext (hf (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem f x.property))).2)
      right_inv := fun y =>
        Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.property)).2 }
  exact charpoly_submatrix_equiv g (A.submatrix (fun i : U.image f => i.val) (fun j => j.val))

private theorem adjugate_diag_eq_erase_det {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (Matrix.adjugate M) i i =
      (M.submatrix (fun a : Finset.univ.erase i => a.val)
        (fun b : Finset.univ.erase i => b.val)).det := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul]
    let e : Fin m ≃ (Finset.univ.erase i : Finset (Fin (m + 1))) :=
      Equiv.ofBijective
        (fun a => ⟨i.succAbove a, Finset.mem_erase.mpr ⟨Fin.succAbove_ne i a, Finset.mem_univ _⟩⟩)
        ⟨fun _ _ h => Fin.succAbove_right_injective (Subtype.mk.inj h),
         fun ⟨_, hx⟩ => (Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hx)).elim
           fun a ha => ⟨a, Subtype.ext ha⟩⟩
    exact Matrix.det_submatrix_equiv_self e
      (M.submatrix (fun a : Finset.univ.erase i => a.val) (fun b => b.val))

private theorem charpoly_derivative_eq_sum_principal {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.charpoly.derivative = ∑ i : Fin n, matPrincipalCharpoly A (Finset.univ.erase i) := by
  have hmap : (Matrix.charmatrix A).map Polynomial.derivative = 1 := Matrix.ext fun a b => by
    simp only [Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Matrix.charpoly, Matrix.derivative_det_adjugate, hmap, Matrix.mul_one, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, adjugate_diag_eq_erase_det]
  exact congrArg Matrix.det (Matrix.ext fun a b => by
    simp only [Matrix.submatrix_apply, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Subtype.ext_iff])

private theorem mem_principalMinorRootFinset {R : Type u} [Field R] [DecidableEq R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} {r : R} :
    r ∈ principalMinorRootFinset A ↔
      ∃ S : Finset (Fin n), S.Nonempty ∧ (matPrincipalCharpoly A S).eval r = 0 := by
  simp only [principalMinorRootFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def]

private theorem diag_mem_principalMinorRootFinset {R : Type u} [Field R] [DecidableEq R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    A i i ∈ principalMinorRootFinset A :=
  mem_principalMinorRootFinset.mpr ⟨{i}, Finset.singleton_nonempty i, by
    simp only [matPrincipalCharpoly_singleton, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self]⟩

private theorem principalMinorRootFinset_nonempty {R : Type u} [Field R] [DecidableEq R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (principalMinorRootFinset A).Nonempty :=
  ⟨A ⟨0, hn⟩ ⟨0, hn⟩, diag_mem_principalMinorRootFinset A ⟨0, hn⟩⟩

/-- Algebraic Perron–Frobenius root `ρ(A) := max` root in `R` of all nonempty principal
characteristic polynomials `det(t • 1 - A_S)`. -/
noncomputable def perronFrobeniusRoot {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) : R :=
  (principalMinorRootFinset A).max' (principalMinorRootFinset_nonempty hn A)

private theorem exists_principalMinor_eval_eq_zero_at_rho {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    ∃ S : Finset (Fin n), S.Nonempty ∧
      (matPrincipalCharpoly A S).eval (perronFrobeniusRoot hn A) = 0 :=
  mem_principalMinorRootFinset.mp (Finset.max'_mem _ (principalMinorRootFinset_nonempty hn A))

private theorem diag_le_perronFrobeniusRoot {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    A i i ≤ perronFrobeniusRoot hn A :=
  Finset.le_max' (principalMinorRootFinset A) (A i i) (diag_mem_principalMinorRootFinset A i)

private theorem perronFrobeniusRoot_nonneg {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    0 ≤ perronFrobeniusRoot hn A :=
  le_trans (hA ⟨0, hn⟩ ⟨0, hn⟩) (diag_le_perronFrobeniusRoot hn A ⟨0, hn⟩)

private theorem root_le_perronFrobeniusRoot {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R)
    {S : Finset (Fin n)} (hSne : S.Nonempty) {r : R}
    (hr : (matPrincipalCharpoly A S).eval r = 0) :
    r ≤ perronFrobeniusRoot hn A :=
  Finset.le_max' _ r (mem_principalMinorRootFinset.mpr ⟨S, hSne, hr⟩)

private theorem mem_principalMinorRootFinset_submatrix {R : Type u} [Field R] [DecidableEq R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (V : Finset (Fin n)) (eV : Fin V.card ≃ V) (r : R) :
    r ∈ principalMinorRootFinset (A.submatrix (fun i => (eV i).val) (fun j => (eV j).val)) ↔
      ∃ W : Finset (Fin n), W.Nonempty ∧ W ⊆ V ∧ (matPrincipalCharpoly A W).eval r = 0 := by
  rw [mem_principalMinorRootFinset]
  refine ⟨fun ⟨U, hUne, hr⟩ => ⟨U.image fun a => (eV a).val, hUne.image _,
      fun _ hx => (Finset.mem_image.mp hx).elim fun a ⟨_, h⟩ => h ▸ (eV a).property,
      matPrincipalCharpoly_submatrix_image A V eV U ▸ hr⟩,
    fun ⟨W, ⟨x, hx⟩, hWV, hr⟩ => ?_⟩
  let U : Finset (Fin V.card) := Finset.univ.filter fun a => (eV a).val ∈ W
  have himg : U.image (fun a => (eV a).val) = W := Finset.ext fun y => by
    simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ha, h⟩ => h ▸ ha, fun hy =>
      ⟨eV.symm ⟨y, hWV hy⟩, by simp [hy], by simp⟩⟩
  exact ⟨U, ⟨eV.symm ⟨x, hWV hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx⟩⟩,
    (matPrincipalCharpoly_submatrix_image A V eV U).symm ▸ himg.symm ▸ hr⟩

/-- On a `1 × 1` matrix, `perronFrobeniusRoot` equals its unique entry `A 0 0`. -/
theorem perronFrobeniusRoot_fin_one {R : Type u} [Field R] [LinearOrder R]
    (A : Matrix (Fin 1) (Fin 1) R) :
    perronFrobeniusRoot le_rfl A = A 0 0 := by
  refine le_antisymm ?_ (diag_le_perronFrobeniusRoot le_rfl A 0)
  obtain ⟨S, ⟨x, hx⟩, hevS⟩ := exists_principalMinor_eval_eq_zero_at_rho le_rfl A
  have hS0 : S = {0} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Subsingleton.elim x 0 ▸ hx, fun y _ => Subsingleton.elim y 0⟩
  rw [hS0, matPrincipalCharpoly_singleton, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hevS
  exact hevS.le

/-! ### 2. Resolvent positivity and adjugate nonnegativity at `ρ(A)` -/

private theorem principalMinor_eval_pos_of_gt_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    {S : Finset (Fin n)} (hSne : S.Nonempty) {s : R} (hs : perronFrobeniusRoot hn A < s) :
    0 < (matPrincipalCharpoly A S).eval s := by
  let B : R := ∑ i : Fin n, ∑ j : Fin n, A i j
  let T : R := max s (B + 1) + 1
  have hT_pos : 0 < (matPrincipalCharpoly A S).eval T := by
    rw [eval_matPrincipalCharpoly]
    have hZ := smul_one_sub_offDiag_nonpos hA T
    refine fiedler_ptak_mMatrix_principal_det_pos hZ
      ((fiedler_ptak_mMatrix_sylvester_iff hZ).mp ⟨fun _ => 1, fun _ => zero_lt_one, fun i => ?_⟩) S
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct]
    linarith [le_max_right s (B + 1),
      Finset.single_le_sum (f := fun a : Fin n => ∑ j : Fin n, A a j)
        (fun a _ => Finset.sum_nonneg fun b _ => hA a b) (Finset.mem_univ i)]
  by_contra hle
  obtain ⟨r, hsr, _, hfr⟩ :=
    (Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isRealClosed_polynomial_ivt_and_rolle
      (matPrincipalCharpoly A S)).1 s T (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)).le
      (le_of_not_gt hle) hT_pos.le
  linarith [root_le_perronFrobeniusRoot hn A hSne hfr]

private theorem resolvent_nonneg_of_gt_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    {s : R} (hs : perronFrobeniusRoot hn A < s) :
    IsUnit (s • (1 : Matrix (Fin n) (Fin n) R) - A) ∧
      ∀ i j : Fin n, 0 ≤ (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ i j := by
  have hZ := smul_one_sub_offDiag_nonpos hA s
  refine (fiedler_ptak_mMatrix_inv_nonneg_iff hZ).mpr
    ((fiedler_ptak_mMatrix_sylvester_iff hZ).mpr fun k => ?_)
  rw [sylvesterLeadingMinor_eq_subtype_det, ← eval_matPrincipalCharpoly]
  exact principalMinor_eval_pos_of_gt_rho hn hA ⟨k, Finset.mem_Iic.mpr le_rfl⟩ hs

private theorem poly_eval_nonneg_of_forall_gt {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (p : Polynomial R) (ρ : R)
    (h : ∀ s : R, ρ < s → 0 ≤ p.eval s) :
    0 ≤ p.eval ρ := by
  by_contra hneg
  push Not at hneg
  let Rgt := p.roots.toFinset.filter (ρ < ·)
  let s : R := if hne : Rgt.Nonempty then (ρ + Rgt.min' hne) / 2 else ρ + 1
  have hρs : ρ < s := by
    dsimp only [s]
    split_ifs with hne
    · linarith [(Finset.mem_filter.mp (Finset.min'_mem Rgt hne)).2]
    · linarith
  obtain ⟨r, hρr, hrs, hr0⟩ :=
    (Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isRealClosed_polynomial_ivt_and_rolle p).1
      ρ s hρs.le hneg.le (h s hρs)
  have hrmem : r ∈ Rgt := Finset.mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots fun h0 => hneg.ne (by simp [h0])).mpr hr0),
      lt_of_le_of_ne hρr fun heq => hneg.ne (heq ▸ hr0)⟩
  simp only [s, show Rgt.Nonempty from ⟨r, hrmem⟩, ↓reduceDIte] at hrs
  linarith [Finset.min'_le Rgt r hrmem, (Finset.mem_filter.mp (Finset.min'_mem Rgt ⟨r, hrmem⟩)).2]

private theorem adjugate_nonneg_at_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    ∀ i j : Fin n, 0 ≤ (Matrix.adjugate (perronFrobeniusRoot hn A •
      (1 : Matrix (Fin n) (Fin n) R) - A)) i j := fun i j => by
  have hpeval : ∀ s : R, ((Matrix.adjugate (Matrix.charmatrix A)) i j).eval s =
      (Matrix.adjugate (s • (1 : Matrix (Fin n) (Fin n) R) - A)) i j := fun s => by
    have hmap : (Matrix.charmatrix A).map (Polynomial.eval s) = s • 1 - A :=
      Matrix.ext fun a b => by
        simp only [Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_C]
        split_ifs <;> simp
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom, hmap] using
      congrFun (congrFun
        (RingHom.map_adjugate (Polynomial.evalRingHom s) (Matrix.charmatrix A)) i) j
  rw [← hpeval]
  refine poly_eval_nonneg_of_forall_gt _ (perronFrobeniusRoot hn A) fun s hs => ?_
  rw [hpeval]
  have hinv := (resolvent_nonneg_of_gt_rho hn hA hs).2 i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul] at hinv
  exact nonneg_of_mul_nonneg_right hinv (inv_pos.mpr (by
    simpa only [matPrincipalCharpoly_univ, eval_charpoly_eq_det] using
      principalMinor_eval_pos_of_gt_rho hn hA ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hs))

/-! ### 3. Walks, irreducibility, and minimal zero principal minors -/

private theorem irreducible_nonneg_eigenvector_pos {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : Matrix.IsIrreducible A) {u : Fin n → R} {mu : R} (hu : ∀ i : Fin n, 0 ≤ u i)
    {i₀ : Fin n} (hi₀ : 0 < u i₀) (heig : A *ᵥ u = mu • u) :
    ∀ i : Fin n, 0 < u i := by
  have hmu_nn : 0 ≤ mu := nonneg_of_mul_nonneg_left
    (by simpa only [heig, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using
      Cslib.ForMathlib.Matrix.mulVec_nonneg hA.nonneg hu i₀) hi₀
  intro i
  obtain ⟨k, _, hkpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i i₀
  have hpos := mulVec_pos_of_entry_pos (Matrix.pow_apply_nonneg hA.nonneg k) hu hkpos hi₀
  rw [pow_mulVec_of_mulVec_eq_smul heig k, Pi.smul_apply, smul_eq_mul] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg hmu_nn k)

private theorem irreducible_no_strict_subeigenvector {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    {u : Fin n → R} (hu_nn : ∀ i : Fin n, 0 ≤ u i) (hu_ne : u ≠ 0)
    (hsub : ∀ i : Fin n, perronFrobeniusRoot hn A * u i ≤ (A *ᵥ u) i) :
    A *ᵥ u = perronFrobeniusRoot hn A • u := by
  let ρ := perronFrobeniusRoot hn A
  by_contra hne
  let K : Finset ℕ := (Finset.univ : Finset (Fin n × Fin n)).image fun p =>
    Classical.choose ((Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA p.1 p.2)
  let P : Matrix (Fin n) (Fin n) R := ∑ k ∈ K, A ^ k
  have hP_pos : ∀ i j : Fin n, 0 < P i j := fun i j =>
    (Classical.choose_spec
      ((Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i j)).2.trans_le
      ((Finset.single_le_sum (fun m _ => Matrix.pow_apply_nonneg hA.nonneg m i j)
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))).trans_eq
        (Matrix.sum_apply i j K (A ^ ·)).symm)
  have hP_pos_vec : ∀ {z : Fin n → R}, (∀ i, 0 ≤ z i) → z ≠ 0 → ∀ i : Fin n, 0 < (P *ᵥ z) i :=
    fun hznn hzne i => (exists_pos_of_nonneg_ne_zero hznn hzne).elim fun j hj =>
      mulVec_pos_of_entry_pos (fun a b => (hP_pos a b).le) hznn (hP_pos i j) hj
  have hAP_comm : A * P = P * A := by
    simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (pow_mul_comm' A k).symm
  let y : Fin n → R := P *ᵥ u
  have hy_pos : ∀ i : Fin n, 0 < y i := hP_pos_vec hu_nn hu_ne
  obtain ⟨i₀, _, hi₀min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin n => (A *ᵥ y) i / y i)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let s : R := (A *ᵥ y) i₀ / y i₀
  have hρs : ρ < s := (lt_div_iff₀ (hy_pos i₀)).mpr (sub_pos.mp (by
    have hdiff : A *ᵥ y - ρ • y = P *ᵥ (A *ᵥ u - ρ • u) := by
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAP_comm]
    exact lt_of_lt_of_eq (hP_pos_vec (z := A *ᵥ u - ρ • u) (fun j => sub_nonneg.mpr (hsub j))
      (fun h0 => hne (sub_eq_zero.mp h0)) i₀) (congrFun hdiff i₀).symm))
  obtain ⟨hunit, hinv_nn⟩ := resolvent_nonneg_of_gt_rho hn hA.nonneg hρs
  have hsy_neg : ∀ i : Fin n, ((s • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ y) i ≤ 0 := fun i => by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact sub_nonpos.mpr ((le_div_iff₀ (hy_pos i)).mp (hi₀min i (Finset.mem_univ i)))
  have hrec : (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ *ᵥ ((s • 1 - A) *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  exact (hy_pos ⟨0, hn⟩).not_ge ((congrFun hrec ⟨0, hn⟩).symm.trans_le
    (Finset.sum_nonpos (s := Finset.univ) fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hinv_nn ⟨0, hn⟩ j) (hsy_neg j)))

private theorem exists_nonneg_subeigenvector_on_zero_minor {R : Type u} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    {S : Finset (Fin n)} (hSne : S.Nonempty)
    (hS0 : (matPrincipalCharpoly A S).eval (perronFrobeniusRoot hn A) = 0) :
    ∃ (u : Fin n → R) (i₀ : Fin n),
      i₀ ∈ S ∧ 0 < u i₀ ∧ (∀ i : Fin n, 0 ≤ u i) ∧ (∀ i : Fin n, i ∉ S → u i = 0) ∧
      ∀ i : Fin n, perronFrobeniusRoot hn A * u i ≤ (A *ᵥ u) i := by
  let ρ := perronFrobeniusRoot hn A
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image
    (S.powerset.filter fun T => T.Nonempty ∧ (matPrincipalCharpoly A T).eval ρ = 0) Finset.card
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hSne, hS0⟩⟩
  obtain ⟨hTS_mem, hTne, hT0⟩ := Finset.mem_filter.mp hTmem
  have hTS : T ⊆ S := Finset.mem_powerset.mp hTS_mem
  have hTcard_pos : 1 ≤ T.card := Finset.card_pos.mpr hTne
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let AT : Matrix (Fin T.card) (Fin T.card) R :=
    A.submatrix (fun i => (e i).val) (fun j => (e j).val)
  have hρT_eq : perronFrobeniusRoot hTcard_pos AT = ρ := le_antisymm
    (((mem_principalMinorRootFinset_submatrix A T e _).mp
        (Finset.max'_mem _ (principalMinorRootFinset_nonempty hTcard_pos AT))).elim
      fun _ ⟨hWne, _, hW⟩ => root_le_perronFrobeniusRoot hn A hWne hW)
    (Finset.le_max' _ ρ
      ((mem_principalMinorRootFinset_submatrix A T e ρ).mpr ⟨T, hTne, subset_rfl, hT0⟩))
  let MT : Matrix (Fin T.card) (Fin T.card) R := ρ • 1 - AT
  have hadj_nn : ∀ i j : Fin T.card, 0 ≤ (Matrix.adjugate MT) i j := by
    simpa only [MT, hρT_eq] using
      adjugate_nonneg_at_rho hTcard_pos (A := AT) fun i j => hA (e i).val (e j).val
  let i₀ : Fin T.card := ⟨0, hTcard_pos⟩
  have hdiag_pos : 0 < (Matrix.adjugate MT) i₀ i₀ := by
    rw [adjugate_diag_eq_erase_det, ← eval_matPrincipalCharpoly AT,
      matPrincipalCharpoly_submatrix_image A T e]
    let T' := (Finset.univ.erase i₀).image fun a => (e a).val
    change 0 < (matPrincipalCharpoly A T').eval ρ
    rcases T'.eq_empty_or_nonempty with hemp | hT'ne
    · exact hemp.symm ▸ (matPrincipalCharpoly_empty_eval A ρ).symm ▸ zero_lt_one
    · refine lt_of_le_of_ne (poly_eval_nonneg_of_forall_gt _ ρ fun s hs =>
        (principalMinor_eval_pos_of_gt_rho hn hA hT'ne hs).le) fun h0 =>
        (Finset.card_image_le.trans_lt (by
          simpa only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] using
            Nat.sub_lt hTcard_pos Nat.zero_lt_one)).not_ge
          (hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun _ hx =>
            (Finset.mem_image.mp hx).elim fun a ⟨_, h⟩ => h ▸ hTS (e a).property, hT'ne, h0.symm⟩))
  let uT : Fin T.card → R := fun a => (Matrix.adjugate MT) a i₀
  have hAT_uT : AT *ᵥ uT = ρ • uT := mulVec_adjugate_col_of_eval_charpoly_eq_zero
    ((charpoly_submatrix_equiv e
      (A.submatrix (fun i : T => i.val) (fun j : T => j.val))).symm ▸ hT0) i₀
  let u : Fin n → R := fun i => if hi : i ∈ T then uT (e.symm ⟨i, hi⟩) else 0
  have hu_e : ∀ j : Fin T.card, u (e j).val = uT j := fun j => by
    simp only [u, (e j).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hu_nn : ∀ i : Fin n, 0 ≤ u i := fun i =>
    if hi : i ∈ T then by simpa only [u, hi, ↓reduceDIte] using hadj_nn (e.symm ⟨i, hi⟩) i₀
    else by simp only [u, hi, ↓reduceDIte, le_rfl]
  refine ⟨u, (e i₀).val, hTS (e i₀).property, hu_e i₀ ▸ hdiag_pos, hu_nn,
    fun i hi => by simp only [u, mt (@hTS i) hi, ↓reduceDIte], fun i => ?_⟩
  by_cases hi : i ∈ T
  · have hsum : ρ * u i = ∑ j ∈ T, A i j * u j := by
      rw [← sum_equiv_finset e fun j => A i j * u j]
      simp_rw [hu_e]
      simpa only [AT, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
        Pi.smul_apply, smul_eq_mul, u, hi, ↓reduceDIte] using
        (congrFun hAT_uT (e.symm ⟨i, hi⟩)).symm
    exact hsum.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      fun j _ _ => mul_nonneg (hA i j) (hu_nn j))
  · simp only [u, hi, ↓reduceDIte, mul_zero]
    exact Cslib.ForMathlib.Matrix.mulVec_nonneg hA hu_nn i

private theorem irreducible_proper_principalMinor_pos_at_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    {S : Finset (Fin n)} (hSne : S.Nonempty) (hSprop : S ≠ Finset.univ) :
    0 < (matPrincipalCharpoly A S).eval (perronFrobeniusRoot hn A) := by
  let ρ := perronFrobeniusRoot hn A
  refine lt_of_le_of_ne (poly_eval_nonneg_of_forall_gt _ ρ fun s hs =>
    (principalMinor_eval_pos_of_gt_rho hn hA.nonneg hSne hs).le) fun h0 => ?_
  obtain ⟨u, i₀, _, hu_i0, hu_nn, hu_supp, hsub⟩ :=
    exists_nonneg_subeigenvector_on_zero_minor hn hA.nonneg hSne h0.symm
  have hAu := irreducible_no_strict_subeigenvector hn hA hu_nn (ne_zero_of_pos_at hu_i0) hsub
  have ⟨j₀, hj₀⟩ : ∃ j : Fin n, j ∉ S := by
    by_contra hall
    push Not at hall
    exact hSprop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨k, _, hkpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA j₀ i₀
  have hpos := mulVec_pos_of_entry_pos (Matrix.pow_apply_nonneg hA.nonneg k) hu_nn hkpos hu_i0
  rw [pow_mulVec_of_mulVec_eq_smul hAu k, Pi.smul_apply, smul_eq_mul, hu_supp j₀ hj₀,
    mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### 4. Core irreducible Perron–Frobenius theorems -/

private theorem irreducible_charpoly_eval_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    A.charpoly.eval (perronFrobeniusRoot hn A) = 0 := by
  obtain ⟨S, hSne, hevS⟩ := exists_principalMinor_eval_eq_zero_at_rho hn A
  have hSuniv : S = Finset.univ := by
    by_contra hprop
    exact (irreducible_proper_principalMinor_pos_at_rho hn hA hSne hprop).ne' hevS
  rwa [hSuniv, matPrincipalCharpoly_univ] at hevS

private theorem irreducible_erase_principalMinor_pos_at_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) (i : Fin n) :
    0 < (matPrincipalCharpoly A (Finset.univ.erase i)).eval (perronFrobeniusRoot hn A) := by
  rcases (Finset.univ.erase i).eq_empty_or_nonempty with hemp | hne
  · exact hemp.symm ▸ (matPrincipalCharpoly_empty_eval A _).symm ▸ zero_lt_one
  · exact irreducible_proper_principalMinor_pos_at_rho hn hA hne fun h =>
      Finset.notMem_erase i Finset.univ (h.symm ▸ Finset.mem_univ i)

private theorem irreducible_pos_eigenvector_exists {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    ∃ v : Fin n → R,
      (∀ i : Fin n, 0 < v i) ∧ (∑ i : Fin n, v i = 1) ∧ A *ᵥ v = perronFrobeniusRoot hn A • v := by
  let ρ := perronFrobeniusRoot hn A
  let i₀ : Fin n := ⟨0, hn⟩
  let u : Fin n → R := fun i => (Matrix.adjugate (ρ • 1 - A)) i i₀
  have hu_eig : A *ᵥ u = ρ • u :=
    mulVec_adjugate_col_of_eval_charpoly_eq_zero (irreducible_charpoly_eval_rho hn hA) i₀
  have hadj00_pos : 0 < u i₀ := by
    simpa only [u, adjugate_diag_eq_erase_det, ← eval_matPrincipalCharpoly] using
      irreducible_erase_principalMinor_pos_at_rho hn hA i₀
  have hu_pos : ∀ i : Fin n, 0 < u i :=
    irreducible_nonneg_eigenvector_pos hA (fun r => adjugate_nonneg_at_rho hn hA.nonneg r i₀)
      hadj00_pos hu_eig
  have hsum_pos : 0 < ∑ i : Fin n, u i :=
    Finset.sum_pos (fun i _ => hu_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  refine ⟨(∑ i : Fin n, u i)⁻¹ • u, fun i => mul_pos (inv_pos.mpr hsum_pos) (hu_pos i), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']
  · rw [Matrix.mulVec_smul, hu_eig, smul_comm]

private theorem irreducible_eigenspace_one_dim {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    ∀ u w : Fin n → R, A *ᵥ u = perronFrobeniusRoot hn A • u → w ≠ 0 →
      A *ᵥ w = perronFrobeniusRoot hn A • w → ∃ c : R, u = c • w := by
  let ρ := perronFrobeniusRoot hn A
  let M : Matrix (Fin n) (Fin n) R := ρ • 1 - A
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨v, hv_pos, _, hv_eig⟩ := irreducible_pos_eigenvector_exists hn hA
  have hspan : ∀ z : Fin n → R, A *ᵥ z = ρ • z → z = (z i₀ / v i₀) • v := fun z hz => by
    let d : Fin n → R := z - (z i₀ / v i₀) • v
    have hd0 : d i₀ = 0 := by
      simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ (hv_pos i₀).ne', sub_self]
    have hMd : M *ᵥ d = 0 := by
      simp only [M, d, ρ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, Matrix.mulVec_smul, hz, hv_eig, sub_self, smul_zero]
    have hdS0 : (fun a : Finset.univ.erase i₀ => d a.val) = 0 := by
      by_contra hne
      refine (irreducible_erase_principalMinor_pos_at_rho hn hA i₀).ne' (by
        rw [eval_matPrincipalCharpoly]
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun a : Finset.univ.erase i₀ => d a.val, hne,
          funext fun a => ?_⟩
        have hsplit :=
          Finset.add_sum_erase Finset.univ (fun j => M a.val j * d j) (Finset.mem_univ i₀)
        rw [hd0, mul_zero, zero_add] at hsplit
        exact (Finset.sum_attach _ fun j => M a.val j * d j).trans
          (hsplit.trans (congrFun hMd a.val)))
    exact sub_eq_zero.mp (funext fun i =>
      if hi : i = i₀ then (congrArg d hi).trans hd0
      else congrFun hdS0 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩)
  intro u w hu hwne hw
  have hweq := hspan w hw
  have hw0 : w i₀ ≠ 0 := fun h0 => hwne (by rw [hweq, h0, zero_div, zero_smul])
  exact ⟨u i₀ / w i₀, ((congrArg ((u i₀ / w i₀) • ·) hweq).trans
    (by rw [smul_smul, div_mul_div_cancel₀ hw0, ← hspan u hu])).symm⟩

/-- The algebraic Perron–Frobenius root is invariant under matrix transposition. -/
theorem perronFrobeniusRoot_transpose {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    perronFrobeniusRoot hn Aᵀ = perronFrobeniusRoot hn A := by
  have hfin : principalMinorRootFinset Aᵀ = principalMinorRootFinset A :=
    Finset.biUnion_congr rfl fun S _ => by
      rw [show matPrincipalCharpoly Aᵀ S = matPrincipalCharpoly A S from
        Matrix.charpoly_transpose (A.submatrix (fun i : S => i.val) (fun j : S => j.val))]
  unfold perronFrobeniusRoot
  simp only [hfin]

/-- **Perron–Frobenius (1907/1912) Irreducible Root & Positive Resolvent:**
`ρ := perronFrobeniusRoot hn A` is a strictly positive eigenvalue of any irreducible matrix `A`
(`1 ≤ n`), and `(s • 1 - A)⁻¹` exists and is entrywise strictly positive for every `s > ρ`. -/
theorem perron_frobenius_irreducible_root_and_resolvent {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    let rho := perronFrobeniusRoot hn A
    A.charpoly.eval rho = 0 ∧
      0 < rho ∧
      ∀ s : R, rho < s → IsUnit (s • (1 : Matrix (Fin n) (Fin n) R) - A) ∧
        ∀ i j : Fin n, 0 < (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ i j := by
  refine ⟨irreducible_charpoly_eval_rho hn hA, ?_, ?_⟩
  · obtain ⟨v, hv_pos, _, hv_eig⟩ := irreducible_pos_eigenvector_exists hn hA
    obtain ⟨p, hp⟩ := hA.connected ⟨0, hn⟩ ⟨0, hn⟩
    cases p with
    | nil => exact absurd hp (lt_irrefl 0)
    | @cons b _ _ e =>
      have hpos :=
        mulVec_pos_of_entry_pos hA.nonneg (fun j => (hv_pos j).le) e.down (hv_pos ⟨0, hn⟩)
      rw [hv_eig, Pi.smul_apply, smul_eq_mul] at hpos
      exact pos_of_mul_pos_left hpos (hv_pos b).le
  · intro s hs
    obtain ⟨hunit, hinv_nn⟩ := resolvent_nonneg_of_gt_rho hn hA.nonneg hs
    refine ⟨hunit, fun i j => ?_⟩
    let b : Fin n → R := fun r => (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ r j
    have hs_pos : 0 < s := (perronFrobeniusRoot_nonneg hn hA.nonneg).trans_lt hs
    have hBs : ∀ r, s * b r - (A *ᵥ b) r = (1 : Matrix (Fin n) (Fin n) R) r j := fun r => by
      have hmul := congrFun (congrFun
        (Matrix.mul_nonsing_inv (s • (1 : Matrix (Fin n) (Fin n) R) - A)
          ((Matrix.isUnit_iff_isUnit_det _).mp hunit)) r) j
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul] at hmul
      exact hmul
    have hAb_le : ∀ r, (A *ᵥ b) r ≤ s * b r := fun r => by
      linarith [hBs r, pow_zero A ▸ Matrix.pow_apply_nonneg hA.nonneg 0 r j]
    have hstep : ∀ k r, ((A ^ k) *ᵥ b) r ≤ s ^ k * b r := fun k => by
      induction k with
      | zero => exact fun r => by simp only [pow_zero, Matrix.one_mulVec, one_mul, le_refl]
      | succ k ih =>
        intro r
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        have h1 : (A *ᵥ ((A ^ k) *ᵥ b)) r ≤ s ^ k * (A *ᵥ b) r := by
          simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] using
            Finset.sum_le_sum (s := Finset.univ) fun c _ =>
              mul_le_mul_of_nonneg_left (ih c) (hA.nonneg r c)
        rw [pow_succ', mul_assoc, mul_left_comm]
        exact h1.trans (mul_le_mul_of_nonneg_left (hAb_le r) (pow_nonneg hs_pos.le k))
    have hbj : 0 < b j := pos_of_mul_pos_right (by
      have h1 := (hBs j).trans (Matrix.one_apply_eq j)
      linarith [show 0 ≤ (A *ᵥ b) j from
        Cslib.ForMathlib.Matrix.mulVec_nonneg hA.nonneg (fun r => hinv_nn r j) j] :
        0 < s * b j) hs_pos.le
    obtain ⟨k, _, hkpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i j
    exact pos_of_mul_pos_right
      ((mulVec_pos_of_entry_pos (Matrix.pow_apply_nonneg hA.nonneg k)
        (fun r => hinv_nn r j) hkpos hbj).trans_le (hstep k i)) (pow_nonneg hs_pos.le k)

/-- **Perron–Frobenius (1907/1912) Unique Normalized Positive Eigenvector (`∃!`):** every
irreducible nonnegative matrix over a real-closed ordered field has a unique strictly positive
right eigenvector `v` normalized by `∑ i, v i = 1` for `perronFrobeniusRoot hn A`. -/
theorem perron_frobenius_irreducible_eigenvector_existsUnique {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    ∃! v : Fin n → R,
      (∀ i : Fin n, 0 < v i) ∧ (∑ i : Fin n, v i = 1) ∧ A *ᵥ v = perronFrobeniusRoot hn A • v := by
  obtain ⟨v, hv_pos, hv_sum, hv_eig⟩ := irreducible_pos_eigenvector_exists hn hA
  refine ⟨v, ⟨hv_pos, hv_sum, hv_eig⟩, fun v' ⟨_, hv'sum, hv'eig⟩ => ?_⟩
  obtain ⟨c, rfl⟩ :=
    irreducible_eigenspace_one_dim hn hA v' v hv'eig (ne_zero_of_pos_at (hv_pos ⟨0, hn⟩)) hv_eig
  have hc : c = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv_sum, mul_one] using hv'sum
  rw [hc, one_smul]

private theorem perronFrobeniusRoot_le_of_mulVec_le {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) {x : Fin n → R} (hx : ∀ i : Fin n, 0 < x i) {r : R}
    (hAx : ∀ i : Fin n, (A *ᵥ x) i ≤ r * x i) :
    perronFrobeniusRoot hn A ≤ r := by
  refine le_of_not_gt fun hgt => ?_
  obtain ⟨S, _, hevS⟩ := exists_principalMinor_eval_eq_zero_at_rho hn A
  have hZ := smul_one_sub_offDiag_nonpos hA (perronFrobeniusRoot hn A)
  have hpos := fiedler_ptak_mMatrix_principal_det_pos hZ
    ((fiedler_ptak_mMatrix_sylvester_iff hZ).mp ⟨x, hx, fun i => by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, sub_pos]
      exact (hAx i).trans_lt (mul_lt_mul_of_pos_right hgt (hx i))⟩) S
  rw [eval_matPrincipalCharpoly] at hevS
  exact hpos.ne' hevS

/-- **Perron–Frobenius (1907/1912) Uniqueness of Nonnegative Eigenvalue:** for an irreducible
nonnegative matrix `A` over any linearly ordered field `R`, `perronFrobeniusRoot hn A` is the only
eigenvalue admitting a nonzero nonnegative eigenvector. -/
theorem perron_frobenius_irreducible_nonneg_eigenvalue_eq {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    {u : Fin n → R} {mu : R} (hu : ∀ i : Fin n, 0 ≤ u i) (hune : u ≠ 0)
    (heig : A *ᵥ u = mu • u) :
    mu = perronFrobeniusRoot hn A := by
  obtain ⟨i₀, hi₀_pos⟩ := exists_pos_of_nonneg_ne_zero hu hune
  exact le_antisymm
    (root_le_perronFrobeniusRoot hn A ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (matPrincipalCharpoly_univ A ▸ (eval_charpoly_eq_det A mu).trans
        (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hune, by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]⟩)))
    (perronFrobeniusRoot_le_of_mulVec_le hn hA.nonneg
      (irreducible_nonneg_eigenvector_pos hA hu hi₀_pos heig) fun i => by
        rw [heig, Pi.smul_apply, smul_eq_mul])

/-- **Perron–Frobenius (1907/1912) Algebraic & Geometric Simplicity:** `perronFrobeniusRoot hn A`
is a simple root of `A.charpoly` with `0 < A.charpoly.derivative.eval ρ`,
`¬ ((X - C ρ) ^ 2 ∣ A.charpoly)`, and `1`-dimensional eigenspace. -/
theorem perron_frobenius_irreducible_simple {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    let rho := perronFrobeniusRoot hn A
    0 < A.charpoly.derivative.eval rho ∧
      ¬ ((Polynomial.X - Polynomial.C rho) ^ 2 ∣ A.charpoly) ∧
      ∀ u w : Fin n → R, A *ᵥ u = rho • u → w ≠ 0 → A *ᵥ w = rho • w → ∃ c : R, u = c • w := by
  let ρ := perronFrobeniusRoot hn A
  have hderiv_pos : 0 < A.charpoly.derivative.eval ρ := by
    rw [charpoly_derivative_eq_sum_principal, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_pos (fun i _ => irreducible_erase_principalMinor_pos_at_rho hn hA i)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨hderiv_pos, fun ⟨q, hq⟩ => hderiv_pos.ne' ?_, irreducible_eigenspace_one_dim hn hA⟩
  rw [hq, sq, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C]
  simp only [ρ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, mul_zero, add_zero]

/-! ### 5. Collatz–Wielandt, Perron spectral gap, and strict monotonicity -/

/-- **Collatz–Wielandt Min–Max Bounds (1942/1950):** for every irreducible nonnegative matrix `A`
(`1 ≤ n`) over a real-closed ordered field `R` and every strictly positive vector `x : Fin n → R`,
`min_i (A x)_i / x_i ≤ ρ(A) ≤ max_i (A x)_i / x_i`, with either equality iff `A *ᵥ x = ρ(A) • x`. -/
theorem perron_frobenius_collatz_wielandt {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    {x : Fin n → R} (hx : ∀ i : Fin n, 0 < x i) :
    let rho := perronFrobeniusRoot hn A
    let ratios := (Finset.univ : Finset (Fin n)).image fun i => (A *ᵥ x) i / x i
    let hne : ratios.Nonempty := ⟨(A *ᵥ x) ⟨0, hn⟩ / x ⟨0, hn⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    ratios.min' hne ≤ rho ∧ rho ≤ ratios.max' hne ∧
      (ratios.min' hne = rho ↔ A *ᵥ x = rho • x) ∧
      (ratios.max' hne = rho ↔ A *ᵥ x = rho • x) := by
  intro ρ ratios hne
  obtain ⟨w, hw_pos, _, hw_eig⟩ := irreducible_pos_eigenvector_exists hn hA.transpose
  rw [perronFrobeniusRoot_transpose hn A] at hw_eig
  have hdot_A : dotProduct w (A *ᵥ x) = ρ * dotProduct w x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw_eig, smul_dotProduct, smul_eq_mul]
  have hwx_pos : 0 < dotProduct w x :=
    Finset.sum_pos (fun i _ => mul_pos (hw_pos i) (hx i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmin_le : ∀ i : Fin n, ratios.min' hne * x i ≤ (A *ᵥ x) i := fun i =>
    (le_div_iff₀ (hx i)).mp
      (Finset.min'_le ratios _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hmax_ge : ∀ i : Fin n, (A *ᵥ x) i ≤ ratios.max' hne * x i := fun i =>
    (div_le_iff₀ (hx i)).mp
      (Finset.le_max' ratios _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hdot_le : ∀ {a b : Fin n → R}, (∀ i, a i ≤ b i) → dotProduct w a ≤ dotProduct w b :=
    fun hab => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (hw_pos i).le
  have hrmin_le : ratios.min' hne ≤ ρ := le_of_mul_le_mul_right
    (((dotProduct_smul (ratios.min' hne) w x).symm.trans_le
      (hdot_le (a := ratios.min' hne • x) hmin_le)).trans_eq hdot_A) hwx_pos
  have hρ_le : ρ ≤ ratios.max' hne := le_of_mul_le_mul_right
    ((hdot_A.symm.trans_le (hdot_le (b := ratios.max' hne • x) hmax_ge)).trans_eq
      (dotProduct_smul (ratios.max' hne) w x)) hwx_pos
  have heq_of_le : ∀ (a b : Fin n → R), (∀ i, a i ≤ b i) →
      dotProduct w a = dotProduct w b → a = b := fun a b hab hdot => funext fun i =>
    mul_left_cancel₀ (hw_pos i).ne'
      ((Finset.sum_eq_sum_iff_of_le fun j _ =>
        mul_le_mul_of_nonneg_left (hab j) (hw_pos j).le).mp hdot i (Finset.mem_univ i))
  have hdot_eq : dotProduct w (ρ • x) = dotProduct w (A *ᵥ x) := by
    rw [dotProduct_smul, smul_eq_mul, hdot_A]
  have hratio_of_eig : A *ᵥ x = ρ • x → ∀ y ∈ ratios, y = ρ := fun heig y hy => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [heig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ ρ (hx i).ne']
  exact ⟨hrmin_le, hρ_le,
    ⟨fun heq => (heq_of_le (ρ • x) (A *ᵥ x) (fun i => heq ▸ hmin_le i) hdot_eq).symm,
      fun heig => le_antisymm hrmin_le
        (Finset.le_min' ratios hne ρ fun y hy => (hratio_of_eig heig y hy).ge)⟩,
    ⟨fun heq => heq_of_le (A *ᵥ x) (ρ • x) (fun i => heq ▸ hmax_ge i) hdot_eq.symm,
      fun heig => le_antisymm
        (Finset.max'_le ratios hne ρ fun y hy => (hratio_of_eig heig y hy).le) hρ_le⟩⟩

private theorem irreducible_spectral_dominance_and_gap {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    {mu : QuadraticAlgebra R (-1) 0}
    (hmu : (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0) :
    QuadraticAlgebra.norm mu ≤ perronFrobeniusRoot hn A ^ 2 ∧
      ((∀ i j : Fin n, 0 < A i j) →
        mu ≠ algebraMap R (QuadraticAlgebra R (-1) 0) (perronFrobeniusRoot hn A) →
        QuadraticAlgebra.norm mu < perronFrobeniusRoot hn A ^ 2) := by
  let ρ := perronFrobeniusRoot hn A
  obtain ⟨v, hv_pos, _, hv_eig⟩ := irreducible_pos_eigenvector_exists hn hA
  let P : Matrix (Fin n) (Fin n) R := Matrix.diagonal (fun i => (v i)⁻¹) * A * Matrix.diagonal v
  have hP_entry : ∀ i j : Fin n, P i j = (v i)⁻¹ * A i j * v j := fun _ _ => by
    simp only [P, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hP_nn : ∀ i j : Fin n, 0 ≤ P i j := fun i j =>
    hP_entry i j ▸
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (hv_pos i).le) (hA.nonneg i j)) (hv_pos j).le
  have hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = ρ := fun i => by
    rw [show ∑ j, P i j = (v i)⁻¹ * (A *ᵥ v) i by
        simp only [hP_entry, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc],
      hv_eig, Pi.smul_apply, smul_eq_mul, mul_comm ρ, ← mul_assoc,
      inv_mul_cancel₀ (hv_pos i).ne', one_mul]
  have hP_charpoly : P.charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm _ (Matrix.diagonal v), ← Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal,
      show (fun i => v i * (v i)⁻¹) = fun _ => 1 from
        funext fun i => mul_inv_cancel₀ (hv_pos i).ne',
      Matrix.diagonal_one, Matrix.one_mul]
  rw [← hP_charpoly, ← Matrix.charpoly_map P _, eval_charpoly_eq_det] at hmu
  obtain ⟨y, hyne, hPy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmu
  obtain ⟨i₀, hyi₀_ne, hnorm_pos, hi₀max⟩ := exists_max_quadraticNegOne_norm hyne
  let u : Fin n → QuadraticAlgebra R (-1) 0 := fun j => y j * (y i₀)⁻¹
  have hu_le1 : ∀ j : Fin n, QuadraticAlgebra.norm (u j) ≤ 1 := fun j => by
    rw [show u j = y j * (y i₀)⁻¹ from rfl, map_mul,
      show QuadraticAlgebra.norm (y i₀)⁻¹ = (QuadraticAlgebra.norm (y i₀))⁻¹ from
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hyi₀_ne, map_one])]
    exact (mul_le_mul_of_nonneg_right (hi₀max j) (inv_nonneg.mpr hnorm_pos.le)).trans_eq
      (mul_inv_cancel₀ hnorm_pos.ne')
  have hmu_eq : mu = ∑ j : Fin n, algebraMap R _ (P i₀ j) * u j := mul_right_cancel₀ hyi₀_ne (by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hPy
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Finset.sum_mul, u, mul_assoc, inv_mul_cancel₀ hyi₀_ne, mul_one] using
      sub_eq_zero.mp (congrFun hPy i₀))
  have hzr : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      QuadraticAlgebra.norm (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j) ≤
        P i₀ j ^ 2 :=
    fun j _ => ((map_mul _ _ _).trans (congrArg (· * QuadraticAlgebra.norm (u j))
        (QuadraticAlgebra.norm_algebraMap (P i₀ j)))).trans_le
      ((mul_le_mul_of_nonneg_left (hu_le1 j) (sq_nonneg _)).trans_eq (mul_one _))
  have hnorm_le : QuadraticAlgebra.norm mu ≤ ρ ^ 2 := hmu_eq.symm ▸ hP_row i₀ ▸
    quadraticNegOne_norm_sum_le Finset.univ _ (fun j => P i₀ j) (fun j _ => hP_nn i₀ j) hzr
  refine ⟨hnorm_le, fun hApos hmu_ne => lt_of_le_of_ne hnorm_le fun hnorm_eq => hmu_ne ?_⟩
  have hP_pos : ∀ j : Fin n, 0 < P i₀ j := fun j =>
    hP_entry i₀ j ▸ mul_pos (mul_pos (inv_pos.mpr (hv_pos i₀)) (hApos i₀ j)) (hv_pos j)
  have hu_one : ∀ j : Fin n, u j = 1 := fun j => by
    have hdot := quadraticNegOne_norm_sum_eq_pair_dot (s := Finset.univ)
      (zs := fun k => algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k)
      (rs := fun k => P i₀ k) (fun k _ => hP_nn i₀ k) hzr
      (hmu_eq.symm ▸ hP_row i₀ ▸ hnorm_eq) (Finset.mem_univ j) (Finset.mem_univ i₀)
    simp only [← Algebra.smul_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul,
      show u i₀ = 1 from mul_inv_cancel₀ hyi₀_ne, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one] at hdot
    have hre1 : (u j).re = 1 := mul_left_cancel₀ (mul_pos (hP_pos j) (hP_pos i₀)).ne' (by linarith)
    exact QuadraticAlgebra.ext hre1 (show (u j).im = 0 by
      nlinarith [QuadraticAlgebra.norm_def (u j) ▸ hu_le1 j, sq_nonneg (u j).im])
  simpa only [hu_one, mul_one, ← map_sum, hP_row i₀] using hmu_eq

/-- **Perron's (1907) Strict Spectral Gap:** for an entrywise strictly positive matrix `A`
(`1 ≤ n`) over a real-closed ordered field `R`, every complexified eigenvalue `mu ≠ ρ(A)` satisfies
`QuadraticAlgebra.norm mu < perronFrobeniusRoot hn A ^ 2`. -/
theorem perron_frobenius_pos_spectral_gap {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hApos : ∀ i j : Fin n, 0 < A i j)
    {mu : QuadraticAlgebra R (-1) 0}
    (hmu : (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0)
    (hne : mu ≠ algebraMap R (QuadraticAlgebra R (-1) 0) (perronFrobeniusRoot hn A)) :
    QuadraticAlgebra.norm mu < perronFrobeniusRoot hn A ^ 2 :=
  (irreducible_spectral_dominance_and_gap hn
    ⟨fun i j => (hApos i j).le,
      fun i j => ⟨@Quiver.Hom.toPath _ A.toQuiver i j (PLift.up (hApos i j)), Nat.zero_lt_one⟩⟩
    hmu).2 hApos hne

/-- **Frobenius Strict Irreducible Monotonicity (1912):** if `A` is irreducible nonnegative
(`1 ≤ n`) and `0 ≤ B ≤ A` with `B ≠ A` (`B` possibly reducible), then
`perronFrobeniusRoot hn B < perronFrobeniusRoot hn A`. -/
theorem perron_frobenius_strict_mono {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A B : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    (hB0 : ∀ i j : Fin n, 0 ≤ B i j) (hBA : ∀ i j : Fin n, B i j ≤ A i j) (hne : B ≠ A) :
    perronFrobeniusRoot hn B < perronFrobeniusRoot hn A := by
  let ρA := perronFrobeniusRoot hn A
  obtain ⟨v, hv_pos, _, hv_eig⟩ := irreducible_pos_eigenvector_exists hn hA
  have hBv_le : ∀ i : Fin n, (B *ᵥ v) i ≤ ρA * v i := fun i =>
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (hv_pos j).le).trans_eq (by
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hv_eig i)
  refine lt_of_le_of_ne (perronFrobeniusRoot_le_of_mulVec_le hn hB0 hv_pos hBv_le) fun hρ_eq => ?_
  obtain ⟨S₀, hS₀ne, hS₀0⟩ := exists_principalMinor_eval_eq_zero_at_rho hn B
  obtain ⟨u, i₀, _, hu_i0, hu_nn, _, hsub_B⟩ :=
    exists_nonneg_subeigenvector_on_zero_minor hn hB0 hS₀ne hS₀0
  have hsub_A : ∀ i : Fin n, ρA * u i ≤ (A *ᵥ u) i := fun i =>
    (hρ_eq ▸ hsub_B i).trans (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_right (hBA i j) (hu_nn j))
  have hAu_eq := irreducible_no_strict_subeigenvector hn hA hu_nn (ne_zero_of_pos_at hu_i0) hsub_A
  obtain ⟨c, rfl⟩ := irreducible_eigenspace_one_dim hn hA u v hAu_eq
    (ne_zero_of_pos_at (hv_pos ⟨0, hn⟩)) hv_eig
  have hc_pos : 0 < c := pos_of_mul_pos_left hu_i0 (hv_pos i₀).le
  obtain ⟨i₁, j₁, hlt⟩ : ∃ i j : Fin n, B i j < A i j := by
    by_contra hnone
    push Not at hnone
    exact hne (Matrix.ext fun i j => le_antisymm (hBA i j) (hnone i j))
  have hstrict : (B *ᵥ (c • v)) i₁ < (A *ᵥ (c • v)) i₁ := Finset.sum_lt_sum
    (fun j _ => mul_le_mul_of_nonneg_right (hBA i₁ j) (mul_pos hc_pos (hv_pos j)).le)
    ⟨j₁, Finset.mem_univ j₁, mul_lt_mul_of_pos_right hlt (mul_pos hc_pos (hv_pos j₁))⟩
  rw [hAu_eq, Pi.smul_apply, smul_eq_mul] at hstrict
  exact hstrict.not_ge (hρ_eq ▸ hsub_B i₁)

/-! ### 6. General nonnegative Perron root theorem (reducible and irreducible) -/

private theorem matPrincipalCharpoly_block_split {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {S : Finset (Fin n)}
    (hzero : ∀ a ∈ S, ∀ b ∈ Sᶜ, A a b = 0) (T : Finset (Fin n)) :
    matPrincipalCharpoly A T =
      matPrincipalCharpoly A (T ∩ S) * matPrincipalCharpoly A (T ∩ Sᶜ) := by
  let e : (T ∩ S : Finset (Fin n)) ⊕ (T ∩ Sᶜ : Finset (Fin n)) ≃ T :=
    { toFun := Sum.elim (fun a => ⟨a.val, (Finset.mem_inter.mp a.property).1⟩)
        (fun b => ⟨b.val, (Finset.mem_inter.mp b.property).1⟩)
      invFun := fun x =>
        if hx : x.val ∈ S then Sum.inl ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hx⟩⟩
        else Sum.inr ⟨x.val, Finset.mem_inter.mpr ⟨x.property, Finset.mem_compl.mpr hx⟩⟩
      left_inv := fun
        | Sum.inl a => by
            simp only [Sum.elim_inl, (Finset.mem_inter.mp a.property).2, ↓reduceDIte]
        | Sum.inr b => by
            simp only [Sum.elim_inr, Finset.mem_compl.mp (Finset.mem_inter.mp b.property).2,
              ↓reduceDIte]
      right_inv := fun x => by
        by_cases hx : x.val ∈ S <;> simp only [hx, ↓reduceDIte, Sum.elim_inl, Sum.elim_inr] }
  have hblocks : (A.submatrix (fun i : T => i.val) (fun j : T => j.val)).submatrix e e =
      Matrix.fromBlocks
        (A.submatrix (fun i : (T ∩ S : Finset (Fin n)) => i.val) (fun j => j.val))
        0
        (A.submatrix (fun i : (T ∩ Sᶜ : Finset (Fin n)) => i.val)
          (fun j : (T ∩ S : Finset (Fin n)) => j.val))
        (A.submatrix (fun i : (T ∩ Sᶜ : Finset (Fin n)) => i.val) (fun j => j.val)) :=
    Matrix.ext fun x y => by
      rcases x with a | a <;> rcases y with b | b <;>
        first
        | rfl
        | exact hzero _ (Finset.mem_inter.mp a.property).2 _ (Finset.mem_inter.mp b.property).2
  rw [matPrincipalCharpoly, ← charpoly_submatrix_equiv e _, hblocks]
  exact Matrix.charpoly_fromBlocks_zero₁₂ _ _ _

private theorem exists_reducible_block_partition {R : Type u} [Ring R] [LinearOrder R]
    {n : ℕ} (hn2 : 2 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hnot : ¬ Matrix.IsIrreducible A) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ Sᶜ, A a b = 0 := by
  let _ : Quiver (Fin n) := A.toQuiver
  have hnot_sc : ¬ Quiver.IsStronglyConnected (Fin n) := fun hsc => by
    obtain ⟨p⟩ := hsc ⟨0, by omega⟩ ⟨1, by omega⟩
    cases p with | cons _ e => exact hnot ⟨hA, hsc.isSStronglyConnected_of_hom e⟩
  simp only [Quiver.IsStronglyConnected, not_forall, not_nonempty_iff] at hnot_sc
  obtain ⟨i₀, j₀, hemp⟩ := hnot_sc
  let _ : DecidablePred (fun j : Fin n => Nonempty (Quiver.Path i₀ j)) := Classical.decPred _
  refine ⟨Finset.univ.filter fun j => Nonempty (Quiver.Path i₀ j),
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Quiver.Path.nil⟩⟩⟩,
    ⟨j₀, Finset.mem_compl.mpr fun h => hemp.false (Finset.mem_filter.mp h).2.some⟩,
    fun a ha b hb => le_antisymm (le_of_not_gt fun hpos =>
      (Finset.mem_compl.mp hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(Finset.mem_filter.mp ha).2.some.cons (PLift.up hpos)⟩⟩)) (hA a b)⟩

/-- For a block-triangular matrix (`A a b = 0` for `a ∈ S`, `b ∈ Sᶜ`), `perronFrobeniusRoot` is the
maximum of the Perron–Frobenius roots of the two diagonal blocks. -/
theorem perronFrobeniusRoot_eq_max_of_block_zero {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) {S : Finset (Fin n)}
    (hSpos : 1 ≤ S.card) (hScpos : 1 ≤ Sᶜ.card)
    (hzero : ∀ a ∈ S, ∀ b ∈ Sᶜ, A a b = 0)
    (eS : Fin S.card ≃ S) (eSc : Fin Sᶜ.card ≃ ↥(Sᶜ)) :
    perronFrobeniusRoot hn A =
      max (perronFrobeniusRoot hSpos
          (A.submatrix (fun i => (eS i).val) (fun j => (eS j).val)))
        (perronFrobeniusRoot hScpos
          (A.submatrix (fun i => (eSc i).val) (fun j => (eSc j).val))) := by
  let A₁ := A.submatrix (fun i => (eS i).val) (fun j => (eS j).val)
  let A₂ := A.submatrix (fun i => (eSc i).val) (fun j => (eSc j).val)
  have hfin : principalMinorRootFinset A =
      principalMinorRootFinset A₁ ∪ principalMinorRootFinset A₂ := Finset.ext fun r => by
    rw [Finset.mem_union, mem_principalMinorRootFinset,
      mem_principalMinorRootFinset_submatrix A S eS r,
      mem_principalMinorRootFinset_submatrix A Sᶜ eSc r]
    refine ⟨fun ⟨T, _, hr⟩ => ?_, fun h => h.elim (fun ⟨W, hWne, _, hr⟩ => ⟨W, hWne, hr⟩)
      (fun ⟨W, hWne, _, hr⟩ => ⟨W, hWne, hr⟩)⟩
    rw [matPrincipalCharpoly_block_split A hzero T, Polynomial.eval_mul, mul_eq_zero] at hr
    have hne : ∀ W : Finset (Fin n), (matPrincipalCharpoly A W).eval r = 0 → W.Nonempty :=
      fun W hW => Finset.ne_empty_iff_nonempty.mp fun hemp =>
        one_ne_zero ((hemp ▸ hW).symm.trans (matPrincipalCharpoly_empty_eval A r)).symm
    exact hr.imp (fun h1 => ⟨T ∩ S, hne _ h1, Finset.inter_subset_right, h1⟩)
      (fun h2 => ⟨T ∩ Sᶜ, hne _ h2, Finset.inter_subset_right, h2⟩)
  unfold perronFrobeniusRoot
  simp_rw [hfin]
  exact Finset.max'_union (principalMinorRootFinset_nonempty hSpos A₁)
    (principalMinorRootFinset_nonempty hScpos A₂)

private theorem lift_block_eigenvector {R : Type u} [CommRing R] [PartialOrder R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {S : Finset (Fin n)}
    (hzero : ∀ a ∈ S, ∀ b ∈ Sᶜ, A a b = 0)
    (eS : Fin S.card ≃ S) (eSc : Fin Sᶜ.card ≃ ↥(Sᶜ))
    {ρ : R} {u₁ : Fin S.card → R} {u₂ : Fin Sᶜ.card → R} (hne : u₁ ≠ 0 ∨ u₂ ≠ 0)
    (hnn₁ : ∀ a, 0 ≤ u₁ a) (hnn₂ : ∀ b, 0 ≤ u₂ b)
    (heig₁ : A.submatrix (fun i => (eS i).val) (fun j => (eS j).val) *ᵥ u₁ = ρ • u₁)
    (heig₂ : A.submatrix (fun i => (eSc i).val) (fun j => (eS j).val) *ᵥ u₁ +
      A.submatrix (fun i => (eSc i).val) (fun j => (eSc j).val) *ᵥ u₂ = ρ • u₂) :
    ∃ v : Fin n → R, v ≠ 0 ∧ (∀ x : Fin n, 0 ≤ v x) ∧ A *ᵥ v = ρ • v := by
  let v : Fin n → R := fun x =>
    if hx : x ∈ S then u₁ (eS.symm ⟨x, hx⟩) else u₂ (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)
  have hvS : ∀ a : Fin S.card, v (eS a).val = u₁ a := fun a => by
    simp only [v, (eS a).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hvSc : ∀ b : Fin Sᶜ.card, v (eSc b).val = u₂ b := fun b => by
    simp only [v, Finset.mem_compl.mp (eSc b).property, ↓reduceDIte, Subtype.coe_eta,
      Equiv.symm_apply_apply]
  refine ⟨v, fun h0 => hne.elim
      (fun h1 => h1 (funext fun a => (hvS a).symm.trans (congrFun h0 _)))
      (fun h2 => h2 (funext fun b => (hvSc b).symm.trans (congrFun h0 _))),
    fun x => if hx : x ∈ S then by simpa only [v, hx, ↓reduceDIte] using hnn₁ _
      else by simpa only [v, hx, ↓reduceDIte] using hnn₂ _,
    funext fun x => ?_⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl S, ← sum_equiv_finset eS,
    ← sum_equiv_finset eSc]
  simp_rw [hvS, hvSc]
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_zero (f := fun b : Fin Sᶜ.card => A x (eSc b).val * u₂ b)
      fun b _ => by rw [hzero x hx _ (eSc b).property, zero_mul], add_zero]
    simpa only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Pi.smul_apply, smul_eq_mul, v, hx, ↓reduceDIte] using congrFun heig₁ (eS.symm ⟨x, hx⟩)
  · simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, v, hx, ↓reduceDIte] using
      congrFun heig₂ (eSc.symm ⟨x, Finset.mem_compl.mpr hx⟩)

/-- **General Nonnegative Perron Root Theorem (`0 Real`, `0 Complex`, topology-free):** over every
real-closed ordered field `R` (`IsRealClosed R`) and for every nonnegative matrix
`A : Matrix (Fin n) (Fin n) R` (`1 ≤ n`), `ρ = perronFrobeniusRoot hn A ≥ 0` is a root of
`A.charpoly` with a nonzero nonnegative right eigenvector and dominates every complexified
eigenvalue of `A` in `QuadraticAlgebra R (-1) 0`. -/
theorem nonneg_perron_root_spec {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    0 ≤ perronFrobeniusRoot hn A ∧
      A.charpoly.eval (perronFrobeniusRoot hn A) = 0 ∧
      (∃ v : Fin n → R, v ≠ 0 ∧ (∀ i : Fin n, 0 ≤ v i) ∧
        A *ᵥ v = perronFrobeniusRoot hn A • v) ∧
      ∀ mu : QuadraticAlgebra R (-1) 0,
        (A.charpoly.map (algebraMap R (QuadraticAlgebra R (-1) 0))).eval mu = 0 →
        QuadraticAlgebra.norm mu ≤ perronFrobeniusRoot hn A ^ 2 := by
  revert hn A hA
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn A hA
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hchar : A.charpoly = Polynomial.X - Polynomial.C (A 0 0) :=
        (matPrincipalCharpoly_univ A).symm.trans (by
          rw [Finset.univ_unique, Fin.default_eq_zero, matPrincipalCharpoly_singleton])
      rw [perronFrobeniusRoot_fin_one A]
      exact ⟨hA 0 0, by simp [hchar],
        ⟨fun _ => 1, ne_zero_of_pos_at (i := 0) zero_lt_one, fun _ => zero_le_one,
          funext fun i => by simp [Subsingleton.elim i 0, Matrix.mulVec, dotProduct]⟩,
        fun mu hmu => (by simpa [hchar, sub_eq_zero] using hmu : mu = algebraMap R _ (A 0 0)) ▸
          (QuadraticAlgebra.norm_algebraMap (A 0 0)).le⟩
    · by_cases hirr : Matrix.IsIrreducible A
      · obtain ⟨v, hv_pos, _, hv_eig⟩ := irreducible_pos_eigenvector_exists hn hirr
        exact ⟨perronFrobeniusRoot_nonneg hn hA, irreducible_charpoly_eval_rho hn hirr,
          ⟨v, ne_zero_of_pos_at (hv_pos ⟨0, hn⟩), fun i => (hv_pos i).le, hv_eig⟩,
          fun mu hmu => (irreducible_spectral_dominance_and_gap hn hirr hmu).1⟩
      · obtain ⟨S, hSne, hScne, hzero⟩ := exists_reducible_block_partition hn2 hA hirr
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
        have hScpos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hScne
        have hcard : S.card + Sᶜ.card = n :=
          (Finset.card_add_card_compl S).trans (Fintype.card_fin n)
        let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let eSc : Fin Sᶜ.card ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
        let A₁ := A.submatrix (fun i => (eS i).val) (fun j => (eS j).val)
        let A₂ := A.submatrix (fun i => (eSc i).val) (fun j => (eSc j).val)
        let C := A.submatrix (fun i => (eSc i).val) (fun j => (eS j).val)
        have hchar : A.charpoly = A₁.charpoly * A₂.charpoly := by
          simpa only [matPrincipalCharpoly_univ, Finset.univ_inter, ← charpoly_submatrix_equiv eS,
            ← charpoly_submatrix_equiv eSc, Matrix.submatrix_submatrix, Function.comp_def] using
            matPrincipalCharpoly_block_split A hzero Finset.univ
        have hρ := perronFrobeniusRoot_eq_max_of_block_zero hn A hSpos hScpos hzero eS eSc
        obtain ⟨hρ₁nn, hρ₁_0, ⟨v₁, hv₁ne, hv₁nn, hv₁eig⟩, hdom₁⟩ :=
          ih S.card (by omega) hSpos (A := A₁) fun _ _ => hA _ _
        obtain ⟨hρ₂nn, hρ₂_0, ⟨v₂, hv₂ne, hv₂nn, hv₂eig⟩, hdom₂⟩ :=
          ih Sᶜ.card (by omega) hScpos (A := A₂) fun _ _ => hA _ _
        refine ⟨perronFrobeniusRoot_nonneg hn hA, by
            rw [hchar, Polynomial.eval_mul, hρ]
            exact (max_choice _ _).elim (fun h => by rw [h, hρ₁_0, zero_mul])
              (fun h => by rw [h, hρ₂_0, mul_zero]),
          ?_, fun mu hmu => by
            rw [hchar, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hmu
            exact hmu.elim
              (fun h1 => (hdom₁ mu h1).trans
                (pow_le_pow_left₀ hρ₁nn (hρ.symm ▸ le_max_left _ _) 2))
              (fun h2 => (hdom₂ mu h2).trans
                (pow_le_pow_left₀ hρ₂nn (hρ.symm ▸ le_max_right _ _) 2))⟩
        rcases le_or_gt (perronFrobeniusRoot hSpos A₁) (perronFrobeniusRoot hScpos A₂) with
          hle | hlt
        · rw [hρ, max_eq_right hle]
          exact lift_block_eigenvector hzero eS eSc (u₁ := 0) (Or.inr hv₂ne) (fun _ => le_rfl)
            hv₂nn (by rw [Matrix.mulVec_zero, smul_zero])
            (by rw [Matrix.mulVec_zero, zero_add, hv₂eig])
        · rw [hρ, max_eq_left hlt.le]
          obtain ⟨hunit₂, hinv₂⟩ :=
            resolvent_nonneg_of_gt_rho hScpos (A := A₂) (fun _ _ => hA _ _) hlt
          have hrec := congrArg (· *ᵥ (C *ᵥ v₁))
            (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit₂))
          simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
            Matrix.one_mulVec, sub_eq_iff_eq_add] at hrec
          exact lift_block_eigenvector hzero eS eSc (Or.inl hv₁ne) hv₁nn
            (Cslib.ForMathlib.Matrix.mulVec_nonneg hinv₂
              (Cslib.ForMathlib.Matrix.mulVec_nonneg (M := C) (fun _ _ => hA _ _) hv₁nn))
            hv₁eig hrec.symm

end Cslib.LinearAlgebra.PerronFrobenius
