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
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
    mul_zero, zero_sub, neg_nonpos]
  exact hA i j

private theorem ne_zero_of_pos_at {R : Type u} [Field R] [LinearOrder R] {n : ℕ}
    {v : Fin n → R} {i : Fin n} (h : 0 < v i) : v ≠ 0 :=
  fun h0 => h.ne' (congrFun h0 i)

private theorem pow_mulVec_of_mulVec_eq_smul {R : Type u} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {u : Fin n → R} {ρ : R} (heig : A *ᵥ u = ρ • u) :
    ∀ k : ℕ, (A ^ k) *ᵥ u = ρ ^ k • u := by
  intro k
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec, one_smul]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, ← pow_succ]

private theorem charpoly_submatrix_equiv {R : Type u} [CommRing R] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).charpoly = M.charpoly :=
  Matrix.charpoly_reindex e.symm M

private theorem eval_matPrincipalCharpoly {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n)) (t : R) :
    (matPrincipalCharpoly A S).eval t =
      ((t • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix
        (fun i : S => i.val) (fun j : S => j.val)).det := by
  rw [matPrincipalCharpoly, Matrix.eval_charpoly]
  congr 1
  exact Matrix.ext fun i j => by
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hiff : i = j ↔ i.val = j.val := ⟨congrArg Subtype.val, Subtype.ext⟩
    simp only [hiff]

private theorem matPrincipalCharpoly_univ {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    matPrincipalCharpoly A Finset.univ = A.charpoly := by
  let e : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    { toFun := Subtype.val, invFun := fun x => ⟨x, Finset.mem_univ x⟩
      left_inv := fun _ => Subtype.ext rfl, right_inv := fun _ => rfl }
  change (A.submatrix e e).charpoly = A.charpoly
  exact charpoly_submatrix_equiv e A

private theorem matPrincipalCharpoly_singleton {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    matPrincipalCharpoly A {i} = Polynomial.X - Polynomial.C (A i i) := by
  let e : ({i} : Finset (Fin n)) ≃ Fin 1 :=
    { toFun := fun _ => 0, invFun := fun _ => ⟨i, Finset.mem_singleton_self i⟩
      left_inv := fun x => Subtype.ext (Finset.mem_singleton.mp x.property).symm
      right_inv := fun a => Subsingleton.elim 0 a }
  have hsub : A.submatrix (fun a : ({i} : Finset (Fin n)) => a.val)
      (fun b : ({i} : Finset (Fin n)) => b.val) =
      (Matrix.of fun _ _ : Fin 1 => A i i).submatrix e e :=
    Matrix.ext fun a b => by
      simp only [Matrix.submatrix_apply, Matrix.of_apply,
        Finset.mem_singleton.mp a.property, Finset.mem_singleton.mp b.property]
  rw [matPrincipalCharpoly, hsub, charpoly_submatrix_equiv e]
  simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, ↓reduceIte]

private theorem matPrincipalCharpoly_empty_eval {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (t : R) :
    (matPrincipalCharpoly A ∅).eval t = 1 := by
  rw [eval_matPrincipalCharpoly]
  exact Matrix.det_isEmpty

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
        let hy := Finset.mem_image.mp y.property
        ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
      left_inv := fun x => Subtype.ext (hf (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem f x.property))).2)
      right_inv := fun y => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.property)).2 }
  exact charpoly_submatrix_equiv g
    (A.submatrix (fun i : U.image f => i.val) (fun j : U.image f => j.val))

private theorem adjugate_diag_eq_erase_det {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    (Matrix.adjugate M) i i =
      (M.submatrix (fun a : Finset.univ.erase i => a.val)
        (fun b : Finset.univ.erase i => b.val)).det := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
    have h00 := congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self sw M) 0) 0
    simp only [Matrix.submatrix_apply, sw, Equiv.swap_apply_left] at h00
    rw [← h00, Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have hne_sw : ∀ x : (Finset.univ.erase i : Finset (Fin (m + 1))), sw x.val ≠ 0 := fun x h0 =>
      (Finset.ne_of_mem_erase x.property)
        (sw.injective (h0.trans (Equiv.swap_apply_right 0 i).symm))
    let e : Fin m ≃ (Finset.univ.erase i : Finset (Fin (m + 1))) :=
      { toFun := fun a => ⟨sw a.succ, Finset.mem_erase.mpr
          ⟨fun h => (Fin.succ_ne_zero a) (sw.injective (h.trans (Equiv.swap_apply_left 0 i).symm)),
            Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨(sw x.val).val - 1, by
          have hpos : 0 < (sw x.val).val := Nat.pos_of_ne_zero fun hv => hne_sw x (Fin.ext hv)
          have hlt := (sw x.val).isLt
          omega⟩
        left_inv := fun a => Fin.ext (by
          simp only [sw, Equiv.swap_apply_self, Fin.val_succ, Nat.add_sub_cancel])
        right_inv := fun x => Subtype.ext (by
          dsimp only
          have hpos : 0 < (sw x.val).val := Nat.pos_of_ne_zero fun hv => hne_sw x (Fin.ext hv)
          have hlt := (sw x.val).isLt
          have hsucc : (⟨(sw x.val).val - 1, by omega⟩ : Fin m).succ = sw x.val :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [hsucc, Equiv.swap_apply_self]) }
    exact Matrix.det_submatrix_equiv_self e
      (M.submatrix (fun a : Finset.univ.erase i => a.val) (fun b : Finset.univ.erase i => b.val))

private theorem charpoly_derivative_eq_sum_principal {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.charpoly.derivative = ∑ i : Fin n, matPrincipalCharpoly A (Finset.univ.erase i) := by
  have hmap : (Matrix.charmatrix A).map Polynomial.derivative = 1 := Matrix.ext fun a b => by
    simp only [Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.one_apply]
    split_ifs
    · simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero]
    · simp only [zero_sub, Polynomial.derivative_neg, Polynomial.derivative_C, neg_zero]
  rw [Matrix.charpoly, Matrix.derivative_det_adjugate, hmap, Matrix.mul_one, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, adjugate_diag_eq_erase_det]
  congr 1
  exact Matrix.ext fun a b => by
    simp only [Matrix.submatrix_apply, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    have hiff : a.val = b.val ↔ a = b := ⟨Subtype.ext, congrArg Subtype.val⟩
    simp only [hiff]

private theorem diag_mem_principalMinorRootFinset {R : Type u} [Field R] [DecidableEq R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    A i i ∈ principalMinorRootFinset A := by
  rw [principalMinorRootFinset, Finset.mem_biUnion]
  refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty i⟩, ?_⟩
  rw [matPrincipalCharpoly_singleton, Multiset.mem_toFinset,
    Polynomial.mem_roots (Polynomial.X_sub_C_ne_zero _), Polynomial.IsRoot.def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]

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
      (matPrincipalCharpoly A S).eval (perronFrobeniusRoot hn A) = 0 := by
  have hmem : perronFrobeniusRoot hn A ∈ principalMinorRootFinset A :=
    Finset.max'_mem (principalMinorRootFinset A) (principalMinorRootFinset_nonempty hn A)
  unfold principalMinorRootFinset at hmem
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨S, hSf, hSroot⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def] at hSroot
  exact ⟨S, (Finset.mem_filter.mp hSf).2, hSroot⟩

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
    r ≤ perronFrobeniusRoot hn A := by
  refine Finset.le_max' (principalMinorRootFinset A) r ?_
  rw [principalMinorRootFinset, Finset.mem_biUnion]
  refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def]
  exact hr

private theorem mem_principalMinorRootFinset_submatrix {R : Type u} [Field R] [DecidableEq R]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (V : Finset (Fin n)) (eV : Fin V.card ≃ V) (r : R) :
    r ∈ principalMinorRootFinset (A.submatrix (fun i => (eV i).val) (fun j => (eV j).val)) ↔
      ∃ W : Finset (Fin n), W.Nonempty ∧ W ⊆ V ∧ (matPrincipalCharpoly A W).eval r = 0 := by
  simp only [principalMinorRootFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def]
  refine ⟨fun ⟨U, hUne, hr⟩ => ⟨U.image fun a => (eV a).val, hUne.image _,
      fun x hx => by rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact (eV a).property,
      (matPrincipalCharpoly_submatrix_image A V eV U) ▸ hr⟩,
    fun ⟨W, hWne, hWV, hr⟩ => ?_⟩
  let U : Finset (Fin V.card) := Finset.univ.filter fun a => (eV a).val ∈ W
  refine ⟨U, ?_, ?_⟩
  · rcases hWne with ⟨x, hx⟩
    exact ⟨eV.symm ⟨x, hWV hx⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [Equiv.apply_symm_apply] using hx⟩⟩
  · have himg : U.image (fun a => (eV a).val) = W := by
      ext x
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ha, hax⟩ => hax ▸ ha, fun hx => ⟨eV.symm ⟨x, hWV hx⟩,
        by simpa only [Equiv.apply_symm_apply] using hx, by simp only [Equiv.apply_symm_apply]⟩⟩
    change (matPrincipalCharpoly (A.submatrix (fun i => (eV i).val) (fun j => (eV j).val))
      U).eval r = 0
    rwa [matPrincipalCharpoly_submatrix_image A V eV U, himg]

/-- On a `1 × 1` matrix, `perronFrobeniusRoot` equals its unique entry `A 0 0`. -/
theorem perronFrobeniusRoot_fin_one {R : Type u} [Field R] [LinearOrder R]
    (A : Matrix (Fin 1) (Fin 1) R) :
    perronFrobeniusRoot le_rfl A = A 0 0 := by
  refine le_antisymm ?_ (diag_le_perronFrobeniusRoot le_rfl A 0)
  rcases exists_principalMinor_eval_eq_zero_at_rho le_rfl A with ⟨S, ⟨x, hx⟩, hevS⟩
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
  have hsT : s < T := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hTB : B + 1 < T := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hT_pos : 0 < (matPrincipalCharpoly A S).eval T := by
    rw [eval_matPrincipalCharpoly]
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.submatrix_submatrix]
    change 0 < ((T • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix
      (fun a => (e a).val) (fun b => (e b).val)).det
    refine levy_desplanques_det_pos_of_diag_dom fun i => ?_
    have hrow : ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i,
        |((T • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix (fun a => (e a).val)
          (fun b => (e b).val)) i j| =
        ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, A (e i).val (e j).val :=
      Finset.sum_congr rfl fun j hj => by
        have hne : (e i).val ≠ (e j).val := fun h =>
          (Finset.ne_of_mem_erase hj).symm (e.injective (Subtype.ext h))
        simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hne, smul_eq_mul, mul_zero, zero_sub, abs_neg,
          abs_of_nonneg (hA _ _)]
    have hdiag : ((T • (1 : Matrix (Fin n) (Fin n) R) - A).submatrix (fun a => (e a).val)
        (fun b => (e b).val)) i i = T - A (e i).val (e i).val := by
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hrow, hdiag]
    have hsum_le : A (e i).val (e i).val +
        ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, A (e i).val (e j).val ≤ B := by
      rw [Finset.add_sum_erase Finset.univ (fun j => A (e i).val (e j).val) (Finset.mem_univ i)]
      have h1 : ∑ j : Fin S.card, A (e i).val (e j).val = ∑ j ∈ S, A (e i).val j :=
        (Equiv.sum_comp e fun j : S => A (e i).val j.val).trans
          (Finset.sum_coe_sort S fun j => A (e i).val j)
      rw [h1]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ =>
        hA _ j).trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hA a b)
        (Finset.mem_univ (e i).val))
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · linarith [root_le_perronFrobeniusRoot hn A hSne heq]
  · rcases (Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isRealClosed_polynomial_ivt_and_rolle
        (matPrincipalCharpoly A S)).1 s T hsT.le hlt.le hT_pos.le with ⟨r, hsr, _, hfr⟩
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
    [IsStrictOrderedRing R] (p : Polynomial R) (ρ : R) (h : ∀ s : R, ρ < s → 0 ≤ p.eval s) :
    0 ≤ p.eval ρ := by
  by_contra hneg
  push Not at hneg
  let q : Polynomial R := p.comp (Polynomial.X + Polynomial.C ρ)
  have hq0 : q.eval 0 = p.eval ρ := by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      zero_add]
  have hq_nn : ∀ t : R, 0 < t → 0 ≤ q.eval t := fun t ht => by
    have hev : q.eval t = p.eval (t + ρ) := by
      simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact hev ▸ h (t + ρ) (by linarith)
  let B : R := ∑ k ∈ Finset.range q.natDegree, |q.coeff (k + 1)|
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let t : R := min 1 ((-q.eval 0) / (2 * (B + 1)))
  have htpos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have htB : t * B ≤ (-q.eval 0) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right 1 ((-q.eval 0) / (2 * (B + 1)))) hBnn
    have h1 : B / (B + 1) ≤ 1 := (div_le_one₀ (by linarith)).mpr (by linarith)
    have h2 : (-q.eval 0) / (2 * (B + 1)) * B = ((-q.eval 0) / 2) * (B / (B + 1)) := by
      rw [div_mul_eq_mul_div, div_mul_div_comm]
    have hB_le : (-q.eval 0) / (2 * (B + 1)) * B ≤ (-q.eval 0) / 2 := by
      rw [h2]
      exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (mul_one _)
    linarith
  have hq_expand : q.eval t =
      q.eval 0 + ∑ k ∈ Finset.range q.natDegree, q.coeff (k + 1) * t ^ (k + 1) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one,
      ← Polynomial.coeff_zero_eq_eval_zero, add_comm]
  have hsum_le : ∑ k ∈ Finset.range q.natDegree, q.coeff (k + 1) * t ^ (k + 1) ≤ t * B := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hpow_le : t ^ (k + 1) ≤ t := by
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ htpos.le (min_le_left _ _)) htpos.le).trans_eq
        (mul_one t)
    calc q.coeff (k + 1) * t ^ (k + 1)
        ≤ |q.coeff (k + 1)| * t ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg htpos.le _)
      _ ≤ |q.coeff (k + 1)| * t := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
      _ = t * |q.coeff (k + 1)| := mul_comm _ _
  linarith [hq_nn t htpos]

private theorem adjugate_nonneg_at_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j) :
    ∀ i j : Fin n, 0 ≤ (Matrix.adjugate (perronFrobeniusRoot hn A •
      (1 : Matrix (Fin n) (Fin n) R) - A)) i j := by
  intro i j
  let P : Matrix (Fin n) (Fin n) (Polynomial R) := Matrix.charmatrix A
  let p : Polynomial R := (Matrix.adjugate P) i j
  have hpeval : ∀ s : R, p.eval s =
      (Matrix.adjugate (s • (1 : Matrix (Fin n) (Fin n) R) - A)) i j := fun s => by
    have hmap : P.map (Polynomial.evalRingHom s) = s • (1 : Matrix (Fin n) (Fin n) R) - A :=
      Matrix.ext fun a b => by
        change Polynomial.eval s ((Matrix.charmatrix A) a b) = _
        simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.eval_sub, Polynomial.eval_C,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs
        · simp only [Polynomial.eval_X, mul_one]
        · simp only [Polynomial.eval_zero, mul_zero]
    have hentry := congrFun (congrFun (RingHom.map_adjugate (Polynomial.evalRingHom s) P) i) j
    change p.eval s = (Matrix.adjugate (P.map (Polynomial.evalRingHom s))) i j at hentry
    exact hmap ▸ hentry
  rw [← hpeval (perronFrobeniusRoot hn A)]
  refine poly_eval_nonneg_of_forall_gt p (perronFrobeniusRoot hn A) fun s hs => ?_
  rw [hpeval s]
  rcases resolvent_nonneg_of_gt_rho hn hA hs with ⟨hunit, hinv_nn⟩
  have hdet_pos : 0 < (s • (1 : Matrix (Fin n) (Fin n) R) - A).det := by
    have hpos := principalMinor_eval_pos_of_gt_rho hn hA ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hs
    rwa [matPrincipalCharpoly_univ, Matrix.eval_charpoly, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal] at hpos
  have hadj_eq : Matrix.adjugate (s • (1 : Matrix (Fin n) (Fin n) R) - A) =
      (s • (1 : Matrix (Fin n) (Fin n) R) - A).det •
        (s • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ := by
    have h1 := Matrix.mul_adjugate (s • (1 : Matrix (Fin n) (Fin n) R) - A)
    have h2 := Matrix.nonsing_inv_mul (s • (1 : Matrix (Fin n) (Fin n) R) - A)
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    calc Matrix.adjugate (s • 1 - A)
        = ((s • 1 - A)⁻¹ * (s • 1 - A)) * Matrix.adjugate (s • 1 - A) := by
          rw [h2, Matrix.one_mul]
      _ = (s • 1 - A)⁻¹ * ((s • 1 - A).det • 1) := by rw [Matrix.mul_assoc, h1]
      _ = (s • 1 - A).det • (s • 1 - A)⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [hadj_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg hdet_pos.le (hinv_nn i j)

/-! ### 3. Walks, irreducibility, and minimal zero principal minors -/

private theorem irreducible_exists_pow_lt_n {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : Matrix.IsIrreducible A) (i j : Fin n) :
    ∃ k < n, 0 < (A ^ k) i j := by
  let _ : Quiver (Fin n) := A.toQuiver
  have hnodup : ∀ {a b : Fin n} (p : Quiver.Path a b),
      ∃ q : Quiver.Path a b, q.vertices.Nodup := by
    intro a b p
    induction p with
    | nil => exact ⟨Quiver.Path.nil, by simp only [Quiver.Path.vertices_nil, List.nodup_singleton]⟩
    | @cons c d p' e ih =>
      rcases ih with ⟨q, hq⟩
      by_cases hd : d ∈ q.vertices
      · rcases q.exists_eq_comp_of_mem_vertices hd with ⟨q₁, q₂, rfl⟩
        have hv : (q₁.comp q₂).vertices = q₁.vertices ++ q₂.vertices.tail := by
          have h2 : d :: q₂.vertices.tail = q₂.vertices := by
            simpa only [Quiver.Path.vertices_head_eq] using List.cons_head_tail q₂.vertices_ne_nil
          calc (q₁.comp q₂).vertices
              = q₁.vertices.dropLast ++ (d :: q₂.vertices.tail) := by
                rw [Quiver.Path.vertices_comp, h2]
            _ = (q₁.vertices.dropLast ++ [d]) ++ q₂.vertices.tail := by
                rw [List.append_assoc, List.singleton_append]
            _ = q₁.vertices ++ q₂.vertices.tail := by rw [Quiver.Path.dropLast_append_end_eq]
        exact ⟨q₁, List.Nodup.of_append_left (hv ▸ hq)⟩
      · refine ⟨q.cons e, ?_⟩
        rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append]
        exact ⟨hq, List.nodup_singleton d, fun x hx y hy =>
          by rw [List.mem_singleton.mp hy]; exact fun h => hd (h ▸ hx)⟩
  obtain ⟨p, _⟩ := hA.connected i j
  rcases hnodup p with ⟨q, hq⟩
  have hlt : q.length < n := by
    have hcard : q.vertices.length ≤ Fintype.card (Fin n) := by
      rw [← List.toFinset_card_of_nodup hq]
      exact Finset.card_le_univ _
    rw [Quiver.Path.vertices_length, Fintype.card_fin] at hcard
    omega
  exact ⟨q.length, hlt, (Matrix.pow_apply_pos_iff_nonempty_path hA.nonneg q.length i j).mpr
    ⟨⟨q, rfl⟩⟩⟩

private theorem irreducible_sum_pows_pos {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : Matrix.IsIrreducible A) (i j : Fin n) :
    0 < (∑ k ∈ Finset.range n, A ^ k) i j := by
  rcases irreducible_exists_pow_lt_n hA i j with ⟨k, hkn, hkpos⟩
  rw [Matrix.sum_apply]
  exact lt_of_lt_of_le hkpos (Finset.single_le_sum
    (fun m _ => Matrix.pow_apply_nonneg hA.nonneg m i j) (Finset.mem_range.mpr hkn))

private theorem irreducible_nonneg_eigenvector_pos {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : Matrix.IsIrreducible A) {u : Fin n → R} {mu : R} (hu : ∀ i : Fin n, 0 ≤ u i)
    {i₀ : Fin n} (hi₀ : 0 < u i₀) (heig : A *ᵥ u = mu • u) :
    ∀ i : Fin n, 0 < u i := by
  have hmu_nn : 0 ≤ mu := by
    have hAu_nn : 0 ≤ (A *ᵥ u) i₀ := Cslib.ForMathlib.Matrix.mulVec_nonneg hA.nonneg hu i₀
    rw [heig, Pi.smul_apply, smul_eq_mul] at hAu_nn
    exact nonneg_of_mul_nonneg_left hAu_nn hi₀
  intro i
  let P : Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range n, A ^ k
  have hPu_pos : 0 < (P *ᵥ u) i := lt_of_lt_of_le
    (mul_pos (irreducible_sum_pows_pos hA i i₀) hi₀)
    (Finset.single_le_sum
      (fun r _ => mul_nonneg (irreducible_sum_pows_pos hA i r).le (hu r))
      (Finset.mem_univ i₀))
  have hPu_eq : (P *ᵥ u) i = (∑ k ∈ Finset.range n, mu ^ k) * u i :=
    congrFun (show P *ᵥ u = (∑ k ∈ Finset.range n, mu ^ k) • u by
      simp only [P, Matrix.sum_mulVec, pow_mulVec_of_mulVec_eq_smul heig, Finset.sum_smul]) i
  have hsum_pos : 0 < ∑ k ∈ Finset.range n, mu ^ k :=
    lt_of_lt_of_le (by rw [pow_zero]; exact zero_lt_one)
      (Finset.single_le_sum (fun k _ => pow_nonneg hmu_nn k)
        (Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)))
  exact pos_of_mul_pos_right (hPu_eq ▸ hPu_pos) hsum_pos.le

private theorem irreducible_no_strict_subeigenvector {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    {u : Fin n → R} (hu_nn : ∀ i : Fin n, 0 ≤ u i) (hu_ne : u ≠ 0)
    (hsub : ∀ i : Fin n, perronFrobeniusRoot hn A * u i ≤ (A *ᵥ u) i) :
    A *ᵥ u = perronFrobeniusRoot hn A • u := by
  let ρ := perronFrobeniusRoot hn A
  by_contra hne
  let w : Fin n → R := A *ᵥ u - ρ • u
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i => sub_nonneg.mpr (hsub i)
  have hw_ne : w ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  let P : Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range n, A ^ k
  have hP_pos : ∀ i j : Fin n, 0 < P i j := irreducible_sum_pows_pos hA
  have hAP_comm : A * P = P * A := by
    simp only [P, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (pow_mul_comm' A k).symm
  have hP_pos_vec : ∀ {z : Fin n → R}, (∀ i, 0 ≤ z i) → z ≠ 0 → ∀ i : Fin n, 0 < (P *ᵥ z) i := by
    intro z hznn hzne i
    have hex : ∃ j : Fin n, 0 < z j := by
      by_contra hnone
      push Not at hnone
      exact hzne (funext fun j => le_antisymm (hnone j) (hznn j))
    rcases hex with ⟨j, hj⟩
    exact lt_of_lt_of_le (mul_pos (hP_pos i j) hj)
      (Finset.single_le_sum (fun r _ => mul_nonneg (hP_pos i r).le (hznn r)) (Finset.mem_univ j))
  let y : Fin n → R := P *ᵥ u
  have hy_pos : ∀ i : Fin n, 0 < y i := hP_pos_vec hu_nn hu_ne
  have hAy_gt : ∀ i : Fin n, ρ * y i < (A *ᵥ y) i := fun i => by
    have hvec : A *ᵥ y - ρ • y = P *ᵥ w := by
      dsimp only [y, w]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAP_comm,
        ← Matrix.mulVec_mulVec]
    have hdiff : (A *ᵥ y) i - ρ * y i = (P *ᵥ w) i := congrFun hvec i
    linarith [hP_pos_vec hw_nn hw_ne i]
  rcases Finset.exists_min_image Finset.univ (fun i : Fin n => (A *ᵥ y) i / y i)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ with ⟨i₀, _, hi₀min⟩
  let s : R := (A *ᵥ y) i₀ / y i₀
  have hρs : ρ < s := (lt_div_iff₀ (hy_pos i₀)).mpr (hAy_gt i₀)
  let t : R := (ρ + s) / 2
  rcases resolvent_nonneg_of_gt_rho hn hA.nonneg (by dsimp only [t]; linarith : ρ < t)
    with ⟨hunit, hinv_nn⟩
  have hty_neg : ∀ i : Fin n, ((t • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ y) i ≤ 0 := fun i => by
    have hsy : s * y i ≤ (A *ᵥ y) i := (le_div_iff₀ (hy_pos i)).mp (hi₀min i (Finset.mem_univ i))
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have hts : t < s := by dsimp only [t]; linarith
    nlinarith [hy_pos i]
  have hy_le0 : y ⟨0, hn⟩ ≤ 0 := by
    have hrecover : (t • (1 : Matrix (Fin n) (Fin n) R) - A)⁻¹ *ᵥ
        ((t • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    rw [← hrecover, Matrix.mulVec, dotProduct]
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hinv_nn ⟨0, hn⟩ j) (hty_neg j)
  linarith [hy_pos ⟨0, hn⟩]

private theorem exists_nonneg_subeigenvector_on_min_zero_minor {R : Type u} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, 0 ≤ A i j)
    {T : Finset (Fin n)} (hTne : T.Nonempty)
    (hT0 : (matPrincipalCharpoly A T).eval (perronFrobeniusRoot hn A) = 0)
    (hTmin : ∀ T' : Finset (Fin n), T'.Nonempty → T' ⊂ T →
      0 < (matPrincipalCharpoly A T').eval (perronFrobeniusRoot hn A)) :
    ∃ (u : Fin n → R) (i₀ : Fin n),
      i₀ ∈ T ∧ 0 < u i₀ ∧ (∀ i : Fin n, 0 ≤ u i) ∧ (∀ i : Fin n, i ∉ T → u i = 0) ∧
      ∀ i : Fin n, perronFrobeniusRoot hn A * u i ≤ (A *ᵥ u) i := by
  let ρ := perronFrobeniusRoot hn A
  have hTcard_pos : 1 ≤ T.card := Finset.card_pos.mpr hTne
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let AT : Matrix (Fin T.card) (Fin T.card) R :=
    A.submatrix (fun i => (e i).val) (fun j => (e j).val)
  have hATnn : ∀ i j : Fin T.card, 0 ≤ AT i j := fun i j => hA (e i).val (e j).val
  have hρT_eq : perronFrobeniusRoot hTcard_pos AT = ρ := by
    refine le_antisymm ?_ ?_
    · rcases (mem_principalMinorRootFinset_submatrix A T e _).mp
        (Finset.max'_mem _ (principalMinorRootFinset_nonempty hTcard_pos AT)) with ⟨W, hWne, _, hW⟩
      exact root_le_perronFrobeniusRoot hn A hWne hW
    · exact Finset.le_max' _ ρ
        ((mem_principalMinorRootFinset_submatrix A T e ρ).mpr ⟨T, hTne, Finset.Subset.rfl, hT0⟩)
  let MT : Matrix (Fin T.card) (Fin T.card) R := ρ • 1 - AT
  have hMT_det0 : MT.det = 0 := by
    have h1 := Matrix.eval_charpoly AT ρ
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      show AT = (A.submatrix (fun i : T => i.val) (fun j : T => j.val)).submatrix e e from rfl,
      charpoly_submatrix_equiv e] at h1
    exact h1.symm.trans hT0
  have hadj_nn : ∀ i j : Fin T.card, 0 ≤ (Matrix.adjugate MT) i j := by
    simpa only [MT, hρT_eq] using adjugate_nonneg_at_rho hTcard_pos hATnn
  let i₀ : Fin T.card := ⟨0, hTcard_pos⟩
  have hdiag_pos : 0 < (Matrix.adjugate MT) i₀ i₀ := by
    rw [adjugate_diag_eq_erase_det]
    have heval : (MT.submatrix (fun a : Finset.univ.erase i₀ => a.val)
        (fun b : Finset.univ.erase i₀ => b.val)).det =
        (matPrincipalCharpoly A (T.erase (e i₀).val)).eval ρ := by
      rw [← eval_matPrincipalCharpoly AT (Finset.univ.erase i₀) ρ,
        matPrincipalCharpoly_submatrix_image A T e (Finset.univ.erase i₀),
        Finset.image_erase (fun _ _ h => e.injective (Subtype.ext h))]
      congr 3
      ext x
      exact ⟨fun hx => by rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact (e a).property,
        fun hx => Finset.mem_image.mpr ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _,
          by simp only [Equiv.apply_symm_apply]⟩⟩
    rw [heval]
    rcases eq_or_lt_of_le hTcard_pos with h1 | h2
    · have hemp : T.erase (e i₀).val = ∅ :=
        Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem (e i₀).property]; omega)
      rw [hemp, matPrincipalCharpoly_empty_eval]
      exact zero_lt_one
    · have hT'ne : (T.erase (e i₀).val).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (e i₀).property]; omega)
      exact hTmin _ hT'ne (Finset.erase_ssubset (e i₀).property)
  let uT : Fin T.card → R := fun a => (Matrix.adjugate MT) a i₀
  have hAT_uT : AT *ᵥ uT = ρ • uT := by
    have hmul : MT *ᵥ uT = 0 := funext fun a => by
      have h1 := congrFun (congrFun (Matrix.mul_adjugate MT) a) i₀
      rwa [hMT_det0, zero_smul, Matrix.zero_apply] at h1
    simp only [MT, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (sub_eq_zero.mp hmul).symm
  let u : Fin n → R := fun i => if hi : i ∈ T then uT (e.symm ⟨i, hi⟩) else 0
  have hu_nn : ∀ i : Fin n, 0 ≤ u i := fun i => by
    dsimp only [u]
    split_ifs
    · exact hadj_nn _ i₀
    · exact le_rfl
  refine ⟨u, (e i₀).val, (e i₀).property, ?_, hu_nn, fun i hi => by simp only [u, hi, ↓reduceDIte],
    fun i => ?_⟩
  · simp only [u, (e i₀).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    exact hdiag_pos
  · by_cases hi : i ∈ T
    · have hsum_T : ∑ j ∈ T, A i j * u j = ρ * u i := by
        have h1 : (AT *ᵥ uT) (e.symm ⟨i, hi⟩) = ∑ j ∈ T, A i j * u j := by
          have hcomp := (Equiv.sum_comp e fun j : T => A i j.val * u j.val).trans
            (Finset.sum_coe_sort T fun j => A i j * u j)
          refine (Finset.sum_congr rfl fun j _ => ?_).trans hcomp
          simp only [AT, Matrix.submatrix_apply, Equiv.apply_symm_apply, u, (e j).property,
            ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
        rw [← h1, hAT_uT]
        simp only [Pi.smul_apply, smul_eq_mul, u, hi, ↓reduceDIte]
      rw [← hsum_T, Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        fun j _ _ => mul_nonneg (hA i j) (hu_nn j)
    · simp only [u, hi, ↓reduceDIte, mul_zero]
      exact Cslib.ForMathlib.Matrix.mulVec_nonneg hA hu_nn i

private theorem irreducible_proper_principalMinor_pos_at_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    {S : Finset (Fin n)} (hSne : S.Nonempty) (hSprop : S ≠ Finset.univ) :
    0 < (matPrincipalCharpoly A S).eval (perronFrobeniusRoot hn A) := by
  let ρ := perronFrobeniusRoot hn A
  have hge0 : ∀ T : Finset (Fin n), T.Nonempty → 0 ≤ (matPrincipalCharpoly A T).eval ρ :=
    fun T hTne => poly_eval_nonneg_of_forall_gt (matPrincipalCharpoly A T) ρ fun s hs =>
      (principalMinor_eval_pos_of_gt_rho hn hA.nonneg hTne hs).le
  by_contra hnot
  have hS0 : (matPrincipalCharpoly A S).eval ρ = 0 :=
    le_antisymm (le_of_not_gt hnot) (hge0 S hSne)
  let Bad : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T => T.Nonempty ∧ T ≠ Finset.univ ∧ (matPrincipalCharpoly A T).eval ρ = 0
  have hBad_ne : Bad.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hSprop, hS0⟩⟩
  rcases Finset.exists_min_image Bad Finset.card hBad_ne with ⟨T, hTbad, hTmin⟩
  rcases (Finset.mem_filter.mp hTbad).2 with ⟨hTne, hTprop, hT0⟩
  rcases exists_nonneg_subeigenvector_on_min_zero_minor hn hA.nonneg hTne hT0
      (fun T' hT'ne hT'sub => by
        by_contra hnot'
        have hT'prop : T' ≠ Finset.univ := fun h => hTprop (eq_top_mono hT'sub.le h)
        have hT'0 : (matPrincipalCharpoly A T').eval ρ = 0 :=
          le_antisymm (le_of_not_gt hnot') (hge0 T' hT'ne)
        have hle := hTmin T' (Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'ne, hT'prop, hT'0⟩)
        have hlt := Finset.card_lt_card hT'sub
        omega) with ⟨u, i₀, _, hu_i0_pos, hu_nn, hu_supp, hsub_u⟩
  have hu_ne : u ≠ 0 := ne_zero_of_pos_at hu_i0_pos
  have hAu_eq := irreducible_no_strict_subeigenvector hn hA hu_nn hu_ne hsub_u
  have hnot_all : ∃ j : Fin n, j ∉ T := by
    by_contra hall
    push Not at hall
    exact hTprop (Finset.eq_univ_iff_forall.mpr hall)
  rcases hnot_all with ⟨j₀, hj₀⟩
  rcases (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA j₀ i₀ with ⟨k, _, hkpos⟩
  have hpos_j0 : 0 < ((A ^ k) *ᵥ u) j₀ :=
    lt_of_lt_of_le (mul_pos hkpos hu_i0_pos)
      (Finset.single_le_sum
        (fun r _ => mul_nonneg (Matrix.pow_apply_nonneg hA.nonneg k j₀ r) (hu_nn r))
        (Finset.mem_univ i₀))
  rw [pow_mulVec_of_mulVec_eq_smul hAu_eq k, Pi.smul_apply, smul_eq_mul, hu_supp j₀ hj₀,
    mul_zero] at hpos_j0
  exact lt_irrefl 0 hpos_j0

/-! ### 4. Core irreducible Perron–Frobenius theorems -/

private theorem irreducible_charpoly_eval_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    A.charpoly.eval (perronFrobeniusRoot hn A) = 0 := by
  rcases exists_principalMinor_eval_eq_zero_at_rho hn A with ⟨S, hSne, hevS⟩
  have hSuniv : S = Finset.univ := by
    by_contra hprop
    linarith [irreducible_proper_principalMinor_pos_at_rho hn hA hSne hprop]
  rwa [hSuniv, matPrincipalCharpoly_univ] at hevS

private theorem irreducible_erase_principalMinor_pos_at_rho {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) (i : Fin n) :
    0 < (matPrincipalCharpoly A (Finset.univ.erase i)).eval (perronFrobeniusRoot hn A) := by
  by_cases hn1 : n = 1
  · have hemp : Finset.univ.erase i = ∅ := by
      ext j
      have hij : j = i := Fin.ext (by have := j.isLt; have := i.isLt; omega)
      simp only [Finset.mem_erase, hij, ne_eq, not_true_eq_false, false_and, Finset.notMem_empty]
    rw [hemp, matPrincipalCharpoly_empty_eval]
    exact zero_lt_one
  · have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      omega)
    have hprop : Finset.univ.erase i ≠ Finset.univ := fun h =>
      Finset.notMem_erase i Finset.univ (h.symm ▸ Finset.mem_univ i)
    exact irreducible_proper_principalMinor_pos_at_rho hn hA hne hprop

private theorem irreducible_pos_eigenvector_exists {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    ∃ v : Fin n → R,
      (∀ i : Fin n, 0 < v i) ∧ (∑ i : Fin n, v i = 1) ∧ A *ᵥ v = perronFrobeniusRoot hn A • v := by
  let ρ := perronFrobeniusRoot hn A
  let M : Matrix (Fin n) (Fin n) R := ρ • 1 - A
  have hM_det0 : M.det = 0 := by
    have h1 := Matrix.eval_charpoly A ρ
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
      irreducible_charpoly_eval_rho hn hA] at h1
    exact h1.symm
  have hadj_nn := adjugate_nonneg_at_rho hn hA.nonneg
  let i₀ : Fin n := ⟨0, hn⟩
  have hadj00_pos : 0 < (Matrix.adjugate M) i₀ i₀ := by
    rw [adjugate_diag_eq_erase_det, ← eval_matPrincipalCharpoly]
    exact irreducible_erase_principalMinor_pos_at_rho hn hA i₀
  let u : Fin n → R := fun i => (Matrix.adjugate M) i i₀
  have hu_eig : A *ᵥ u = ρ • u := by
    have hmul : M *ᵥ u = 0 := funext fun i => by
      have h := congrFun (congrFun (Matrix.mul_adjugate M) i) i₀
      rwa [hM_det0, zero_smul, Matrix.zero_apply] at h
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (sub_eq_zero.mp hmul).symm
  have hu_pos : ∀ i : Fin n, 0 < u i :=
    irreducible_nonneg_eigenvector_pos hA (fun r => hadj_nn r i₀) hadj00_pos hu_eig
  have hsum_u_pos : 0 < ∑ i : Fin n, u i :=
    Finset.sum_pos (fun i _ => hu_pos i) ⟨i₀, Finset.mem_univ i₀⟩
  let v : Fin n → R := (∑ i : Fin n, u i)⁻¹ • u
  refine ⟨v, fun i => mul_pos (inv_pos.mpr hsum_u_pos) (hu_pos i), ?_, ?_⟩
  · simp only [v, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hsum_u_pos.ne']
  · dsimp only [v]
    rw [Matrix.mulVec_smul, hu_eig, smul_comm]

private theorem irreducible_eigenspace_one_dim {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    ∀ u w : Fin n → R, A *ᵥ u = perronFrobeniusRoot hn A • u → w ≠ 0 →
      A *ᵥ w = perronFrobeniusRoot hn A • w → ∃ c : R, u = c • w := by
  let ρ := perronFrobeniusRoot hn A
  let M : Matrix (Fin n) (Fin n) R := ρ • 1 - A
  let i₀ : Fin n := ⟨0, hn⟩
  rcases irreducible_pos_eigenvector_exists hn hA with ⟨v, hv_pos, _, hv_eig⟩
  have hspan_v : ∀ z : Fin n → R, A *ᵥ z = ρ • z → z = (z i₀ / v i₀) • v := by
    intro z hz
    let d : Fin n → R := z - (z i₀ / v i₀) • v
    have hd0 : d i₀ = 0 := by
      simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ (hv_pos i₀).ne', sub_self]
    have hMd : M *ᵥ d = 0 := by
      simp only [M, d, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_sub, Matrix.mulVec_smul, hz, hv_eig]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    have hd_zero : d = 0 := by
      let S : Finset (Fin n) := Finset.univ.erase i₀
      let MS : Matrix S S R := M.submatrix (fun a => a.val) (fun b => b.val)
      let dS : S → R := fun a => d a.val
      have hMSdS : MS *ᵥ dS = 0 := funext fun a => by
        have hrow := congrFun hMd a.val
        have hsplit := Finset.add_sum_erase Finset.univ (fun j => M a.val j * d j)
          (Finset.mem_univ i₀)
        rw [hd0, mul_zero, zero_add] at hsplit
        have hsum_eq : (MS *ᵥ dS) a = ∑ j ∈ S, M a.val j * d j :=
          (Finset.sum_attach S fun j => M a.val j * d j)
        rw [hsum_eq, hsplit]
        exact hrow
      have hMS_det : MS.det ≠ 0 := by
        have hpos := irreducible_erase_principalMinor_pos_at_rho hn hA i₀
        rw [eval_matPrincipalCharpoly] at hpos
        exact hpos.ne'
      have hdS0 : dS = 0 := by
        by_contra hne
        exact hMS_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨dS, hne, hMSdS⟩)
      funext i
      by_cases hi : i = i₀
      · exact hi ▸ hd0
      · exact congrFun hdS0 ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    exact sub_eq_zero.mp hd_zero
  intro u w hu hwne hw
  have hueq := hspan_v u hu
  have hweq := hspan_v w hw
  have hw0 : w i₀ ≠ 0 := fun h0 => hwne (by rw [hweq, h0, zero_div, zero_smul])
  refine ⟨u i₀ / w i₀, ?_⟩
  have hcoef : u i₀ / v i₀ = (u i₀ / w i₀) * (w i₀ / v i₀) := by field_simp [hw0, (hv_pos i₀).ne']
  calc u = (u i₀ / v i₀) • v := hueq
    _ = ((u i₀ / w i₀) * (w i₀ / v i₀)) • v := by rw [hcoef]
    _ = (u i₀ / w i₀) • ((w i₀ / v i₀) • v) := (smul_smul _ _ _).symm
    _ = (u i₀ / w i₀) • w := by rw [← hweq]

/-- The algebraic Perron–Frobenius root is invariant under matrix transposition. -/
theorem perronFrobeniusRoot_transpose {R : Type u} [Field R] [LinearOrder R]
    {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    perronFrobeniusRoot hn Aᵀ = perronFrobeniusRoot hn A := by
  have hfin : principalMinorRootFinset Aᵀ = principalMinorRootFinset A := by
    unfold principalMinorRootFinset
    exact Finset.biUnion_congr rfl fun S _ => by
      have hpoly : matPrincipalCharpoly Aᵀ S = matPrincipalCharpoly A S :=
        Matrix.charpoly_transpose (A.submatrix (fun i : S => i.val) (fun j : S => j.val))
      rw [hpoly]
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
  let ρ := perronFrobeniusRoot hn A
  have hρ_nn : 0 ≤ ρ := perronFrobeniusRoot_nonneg hn hA.nonneg
  refine ⟨irreducible_charpoly_eval_rho hn hA, ?_, ?_⟩
  · rcases eq_or_lt_of_le hn with rfl | hn2
    · obtain ⟨p, hp⟩ := hA.connected 0 0
      cases p with
      | nil => exact absurd hp (lt_irrefl 0)
      | @cons b _ _ e =>
        have h00 : 0 < A 0 0 := Subsingleton.elim b 0 ▸ e.down
        exact lt_of_lt_of_le h00 (diag_le_perronFrobeniusRoot hn A 0)
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
      have hrow_pos : ∀ i : Fin n, 0 < (A *ᵥ (fun _ => 1)) i := fun i => by
        obtain ⟨j, hj⟩ := hA.exists_pos i
        exact lt_of_lt_of_le (by simpa only [mul_one] using hj)
          (Finset.single_le_sum (f := fun r : Fin n => A i r * 1)
            (fun r _ => (mul_one (A i r)).symm ▸ hA.nonneg i r) (Finset.mem_univ j))
      rcases irreducible_pos_eigenvector_exists hn hA.transpose with ⟨w, hw_pos, _, hw_eig⟩
      rw [perronFrobeniusRoot_transpose hn A] at hw_eig
      have hdot_pos : 0 < dotProduct w (A *ᵥ (fun _ => 1)) :=
        Finset.sum_pos (fun i _ => mul_pos (hw_pos i) (hrow_pos i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hwx_pos : 0 < dotProduct w (fun _ => 1) :=
        Finset.sum_pos (fun i _ => by simpa only [mul_one] using hw_pos i)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hdot_eq : dotProduct w (A *ᵥ (fun _ => 1)) = ρ * dotProduct w (fun _ => 1) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw_eig, smul_dotProduct,
          smul_eq_mul]
      exact pos_of_mul_pos_left (hdot_eq ▸ hdot_pos) hwx_pos.le
  · intro s hs
    rcases resolvent_nonneg_of_gt_rho hn hA.nonneg hs with ⟨hunit, hinv_nn⟩
    refine ⟨hunit, fun i j => ?_⟩
    let B : Matrix (Fin n) (Fin n) R := (s • 1 - A)⁻¹
    have hs_pos : 0 < s := lt_of_le_of_lt hρ_nn hs
    have hBs : s • B = 1 + A * B := by
      have hmul := Matrix.mul_nonsing_inv (s • (1 : Matrix (Fin n) (Fin n) R) - A)
        ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hmul
      exact eq_add_of_sub_eq hmul
    have hstep_le : ∀ k : ℕ, ∀ a b : Fin n, (A ^ k * B) a b ≤ s ^ k * B a b := by
      intro k
      induction k with
      | zero => exact fun a b => by simp only [pow_zero, one_mul, le_refl]
      | succ k ih =>
        intro a b
        rw [pow_succ', Matrix.mul_assoc]
        have h1 : (A * (A ^ k * B)) a b ≤ s ^ k * (A * B) a b := by
          have h2 : s ^ k * (A * B) a b = (A * (s ^ k • B)) a b := by
            rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          rw [h2, Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (ih r b) (hA.nonneg a r)
        have h3 : (A * B) a b ≤ s * B a b := by
          have h := congrFun (congrFun hBs a) b
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h
          have h1_nn : (0 : R) ≤ (1 : Matrix (Fin n) (Fin n) R) a b :=
            pow_zero A ▸ Matrix.pow_apply_nonneg hA.nonneg 0 a b
          linarith
        calc (A * (A ^ k * B)) a b
            ≤ s ^ k * (A * B) a b := h1
          _ ≤ s ^ k * (s * B a b) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hs_pos.le k)
          _ = s ^ (k + 1) * B a b := by rw [pow_succ', mul_assoc, mul_left_comm]
    have hBjj : 0 < B j j := by
      have h := congrFun (congrFun hBs j) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul] at h
      have hAB_nn : 0 ≤ (A * B) j j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun r _ => mul_nonneg (hA.nonneg j r) (hinv_nn r j)
      exact pos_of_mul_pos_right (by linarith : 0 < s * B j j) hs_pos.le
    rcases (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).mp hA i j with ⟨k, _, hkpos⟩
    have hAB_pos : 0 < (A ^ k * B) i j := by
      rw [Matrix.mul_apply]
      exact lt_of_lt_of_le (mul_pos hkpos hBjj)
        (Finset.single_le_sum
          (fun r _ => mul_nonneg (Matrix.pow_apply_nonneg hA.nonneg k i r) (hinv_nn r j))
          (Finset.mem_univ j))
    exact pos_of_mul_pos_right (lt_of_lt_of_le hAB_pos (hstep_le k i j)) (pow_nonneg hs_pos.le k)

/-- **Perron–Frobenius (1907/1912) Unique Normalized Positive Eigenvector (`∃!`):** every
irreducible nonnegative matrix over a real-closed ordered field has a unique strictly positive
right eigenvector `v` normalized by `∑ i, v i = 1` for `perronFrobeniusRoot hn A`. -/
theorem perron_frobenius_irreducible_eigenvector_existsUnique {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A) :
    ∃! v : Fin n → R,
      (∀ i : Fin n, 0 < v i) ∧ (∑ i : Fin n, v i = 1) ∧ A *ᵥ v = perronFrobeniusRoot hn A • v := by
  rcases irreducible_pos_eigenvector_exists hn hA with ⟨v, hv_pos, hv_sum, hv_eig⟩
  have hv_ne : v ≠ 0 := ne_zero_of_pos_at (hv_pos ⟨0, hn⟩)
  refine ⟨v, ⟨hv_pos, hv_sum, hv_eig⟩, fun v' ⟨_, hv'sum, hv'eig⟩ => ?_⟩
  rcases irreducible_eigenspace_one_dim hn hA v' v hv'eig hv_ne hv_eig with ⟨c, rfl⟩
  have hc : c = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv_sum, mul_one] using hv'sum
  rw [hc, one_smul]

/-- **Perron–Frobenius (1907/1912) Uniqueness of Nonnegative Eigenvalue:** for an irreducible
nonnegative matrix `A` over any linearly ordered field `R`, `perronFrobeniusRoot hn A` is the only
eigenvalue admitting a nonzero nonnegative eigenvector. -/
theorem perron_frobenius_irreducible_nonneg_eigenvalue_eq {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : Matrix.IsIrreducible A)
    {u : Fin n → R} {mu : R} (hu : ∀ i : Fin n, 0 ≤ u i) (hune : u ≠ 0)
    (heig : A *ᵥ u = mu • u) :
    mu = perronFrobeniusRoot hn A := by
  have hex : ∃ i₀ : Fin n, 0 < u i₀ := by
    by_contra hnone
    push Not at hnone
    exact hune (funext fun j => le_antisymm (hnone j) (hu j))
  rcases hex with ⟨i₀, hi₀_pos⟩
  have hu_pos : ∀ i : Fin n, 0 < u i :=
    irreducible_nonneg_eigenvector_pos hA hu hi₀_pos heig
  have hmu_le : mu ≤ perronFrobeniusRoot hn A := by
    have hker : (mu • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ u = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
    have hdet0 : (mu • (1 : Matrix (Fin n) (Fin n) R) - A).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hune, hker⟩
    have hroot : (matPrincipalCharpoly A Finset.univ).eval mu = 0 := by
      rw [matPrincipalCharpoly_univ, Matrix.eval_charpoly, Matrix.scalar_apply,
        ← Matrix.smul_one_eq_diagonal, hdet0]
    exact root_le_perronFrobeniusRoot hn A ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hroot
  refine le_antisymm hmu_le (le_of_not_gt fun hlt => ?_)
  let ρ := perronFrobeniusRoot hn A
  have hstrict : ∀ i : Fin n, 0 < ((ρ • (1 : Matrix (Fin n) (Fin n) R) - A) *ᵥ u) i := fun i => by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ← sub_mul]
    exact mul_pos (sub_pos.mpr hlt) (hu_pos i)
  rcases exists_principalMinor_eval_eq_zero_at_rho hn A with ⟨S, _, hevS⟩
  have hZ := smul_one_sub_offDiag_nonpos hA.nonneg ρ
  have hpos := fiedler_ptak_mMatrix_principal_det_pos hZ
    ((fiedler_ptak_mMatrix_sylvester_iff hZ).mp ⟨u, hu_pos, hstrict⟩) S
  rw [eval_matPrincipalCharpoly] at hevS
  linarith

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
  have hnot_sq : ¬ ((Polynomial.X - Polynomial.C ρ) ^ 2 ∣ A.charpoly) := by
    rintro ⟨q, hq⟩
    have hderiv0 : A.charpoly.derivative.eval ρ = 0 := by
      rw [hq, sq, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, mul_zero, add_zero]
    linarith
  exact ⟨hderiv_pos, hnot_sq, irreducible_eigenspace_one_dim hn hA⟩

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
  let ρ := perronFrobeniusRoot hn A
  let ratios := (Finset.univ : Finset (Fin n)).image fun i => (A *ᵥ x) i / x i
  let hne : ratios.Nonempty := ⟨(A *ᵥ x) ⟨0, hn⟩ / x ⟨0, hn⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rcases irreducible_pos_eigenvector_exists hn hA.transpose with ⟨w, hw_pos, _, hw_eig⟩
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
  have hrmin_le : ratios.min' hne ≤ ρ := le_of_mul_le_mul_right (by
    rw [← hdot_A, dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hmin_le i) (hw_pos i).le) hwx_pos
  have hρ_le : ρ ≤ ratios.max' hne := le_of_mul_le_mul_right (by
    rw [← hdot_A, dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hmax_ge i) (hw_pos i).le) hwx_pos
  have heq_of_le : ∀ (a b : Fin n → R), (∀ i, a i ≤ b i) →
      dotProduct w a = dotProduct w b → a = b := fun a b hab hdot => by
    have hsum0 : ∑ i : Fin n, w i * (b i - a i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hdot.symm
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hw_pos i).le (sub_nonneg.mpr (hab i))).mp hsum0
    exact funext fun i => (sub_eq_zero.mp
      ((mul_eq_zero.mp (hall0 i (Finset.mem_univ i))).resolve_left (hw_pos i).ne')).symm
  have hratio_of_eig : A *ᵥ x = ρ • x → ∀ y ∈ ratios, y = ρ := fun heig y hy => by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    rw [heig, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ ρ (hx i).ne']
  refine ⟨hrmin_le, hρ_le, ⟨fun heq => ?_, fun heig => ?_⟩, ⟨fun heq => ?_, fun heig => ?_⟩⟩
  · exact (heq_of_le (ρ • x) (A *ᵥ x)
      (fun i => by simpa only [ratios, ρ, Pi.smul_apply, smul_eq_mul, heq] using hmin_le i)
      (by rw [dotProduct_smul, smul_eq_mul, hdot_A])).symm
  · exact le_antisymm hrmin_le
      (Finset.le_min' ratios hne ρ fun y hy => (hratio_of_eig heig y hy).ge)
  · exact heq_of_le (A *ᵥ x) (ρ • x)
      (fun i => by simpa only [ratios, ρ, Pi.smul_apply, smul_eq_mul, heq] using hmax_ge i)
      (by rw [dotProduct_smul, smul_eq_mul, hdot_A])
  · exact le_antisymm (Finset.max'_le ratios hne ρ fun y hy => (hratio_of_eig heig y hy).le) hρ_le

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
  rcases irreducible_pos_eigenvector_exists hn hA with ⟨v, hv_pos, _, hv_eig⟩
  let P : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (v i)⁻¹ * A i j * v j
  have hP_nn : ∀ i j : Fin n, 0 ≤ P i j := fun i j =>
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hv_pos i).le) (hA.nonneg i j)) (hv_pos j).le
  have hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = ρ := fun i => by
    have hsum : ∑ j : Fin n, P i j = (v i)⁻¹ * (A *ᵥ v) i := by
      simp only [P, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, hv_eig, Pi.smul_apply, smul_eq_mul, mul_comm ρ, ← mul_assoc,
      inv_mul_cancel₀ (hv_pos i).ne', one_mul]
  have hP_charpoly : P.charpoly = A.charpoly := by
    let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal v
    let Dinv : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i => (v i)⁻¹
    have hDD' : D * Dinv = 1 := Matrix.ext fun i j => by
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
        mul_inv_cancel₀ (hv_pos i).ne']
    have hP_conj : P = Dinv * A * D := Matrix.ext fun i j => by
      simp only [P, D, Dinv, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hP_conj, Matrix.charpoly_mul_comm (Dinv * A) D, ← Matrix.mul_assoc, hDD', Matrix.one_mul]
  rw [← hP_charpoly, ← Matrix.charpoly_map P (algebraMap R (QuadraticAlgebra R (-1) 0)),
    Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hmu
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hmu with ⟨y, hyne, hPy⟩
  rcases exists_max_quadraticNegOne_norm hyne with ⟨i₀, hyi₀_ne, hnorm_pos, hi₀max⟩
  let u : Fin n → QuadraticAlgebra R (-1) 0 := fun j => y j * (y i₀)⁻¹
  have hui₀ : u i₀ = 1 := mul_inv_cancel₀ hyi₀_ne
  have hu_le1 : ∀ j : Fin n, QuadraticAlgebra.norm (u j) ≤ 1 := fun j => by
    have hinv : QuadraticAlgebra.norm (y i₀)⁻¹ = (QuadraticAlgebra.norm (y i₀))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hyi₀_ne, map_one])
    rw [show u j = y j * (y i₀)⁻¹ from rfl, map_mul, hinv, ← div_eq_mul_inv, div_le_one₀ hnorm_pos]
    exact hi₀max j
  have hmu_eq : mu = ∑ j : Fin n, algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hPy
    have h1 : mu * y i₀ =
        ∑ j : Fin n, algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * y j :=
      sub_eq_zero.mp (congrFun hPy i₀)
    calc mu = (mu * y i₀) * (y i₀)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hyi₀_ne, mul_one]
      _ = (∑ j : Fin n, algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * y j) * (y i₀)⁻¹ := by
        rw [h1]
      _ = ∑ j : Fin n, algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hzr : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      QuadraticAlgebra.norm (algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ j) * u j) ≤
        P i₀ j ^ 2 := fun j _ => by
    rw [map_mul, QuadraticAlgebra.norm_algebraMap]
    exact (mul_le_mul_of_nonneg_left (hu_le1 j) (sq_nonneg _)).trans_eq (mul_one _)
  have hnorm_le : QuadraticAlgebra.norm mu ≤ ρ ^ 2 := by
    rw [hmu_eq, ← hP_row i₀]
    exact quadraticNegOne_norm_sum_le Finset.univ _ (fun j => P i₀ j) (fun j _ => hP_nn i₀ j) hzr
  refine ⟨hnorm_le, fun hApos hmu_ne => lt_of_le_of_ne hnorm_le fun hnorm_eq => hmu_ne ?_⟩
  have hP_pos : ∀ j : Fin n, 0 < P i₀ j := fun j =>
    mul_pos (mul_pos (inv_pos.mpr (hv_pos i₀)) (hApos i₀ j)) (hv_pos j)
  have hu_one : ∀ j : Fin n, u j = 1 := fun j => by
    have hdot := quadraticNegOne_norm_sum_eq_pair_dot (s := Finset.univ)
      (zs := fun k => algebraMap R (QuadraticAlgebra R (-1) 0) (P i₀ k) * u k)
      (rs := fun k => P i₀ k) (fun k _ => hP_nn i₀ k) hzr
      (by rw [← hmu_eq, hP_row i₀]; exact hnorm_eq) (Finset.mem_univ j) (Finset.mem_univ i₀)
    simp only [← Algebra.smul_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
      smul_eq_mul, hui₀, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hdot
    have hfac : P i₀ j * P i₀ i₀ * (1 - (u j).re) = 0 := by linarith
    have hre1 : (u j).re = 1 := by
      linarith [(mul_eq_zero.mp hfac).resolve_left (mul_pos (hP_pos j) (hP_pos i₀)).ne']
    have hle1 := hu_le1 j
    rw [QuadraticAlgebra.norm_def, hre1] at hle1
    have him0 : (u j).im = 0 := by nlinarith [sq_nonneg (u j).im]
    exact QuadraticAlgebra.ext hre1 him0
  rw [hmu_eq]
  simp_rw [hu_one, mul_one]
  rw [← map_sum, hP_row i₀]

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
  let ρB := perronFrobeniusRoot hn B
  rcases irreducible_pos_eigenvector_exists hn hA with ⟨v, hv_pos, _, hv_eig⟩
  have hBv_le : ∀ i : Fin n, (B *ᵥ v) i ≤ ρA * v i := fun i => by
    have h1 : (B *ᵥ v) i ≤ (A *ᵥ v) i := by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (hv_pos j).le
    rwa [hv_eig, Pi.smul_apply, smul_eq_mul] at h1
  have hρB_le : ρB ≤ ρA := by
    by_contra hgt
    push Not at hgt
    rcases exists_principalMinor_eval_eq_zero_at_rho hn B with ⟨S, _, hevS⟩
    have hstrict_v : ∀ i : Fin n, 0 < ((ρB • (1 : Matrix (Fin n) (Fin n) R) - B) *ᵥ v) i :=
      fun i => by
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, sub_pos]
        exact lt_of_le_of_lt (hBv_le i) (mul_lt_mul_of_pos_right hgt (hv_pos i))
    have hZB := smul_one_sub_offDiag_nonpos hB0 ρB
    have hpos := fiedler_ptak_mMatrix_principal_det_pos hZB
      ((fiedler_ptak_mMatrix_sylvester_iff hZB).mp ⟨v, hv_pos, hstrict_v⟩) S
    rw [eval_matPrincipalCharpoly] at hevS
    linarith
  refine lt_of_le_of_ne hρB_le fun hρ_eq => ?_
  rcases exists_principalMinor_eval_eq_zero_at_rho hn B with ⟨S₀, hS₀ne, hS₀0_B⟩
  let ZeroS : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun T => T.Nonempty ∧ (matPrincipalCharpoly B T).eval ρA = 0
  have hZeroS_ne : ZeroS.Nonempty := ⟨S₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ S₀, hS₀ne, by simpa only [ρA, hρ_eq] using hS₀0_B⟩⟩
  rcases Finset.exists_min_image ZeroS Finset.card hZeroS_ne with ⟨T, hTmem, hTmin⟩
  rcases (Finset.mem_filter.mp hTmem).2 with ⟨hTne, hT0⟩
  rcases exists_nonneg_subeigenvector_on_min_zero_minor hn hB0 hTne (hρ_eq.symm ▸ hT0)
      (fun T' hT'ne hT'sub => by
        have hge0 : 0 ≤ (matPrincipalCharpoly B T').eval ρB :=
          poly_eval_nonneg_of_forall_gt (matPrincipalCharpoly B T') ρB fun s hs =>
            (principalMinor_eval_pos_of_gt_rho hn hB0 hT'ne hs).le
        refine lt_of_le_of_ne hge0 (Ne.symm fun h0 => ?_)
        have hle := hTmin T' (Finset.mem_filter.mpr
          ⟨Finset.mem_univ T', hT'ne, by simpa only [ρA, ρB, hρ_eq] using h0⟩)
        have hlt := Finset.card_lt_card hT'sub
        omega) with ⟨u, i₀, _, hu_i0_pos, hu_nn, _, hsub_B_raw⟩
  have hsub_B : ∀ i : Fin n, ρA * u i ≤ (B *ᵥ u) i := fun i => by
    simpa only [ρA, hρ_eq] using hsub_B_raw i
  have hu_ne : u ≠ 0 := ne_zero_of_pos_at hu_i0_pos
  have hsub_A : ∀ i : Fin n, ρA * u i ≤ (A *ᵥ u) i := fun i => by
    refine (hsub_B i).trans ?_
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (hu_nn j)
  have hAu_eq : A *ᵥ u = ρA • u := irreducible_no_strict_subeigenvector hn hA hu_nn hu_ne hsub_A
  have hv_ne : v ≠ 0 := ne_zero_of_pos_at (hv_pos ⟨0, hn⟩)
  rcases irreducible_eigenspace_one_dim hn hA u v hAu_eq hv_ne hv_eig with ⟨c, rfl⟩
  have hc_pos : 0 < c := pos_of_mul_pos_left hu_i0_pos (hv_pos i₀).le
  have hex_lt : ∃ i j : Fin n, B i j < A i j := by
    by_contra hnone
    push Not at hnone
    exact hne (Matrix.ext fun i j => le_antisymm (hBA i j) (hnone i j))
  rcases hex_lt with ⟨i₁, j₁, hlt⟩
  have hstrict_i1 : (B *ᵥ (c • v)) i₁ < (A *ᵥ (c • v)) i₁ :=
    Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_right (hBA i₁ j) (mul_pos hc_pos (hv_pos j)).le)
      ⟨j₁, Finset.mem_univ j₁, mul_lt_mul_of_pos_right hlt (mul_pos hc_pos (hv_pos j₁))⟩
  have h1 := hsub_B i₁
  rw [hAu_eq] at hstrict_i1
  simp only [Pi.smul_apply, smul_eq_mul] at h1 hstrict_i1
  linarith

/-! ### 6. General nonnegative Perron root theorem (reducible and irreducible) -/

private theorem matPrincipalCharpoly_block_split {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {S : Finset (Fin n)}
    (hzero : ∀ a ∈ S, ∀ b ∈ Sᶜ, A a b = 0) (T : Finset (Fin n)) :
    matPrincipalCharpoly A T =
      matPrincipalCharpoly A (T ∩ S) * matPrincipalCharpoly A (T ∩ Sᶜ) := by
  let e : (T ∩ S : Finset (Fin n)) ⊕ (T ∩ Sᶜ : Finset (Fin n)) ≃ T :=
    { toFun := Sum.elim
        (fun a => ⟨a.val, (Finset.mem_inter.mp a.property).1⟩)
        (fun b => ⟨b.val, (Finset.mem_inter.mp b.property).1⟩)
      invFun := fun x =>
        if hx : x.val ∈ S then Sum.inl ⟨x.val, Finset.mem_inter.mpr ⟨x.property, hx⟩⟩
        else Sum.inr ⟨x.val, Finset.mem_inter.mpr ⟨x.property, Finset.mem_compl.mpr hx⟩⟩
      left_inv := fun z => by
        cases z with
        | inl a => simp only [Sum.elim_inl, (Finset.mem_inter.mp a.property).2, ↓reduceDIte]
        | inr b =>
          have hnot : b.val ∉ S := Finset.mem_compl.mp (Finset.mem_inter.mp b.property).2
          simp only [Sum.elim_inr, hnot, ↓reduceDIte]
      right_inv := fun x => by
        by_cases hx : x.val ∈ S
        · simp only [hx, ↓reduceDIte, Sum.elim_inl]
        · simp only [hx, ↓reduceDIte, Sum.elim_inr] }
  let CT : Matrix (T ∩ Sᶜ : Finset (Fin n)) (T ∩ S : Finset (Fin n)) R :=
    A.submatrix (fun i => i.val) (fun j => j.val)
  have hblocks : (A.submatrix (fun i : T => i.val) (fun j : T => j.val)).submatrix e e =
      Matrix.fromBlocks (A.submatrix (fun i : (T ∩ S : Finset (Fin n)) => i.val)
        (fun j : (T ∩ S : Finset (Fin n)) => j.val)) 0 CT
        (A.submatrix (fun i : (T ∩ Sᶜ : Finset (Fin n)) => i.val)
          (fun j : (T ∩ Sᶜ : Finset (Fin n)) => j.val)) :=
    Matrix.ext fun x y => by
      cases x with
      | inl a =>
        cases y with
        | inl b => rfl
        | inr b =>
          exact hzero _ (Finset.mem_inter.mp a.property).2 _ (Finset.mem_inter.mp b.property).2
      | inr a => cases y <;> rfl
  rw [matPrincipalCharpoly, ← charpoly_submatrix_equiv e _, hblocks]
  exact Matrix.charpoly_fromBlocks_zero₁₂ _ CT _

private theorem exists_reducible_block_partition {R : Type u} [Ring R] [LinearOrder R]
    {n : ℕ} (hn2 : 2 ≤ n) {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hnot : ¬ Matrix.IsIrreducible A) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ Sᶜ, A a b = 0 := by
  let _ : Quiver (Fin n) := A.toQuiver
  have hnot_sc : ¬ Quiver.IsStronglyConnected (Fin n) := fun hsc => by
    obtain ⟨p⟩ := hsc ⟨0, by omega⟩ ⟨1, by omega⟩
    cases p with
    | cons _ e => exact hnot ⟨hA, hsc.isSStronglyConnected_of_hom e⟩
  simp only [Quiver.IsStronglyConnected, not_forall, not_nonempty_iff] at hnot_sc
  rcases hnot_sc with ⟨i₀, j₀, hemp⟩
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
      principalMinorRootFinset A₁ ∪ principalMinorRootFinset A₂ := by
    ext r
    rw [Finset.mem_union, mem_principalMinorRootFinset_submatrix A S eS r,
      mem_principalMinorRootFinset_submatrix A Sᶜ eSc r, principalMinorRootFinset,
      Finset.mem_biUnion]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def]
    constructor
    · rintro ⟨T, _, hr⟩
      change (matPrincipalCharpoly A T).eval r = 0 at hr
      rw [matPrincipalCharpoly_block_split A hzero T, Polynomial.eval_mul, mul_eq_zero] at hr
      have hne_of_zero : ∀ W : Finset (Fin n),
          (matPrincipalCharpoly A W).eval r = 0 → W.Nonempty := fun W hW =>
        Finset.ne_empty_iff_nonempty.mp fun hemp =>
          one_ne_zero ((hemp ▸ hW).symm.trans (matPrincipalCharpoly_empty_eval A r)).symm
      exact hr.imp
        (fun h1 => ⟨T ∩ S, hne_of_zero _ h1, Finset.inter_subset_right, h1⟩)
        (fun h2 => ⟨T ∩ Sᶜ, hne_of_zero _ h2, Finset.inter_subset_right, h2⟩)
    · rintro (⟨W, hWne, _, hr⟩ | ⟨W, hWne, _, hr⟩) <;> exact ⟨W, hWne, hr⟩
  unfold perronFrobeniusRoot
  simp_rw [hfin]
  exact Finset.max'_union (principalMinorRootFinset_nonempty hSpos A₁)
    (principalMinorRootFinset_nonempty hScpos A₂)

private theorem lift_block_eigenvector {R : Type u} [CommRing R] [PartialOrder R] {n m₁ m₂ : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {A₁ : Matrix (Fin m₁) (Fin m₁) R}
    {C : Matrix (Fin m₂) (Fin m₁) R} {A₂ : Matrix (Fin m₂) (Fin m₂) R}
    (e : Fin m₁ ⊕ Fin m₂ ≃ Fin n) (hblocks : A.submatrix e e = Matrix.fromBlocks A₁ 0 C A₂)
    {ρ : R} {u₁ : Fin m₁ → R} {u₂ : Fin m₂ → R} (hne : u₁ ≠ 0 ∨ u₂ ≠ 0)
    (hnn₁ : ∀ a, 0 ≤ u₁ a) (hnn₂ : ∀ b, 0 ≤ u₂ b)
    (heig₁ : A₁ *ᵥ u₁ = ρ • u₁) (heig₂ : C *ᵥ u₁ + A₂ *ᵥ u₂ = ρ • u₂) :
    ∃ v : Fin n → R, v ≠ 0 ∧ (∀ x : Fin n, 0 ≤ v x) ∧ A *ᵥ v = ρ • v := by
  let v : Fin n → R := fun x => Sum.elim u₁ u₂ (e.symm x)
  have hv_comp : v ∘ e = Sum.elim u₁ u₂ := funext fun z => by
    simp only [Function.comp_apply, v, Equiv.symm_apply_apply]
  refine ⟨v, fun h0 => ?_, fun x => ?_, ?_⟩
  · rcases hne with h1 | h2
    · exact h1 (funext fun a => by
        simpa only [v, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply] using
          congrFun h0 (e (Sum.inl a)))
    · exact h2 (funext fun b => by
        simpa only [v, Equiv.symm_apply_apply, Sum.elim_inr, Pi.zero_apply] using
          congrFun h0 (e (Sum.inr b)))
  · dsimp only [v]
    cases e.symm x with
    | inl a => exact hnn₁ a
    | inr b => exact hnn₂ b
  · have hvec_e : (A.submatrix e e) *ᵥ (v ∘ e) = ρ • (v ∘ e) := by
      rw [hblocks, hv_comp, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, heig₁, heig₂]
      exact funext fun z => by cases z <;> rfl
    refine funext fun x => ?_
    have hmul : ((A.submatrix e e) *ᵥ (v ∘ e)) (e.symm x) = (A *ᵥ v) x := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
        Equiv.apply_symm_apply]
      exact Equiv.sum_comp e fun y => A x y * v y
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply, hmul] using
      congrFun hvec_e (e.symm x)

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
    · have hchar : A.charpoly = Polynomial.X - Polynomial.C (A 0 0) := by
        rw [← matPrincipalCharpoly_univ, Finset.univ_unique, Fin.default_eq_zero,
          matPrincipalCharpoly_singleton]
      rw [perronFrobeniusRoot_fin_one A]
      refine ⟨hA 0 0, by simp only [hchar, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self],
        ⟨fun _ => 1, ne_zero_of_pos_at (i := 0) zero_lt_one, fun _ => zero_le_one,
          funext fun i => by
            rw [Subsingleton.elim i 0]
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul,
              mul_one]⟩,
        fun mu hmu => by
          rw [hchar, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hmu
          rw [hmu, QuadraticAlgebra.norm_algebraMap]⟩
    · by_cases hirr : Matrix.IsIrreducible A
      · rcases irreducible_pos_eigenvector_exists hn hirr with ⟨v, hv_pos, _, hv_eig⟩
        exact ⟨perronFrobeniusRoot_nonneg hn hA, irreducible_charpoly_eval_rho hn hirr,
          ⟨v, ne_zero_of_pos_at (hv_pos ⟨0, hn⟩), fun i => (hv_pos i).le, hv_eig⟩,
          fun mu hmu => (irreducible_spectral_dominance_and_gap hn hirr hmu).1⟩
      · rcases exists_reducible_block_partition hn2 hA hirr with ⟨S, hSne, hScne, hzero_block⟩
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
        have hScpos : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hScne
        have hcard_add : S.card + Sᶜ.card = n := by
          simpa only [Fintype.card_fin] using Finset.card_add_card_compl S
        let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
        let eSc : Fin Sᶜ.card ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
        let A₁ := A.submatrix (fun i => (eS i).val) (fun j => (eS j).val)
        let A₂ := A.submatrix (fun i => (eSc i).val) (fun j => (eSc j).val)
        let C := A.submatrix (fun i => (eSc i).val) (fun j => (eS j).val)
        let eSum : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin n :=
          ((eS.sumCongr eSc).trans ((Equiv.refl _).sumCongr
            (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ S))
        have hblocks : A.submatrix eSum eSum = Matrix.fromBlocks A₁ 0 C A₂ :=
          Matrix.ext fun x y => by
            cases x with
            | inl a =>
              cases y with
              | inl b => rfl
              | inr b => exact hzero_block _ (eS a).property _ (eSc b).property
            | inr a => cases y <;> rfl
        have hchar_split : A.charpoly = A₁.charpoly * A₂.charpoly := by
          rw [← charpoly_submatrix_equiv eSum A, hblocks]
          exact Matrix.charpoly_fromBlocks_zero₁₂ A₁ C A₂
        let ρ₁ := perronFrobeniusRoot hSpos A₁
        let ρ₂ := perronFrobeniusRoot hScpos A₂
        have hρ_eq_max : perronFrobeniusRoot hn A = max ρ₁ ρ₂ :=
          perronFrobeniusRoot_eq_max_of_block_zero hn A hSpos hScpos hzero_block eS eSc
        have ⟨hρ₁nn, hchar₁, ⟨v₁, hv₁ne, hv₁nn, hv₁eig⟩, hdom₁⟩ :=
          ih S.card (by omega) hSpos (A := A₁) (fun _ _ => hA _ _)
        have ⟨hρ₂nn, hchar₂, ⟨v₂, hv₂ne, hv₂nn, hv₂eig⟩, hdom₂⟩ :=
          ih Sᶜ.card (by omega) hScpos (A := A₂) (fun _ _ => hA _ _)
        refine ⟨perronFrobeniusRoot_nonneg hn hA, ?_, ?_, ?_⟩
        · rw [hchar_split, Polynomial.eval_mul, hρ_eq_max]
          rcases le_total ρ₁ ρ₂ with h | h
          · rw [max_eq_right h, hchar₂, mul_zero]
          · rw [max_eq_left h, hchar₁, zero_mul]
        · by_cases hle : ρ₁ ≤ ρ₂
          · rw [hρ_eq_max, max_eq_right hle]
            exact lift_block_eigenvector eSum hblocks (u₁ := 0) (Or.inr hv₂ne) (fun _ => le_rfl)
              hv₂nn (by rw [Matrix.mulVec_zero, smul_zero])
              (by rw [Matrix.mulVec_zero, zero_add, hv₂eig])
          · have hstrict := lt_of_not_ge hle
            rw [hρ_eq_max, max_eq_left hstrict.le]
            rcases resolvent_nonneg_of_gt_rho hScpos (A := A₂) (fun _ _ => hA _ _) hstrict
              with ⟨hunit₂, hinv₂_nn⟩
            let w₂ : Fin Sᶜ.card → R := (ρ₁ • 1 - A₂)⁻¹ *ᵥ (C *ᵥ v₁)
            have hw₂nn : ∀ b, 0 ≤ w₂ b :=
              Cslib.ForMathlib.Matrix.mulVec_nonneg hinv₂_nn
                (Cslib.ForMathlib.Matrix.mulVec_nonneg (fun _ _ => hA _ _) hv₁nn)
            have hw₂eq : C *ᵥ v₁ + A₂ *ᵥ w₂ = ρ₁ • w₂ := by
              have hrec : (ρ₁ • 1 - A₂) *ᵥ w₂ = C *ᵥ v₁ := by
                rw [Matrix.mulVec_mulVec,
                  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit₂),
                  Matrix.one_mulVec]
              rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
                sub_eq_iff_eq_add] at hrec
              exact hrec.symm
            exact lift_block_eigenvector eSum hblocks (Or.inl hv₁ne) hv₁nn hw₂nn hv₁eig hw₂eq
        · intro mu hmu
          rw [hchar_split, Polynomial.map_mul, Polynomial.eval_mul] at hmu
          rcases mul_eq_zero.mp hmu with h1 | h2
          · exact (hdom₁ mu h1).trans (pow_le_pow_left₀ hρ₁nn (hρ_eq_max.symm ▸ le_max_left _ _) 2)
          · exact (hdom₂ mu h2).trans
              (pow_le_pow_left₀ hρ₂nn (hρ_eq_max.symm ▸ le_max_right _ _) 2)

end Cslib.LinearAlgebra.PerronFrobenius
