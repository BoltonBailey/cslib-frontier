/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Block
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.SmithNormalForm
import Mathlib.Data.List.TakeWhile
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Adjoin.PowerBasis

/-!
# Frobenius Rational Canonical Form, Field-Extension Descent, and Centralizers

Purely algebraic formalization (without `Real` or `Complex`) of G. Frobenius's rational canonical
form [Frobenius1878; Frobenius1879] over arbitrary fields (finite or infinite, arbitrary
characteristic), together with matrix similarity classification, Noether–Deuring field-extension
descent, Frobenius's exact centralizer dimension formula, and the three-way nonderogatory
characterization.

Applying Smith normal form (`Cslib.Matrix.SmithNormalForm.exists_smithNormalForm` and
`Cslib.Matrix.SmithNormalForm.smithNormalForm_associated_unique`) to `Matrix.charmatrix A` over
`Polynomial F` constructs the unique monic divisibility-chained invariant-factor list
`invariantFactors F A`. Companion block sums `companionBlockDiag` are assembled directly via
Mathlib's `Matrix.blockDiagonal'` and `finSigmaFinEquiv`, avoiding duplicate block-matrix plumbing.

## Main definitions

* `companionMat`: `d × d` Frobenius companion matrix of a polynomial `f`.
* `companionBlockDiag`: block-diagonal direct sum of Frobenius companion matrices for a list `fs`,
  defined via `Matrix.blockDiagonal'` and `finSigmaFinEquiv`.
* `IsRCFList`: rational canonical form invariant-factor predicate (via Mathlib's `IsConj`).
* `invariantFactors`: canonical selector for the unique invariant-factor list of `A` over `F`.

## Main results

* `aeval_blockDiagonal'`: blockwise polynomial evaluation on `Matrix.blockDiagonal'`.
* `aeval_companionMat_mulVec_single_zero`: cyclic basis action of
  `Polynomial.aeval (companionMat d f)` on the first standard basis vector for
  `p ∈ Polynomial.degreeLT F d`.
* `charpoly_and_minpoly_companionMat`: characteristic and minimal polynomials of `companionMat d f`
  (for every `d : ℕ`, including `d = 0`).
* `existsUnique_rcfList`, `invariantFactors_spec`: existence, uniqueness, characteristic-polynomial
  product, and minimal-polynomial last-factor specification of Frobenius RCF.
* `exists_algEquiv_blockDiagonal'_companionMat`: `F`-algebra equivalence conjugating `A` directly to
  the sigma-indexed `Matrix.blockDiagonal'` of companion blocks (shared by centralizer and commuting
  subalgebra analyses).
* `isConj_iff_invariantFactors_eq`: matrix similarity classification (`IsConj`) via invariant
  factors.
* `isConj_map_iff`: Noether–Deuring / Frobenius field-extension similarity descent across any field
  homomorphism `φ : F →+* K` (in particular `algebraMap F K` for any field extension `K / F`).
* `finrank_matrixCentralizer`: Frobenius's exact centralizer dimension formula for
  `Subalgebra.centralizer F {A}`.
* `minpoly_eq_charpoly_iff`: three-way nonderogatory matrix characterization (for all `n : ℕ`).

## References

* [Frobenius1878]
* [Frobenius1879]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.FrobeniusRCF

open scoped BigOperators
open Cslib.LinearAlgebra.HermitePIDAndJordanChevalley (smithDiagMatrix)
open Cslib.Matrix.SmithNormalForm (smithDiagMatrix_min_apply exists_smithNormalForm
  detDivisorIdeal detDivisorIdeal_eq_span_prod smithNormalForm_associated_unique)

universe u v

private lemma smithDiagMatrix_eq_diagonal {R : Type u} [Zero R] {d : ℕ}
    (s : Fin (min d d) → R) :
    smithDiagMatrix d d (min d d) s =
      Matrix.diagonal fun i : Fin d => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [smithDiagMatrix_min_apply, ↓reduceDIte, Matrix.diagonal_apply_eq]
  · simp only [smithDiagMatrix_min_apply, Fin.val_ne_of_ne hij, ↓reduceDIte,
      Matrix.diagonal_apply_ne _ hij]

private theorem diagonal_unit_scale {R : Type u} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} {s : Fin (min d d) → R} {w : Fin d → R}
    (hP : IsUnit P.det) (hPMQ : P * M * Q = smithDiagMatrix d d (min d d) s)
    (u : Fin d → Rˣ)
    (hu : ∀ i : Fin d, (u i : R) * s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩ = w i) :
    ∃ P' : Matrix (Fin d) (Fin d) R, IsUnit P'.det ∧ P' * M * Q = Matrix.diagonal w := by
  let D : Matrix (Fin d) (Fin d) R := Matrix.diagonal fun i => (u i : R)
  refine ⟨D * P, by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (IsUnit.prod_iff.mpr fun i _ => (u i).isUnit).mul hP, ?_⟩
  rw [Matrix.mul_assoc D P M, Matrix.mul_assoc D (P * M) Q, hPMQ, smithDiagMatrix_eq_diagonal,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext hu)

private theorem det_blockDiagonal' {o : Type*} [Fintype o] [LinearOrder o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {R : Type*} [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun k _ => ?_
  let e : { p : (i : o) × m i // p.fst = k } ≃ m k :=
    { toFun := fun p => p.property ▸ p.val.snd
      invFun := fun x => ⟨⟨k, x⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ => by
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
    Matrix.blockDiagonal'_apply_eq, e, Equiv.coe_fn_symm_mk]

private theorem charmatrix_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {R : Type*} [CommRing R]
    (M : ∀ i, Matrix (m i) (m i) R) :
    Matrix.charmatrix (Matrix.blockDiagonal' M) =
      Matrix.blockDiagonal' fun i => Matrix.charmatrix (M i) := by
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  by_cases hk : k₁ = k₂
  · subst hk
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, Matrix.blockDiagonal'_apply_eq]
    · have hne : (⟨k₁, i⟩ : Σ k, m k) ≠ ⟨k₁, j⟩ := fun h => hij (eq_of_heq (Sigma.mk.inj h).2)
      simp only [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_eq,
        Matrix.charmatrix_apply_ne _ _ _ hij]
  · have hne : (⟨k₁, i⟩ : Σ k, m k) ≠ ⟨k₂, j⟩ := fun h => hk (congrArg Sigma.fst h)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.blockDiagonal'_apply_ne _ _ _ hk,
      map_zero, neg_zero]

private def blockDiagonal'AlgHom {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : Type*) [CommSemiring R] :
    (∀ i, Matrix (m i) (m i) R) →ₐ[R] Matrix (Σ i, m i) (Σ i, m i) R where
  toRingHom := Matrix.blockDiagonal'RingHom m R
  commutes' r :=
    show Matrix.blockDiagonal' (fun _ => algebraMap R (Matrix _ _ R) r) = algebraMap R _ r by
      simp only [Algebra.algebraMap_eq_smul_one]
      exact (Matrix.blockDiagonal'_smul r 1).trans (congrArg (r • ·) Matrix.blockDiagonal'_one)

/-- Evaluating a polynomial at a sigma-indexed block-diagonal matrix acts blockwise. -/
theorem aeval_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {m : o → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {R : Type*} [CommSemiring R] (M : ∀ i, Matrix (m i) (m i) R) (p : Polynomial R) :
    Polynomial.aeval (Matrix.blockDiagonal' M) p =
      Matrix.blockDiagonal' fun i => Polynomial.aeval (M i) p :=
  show Polynomial.aeval ((blockDiagonal'AlgHom R) M) p =
      (blockDiagonal'AlgHom R) (fun i => Polynomial.aeval (M i) p) by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]

/-- Frobenius companion matrix of a polynomial `f` of size `d × d`, with subdiagonal `1`s and last
column `-f.coeff i`. -/
@[expose] noncomputable def companionMat {F : Type u} [CommRing F] (d : ℕ)
    (f : Polynomial F) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j =>
    (if j.val + 1 = i.val then (1 : F) else 0) +
    (if j.val = d - 1 then -f.coeff i.val else 0)

private theorem companionMat_mulVec_single_lt {F : Type u} [CommRing F] {d : ℕ}
    (f : Polynomial F) (k : ℕ) (hk : k + 1 < d) :
    (companionMat d f).mulVec (Pi.single (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k + 1, hk⟩ : Fin d) (1 : F) := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, companionMat, Matrix.of_apply, show k ≠ d - 1 by omega, ↓reduceIte,
    add_zero, Pi.single_apply, Fin.ext_iff, eq_comm (a := k + 1)]

private theorem companionMat_pow_mulVec_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) (k : ℕ) (hk : k < d) :
    ((companionMat d f) ^ k).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      Pi.single (⟨k, hk⟩ : Fin d) (1 : F) := by
  induction k with
  | zero => simp only [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (Nat.lt_of_succ_lt hk)]
    exact companionMat_mulVec_single_lt f k hk

private theorem companionMat_mulVec_last {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) :
    (companionMat d f).mulVec (Pi.single (⟨d - 1, by omega⟩ : Fin d) (1 : F)) =
      fun i : Fin d => -f.coeff i.val := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, companionMat, Matrix.of_apply, show d - 1 + 1 ≠ i.val by omega,
    ↓reduceIte, zero_add]

private theorem monic_eq_X_pow_add_sum {F : Type u} [CommRing F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    f = Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg, Finset.sum_range_succ, add_comm]
  rw [← hdeg, Polynomial.coeff_natDegree, hf.leadingCoeff, map_one, one_mul, hdeg]

/-- For any polynomial `g ∈ Polynomial.degreeLT F d` (i.e., `g.degree < d`), applying
`Polynomial.aeval (companionMat d f) g` to the first standard basis vector yields the coefficient
vector of `g`. -/
theorem aeval_companionMat_mulVec_single_zero {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    (f : Polynomial F) {g : Polynomial F} (hg : g ∈ Polynomial.degreeLT F d) :
    (Polynomial.aeval (companionMat d f) g).mulVec (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) =
      fun i : Fin d => g.coeff i.val := by
  classical
  have hsum : g = ∑ k ∈ Finset.range d, Polynomial.C (g.coeff k) * Polynomial.X ^ k :=
    g.as_sum_range_C_mul_X_pow' <| if hg0 : g = 0 then
      by simpa only [hg0, Polynomial.natDegree_zero] using Nat.lt_of_lt_of_le Nat.zero_lt_one hd
    else (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
  conv_lhs => rw [hsum]
  rw [map_sum]
  ext i
  simp only [Matrix.sum_mulVec, Finset.sum_apply, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)]
  · rw [companionMat_pow_mulVec_zero hd f i.val i.isLt, Pi.single_eq_same, mul_one]
  · intro k hk hki
    rw [companionMat_pow_mulVec_zero hd f k (Finset.mem_range.mp hk),
      Pi.single_eq_of_ne (fun h => hki (congrArg Fin.val h).symm), mul_zero]

private theorem aeval_companionMat_eq_zero_of_mulVec_zero {F : Type u} [CommRing F] {d : ℕ}
    (hd : 1 ≤ d) (f g : Polynomial F)
    (hkill0 : (Polynomial.aeval (companionMat d f) g).mulVec
      (Pi.single (⟨0, hd⟩ : Fin d) (1 : F)) = 0) :
    Polynomial.aeval (companionMat d f) g = 0 := by
  set C := companionMat d f
  ext i j
  have hcomm : Polynomial.aeval C g * C ^ j.val = C ^ j.val * Polynomial.aeval C g := by
    rw [show C ^ j.val = Polynomial.aeval C ((Polynomial.X : Polynomial F) ^ j.val) by
      rw [map_pow, Polynomial.aeval_X], ← map_mul, mul_comm, map_mul]
  have hj := congrFun (by
    rw [← companionMat_pow_mulVec_zero hd f j.val j.isLt, Matrix.mulVec_mulVec, hcomm,
      ← Matrix.mulVec_mulVec, hkill0, Matrix.mulVec_zero] :
      (Polynomial.aeval C g).mulVec (Pi.single j (1 : F)) = 0) i
  rwa [Matrix.mulVec_single_one] at hj

private theorem aeval_companionMat_self {F : Type u} [CommRing F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    Polynomial.aeval (companionMat d f) f = 0 := by
  apply aeval_companionMat_eq_zero_of_mulVec_zero hd f f
  set C := companionMat d f
  have hg : (∑ k ∈ Finset.range d, Polynomial.C (f.coeff k) * Polynomial.X ^ k) ∈
      Polynomial.degreeLT F d := Submodule.sum_mem _ fun k hk => by
    rw [Polynomial.C_mul_X_pow_eq_monomial]
    exact Polynomial.monomial_coe_mem_degreeLT ⟨k, Finset.mem_range.mp hk⟩ (f.coeff k)
  conv_lhs => rw [monic_eq_X_pow_add_sum hf hdeg]
  rw [map_add, map_pow, Polynomial.aeval_X, Matrix.add_mulVec,
    show C ^ d = C * C ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd],
    ← Matrix.mulVec_mulVec, companionMat_pow_mulVec_zero hd f (d - 1) (by omega),
    companionMat_mulVec_last hd f, aeval_companionMat_mulVec_single_zero hd f hg]
  ext i
  simp only [Pi.add_apply, Pi.zero_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    i.isLt, ↓reduceIte, neg_add_cancel]

/-- Exact characteristic polynomial and minimal polynomial of a Frobenius companion matrix
[Frobenius1878] (valid for every `d : ℕ`, including `d = 0` where `f = 1`). -/
theorem charpoly_and_minpoly_companionMat {F : Type u} [Field F] {d : ℕ}
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    (companionMat d f).charpoly = f ∧ minpoly F (companionMat d f) = f := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg
    subst hf1
    exact ⟨Matrix.charpoly_isEmpty, minpoly.subsingleton F _⟩
  · have hmin : minpoly F (companionMat d f) = f := Eq.symm <|
      minpoly.unique' F (companionMat d f) hf (aeval_companionMat_self hd hf hdeg)
        fun q hq => or_iff_not_imp_left.mpr fun hq0 haeval => by
          have hqmem : q ∈ Polynomial.degreeLT F d := Polynomial.mem_degreeLT.mpr <| by
            rwa [← hdeg, ← Polynomial.degree_eq_natDegree hf.ne_zero]
          have hv := aeval_companionMat_mulVec_single_zero hd f hqmem
          rw [haeval, Matrix.zero_mulVec] at hv
          exact hq0 ((Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero hqmem).mp
            (funext fun i => (congrFun hv i).symm))
    exact ⟨Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf (Matrix.charpoly_monic _)
      ((dvd_of_eq hmin.symm).trans (Matrix.minpoly_dvd_charpoly (companionMat d f)))
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hdeg]), hmin⟩

private theorem fin_sum_natDegree_eq_sum_map {F : Type u} [Semiring F] (fs : List (Polynomial F)) :
    ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree = (fs.map Polynomial.natDegree).sum := by
  rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]

/-- Block-diagonal direct sum of Frobenius companion matrices for a list `fs` of polynomials,
assembled via `Matrix.blockDiagonal'` and `finSigmaFinEquiv`. -/
@[expose] noncomputable def companionBlockDiag {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) :
    Matrix (Fin (fs.map Polynomial.natDegree).sum) (Fin (fs.map Polynomial.natDegree).sum) F :=
  let hsum : ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree =
      (fs.map Polynomial.natDegree).sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
  (Matrix.blockDiagonal' fun k : Fin fs.length =>
    companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))).reindex
    (finSigmaFinEquiv.trans (finCongr hsum))
    (finSigmaFinEquiv.trans (finCongr hsum))

/-- Predicate that `fs` is a valid Frobenius rational-canonical-form invariant-factor list for `A`
(monic, positive-degree, divisibility-chained `f₀ ∣ f₁ ∣ ⋯`, degree sum `n`, similar via `IsConj`
to `A`). -/
@[expose] def IsRCFList {F : Type u} [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (fs : List (Polynomial F)) : Prop :=
  (∀ f ∈ fs, f.Monic) ∧
  (∀ f ∈ fs, 1 ≤ f.natDegree) ∧
  ∃ hsum : (fs.map Polynomial.natDegree).sum = n,
    fs.IsChain (· ∣ ·) ∧
    IsConj A
      ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm))

private theorem unimodular_equiv_of_eq {R : Type u} [CommRing R] {n : ℕ}
    {A B PA QA PB QB : Matrix (Fin n) (Fin n) R}
    (hPA : IsUnit PA.det) (hQA : IsUnit QA.det) (hPB : IsUnit PB.det) (hQB : IsUnit QB.det)
    (heq : PA * A * QA = PB * B * QB) :
    ∃ (P Q : Matrix (Fin n) (Fin n) R), IsUnit P.det ∧ IsUnit Q.det ∧ P * A * Q = B := by
  obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det PB).mpr hPB
  obtain ⟨uQ, huQ⟩ := (Matrix.isUnit_iff_isUnit_det QB).mpr hQB
  refine ⟨uP⁻¹.val * PA, QA * uQ⁻¹.val,
    (Matrix.det_mul _ PA).symm ▸ ((Matrix.isUnit_iff_isUnit_det _).mp uP⁻¹.isUnit).mul hPA,
    (Matrix.det_mul QA _).symm ▸ hQA.mul ((Matrix.isUnit_iff_isUnit_det _).mp uQ⁻¹.isUnit), ?_⟩
  calc uP⁻¹.val * PA * A * (QA * uQ⁻¹.val)
      = uP⁻¹.val * (PA * A * QA) * uQ⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = (uP⁻¹.val * uP.val) * B * (uQ.val * uQ⁻¹.val) := by
        simp only [heq, ← huP, ← huQ, Matrix.mul_assoc]
    _ = B := by rw [Units.inv_mul, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

private theorem isConj_iff_charmatrix_equiv {F : Type u} [CommRing F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsConj A B ↔
      ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
        IsUnit P.det ∧ IsUnit Q.det ∧ P * Matrix.charmatrix A * Q = Matrix.charmatrix B := by
  constructor
  · rintro ⟨c, hc⟩
    have hunit (u : (Matrix (Fin n) (Fin n) F)ˣ) : IsUnit (u.val.map Polynomial.C).det :=
      (RingHom.map_det Polynomial.C u.val).symm ▸
        ((Matrix.isUnit_iff_isUnit_det _).mp u.isUnit).map Polynomial.C
    refine ⟨c.val.map Polynomial.C, c⁻¹.val.map Polynomial.C, hunit c, hunit c⁻¹, ?_⟩
    rw [← Matrix.charmatrix_mul_map_C_of_mul_eq_mul hc.eq.symm, Matrix.mul_assoc,
      ← Matrix.map_mul, Units.mul_inv, Matrix.map_one Polynomial.C (map_zero _) (map_one _),
      Matrix.mul_one]
  · rintro ⟨P, Q, hP, hQ, hPAQ⟩
    obtain ⟨uP, huP⟩ := (Matrix.isUnit_iff_isUnit_det P).mpr hP
    obtain ⟨uQ, huQ⟩ := (Matrix.isUnit_iff_isUnit_det Q).mpr hQ
    set p := matPolyEquiv P
    set p' := matPolyEquiv uP⁻¹.val
    set q' := matPolyEquiv uQ⁻¹.val
    have hm1 : p * (Polynomial.X - Polynomial.C A) = (Polynomial.X - Polynomial.C B) * q' := by
      have h1 : P * Matrix.charmatrix A = Matrix.charmatrix B * uQ⁻¹.val := by
        rw [← hPAQ, Matrix.mul_assoc, Matrix.mul_assoc, ← huQ, uQ.mul_inv, Matrix.mul_one]
      simpa only [map_mul, Matrix.matPolyEquiv_charmatrix] using congrArg matPolyEquiv h1
    have hpp' : p * p' = 1 := by rw [← map_mul, ← huP, uP.mul_inv, map_one]
    have hdiv (M : Matrix (Fin n) (Fin n) F) (f : Polynomial (Matrix (Fin n) (Fin n) F)) :
        ∃ (w : Polynomial (Matrix (Fin n) (Fin n) F)) (r : Matrix (Fin n) (Fin n) F),
          f = (Polynomial.X - Polynomial.C M) * w + Polynomial.C r :=
      ⟨f /ₘ (Polynomial.X - Polynomial.C M), (f %ₘ (Polynomial.X - Polynomial.C M)).coeff 0, by
        have hrem := Polynomial.sum_modByMonic_coeff (p := f) (Polynomial.monic_X_sub_C M)
          (n := 1) (Polynomial.degree_X_sub_C_le M)
        simp only [Fin.sum_univ_one, Fin.val_zero, Polynomial.monomial_zero_left] at hrem
        rw [hrem, add_comm, Polynomial.modByMonic_add_div]⟩
    have hrem_zero (w : Polynomial (Matrix (Fin n) (Fin n) F)) (r : Matrix (Fin n) (Fin n) F)
        (h : (Polynomial.X - Polynomial.C B) * w + Polynomial.C r = 0) : r = 0 := by
      nontriviality Matrix (Fin n) (Fin n) F
      have hrem := (Polynomial.div_modByMonic_unique w (Polynomial.C r) (Polynomial.monic_X_sub_C B)
        ⟨by rw [add_comm, h], by compute_degree!⟩).2
      exact Polynomial.C_eq_zero.mp
        (Polynomial.zero_modByMonic (Polynomial.X - Polynomial.C B) ▸ hrem.symm)
    obtain ⟨u, P₀, hp⟩ := hdiv B p
    obtain ⟨v, R₀, hp'⟩ := hdiv A p'
    have hcomm_CP₀ : Polynomial.C P₀ * (Polynomial.X - Polynomial.C A) =
        (Polynomial.X - Polynomial.C B) * Polynomial.C P₀ + Polynomial.C (B * P₀ - P₀ * A) := by
      rw [mul_sub, sub_mul, (Polynomial.commute_X (Polynomial.C P₀)).symm, ← map_mul, ← map_mul,
        map_sub]
      abel
    have hPA : P₀ * A = B * P₀ := Eq.symm <| sub_eq_zero.mp <|
      hrem_zero (u * (Polynomial.X - Polynomial.C A) + Polynomial.C P₀ - q') (B * P₀ - P₀ * A) <| by
        rw [← sub_eq_zero.mpr hm1, hp, add_mul, hcomm_CP₀, mul_sub, mul_add, mul_assoc]
        abel
    have hP₀R₀ : P₀ * R₀ = 1 := sub_eq_zero.mp <|
      hrem_zero (q' * v + u * Polynomial.C R₀) (P₀ * R₀ - 1) <| by
        rw [← sub_eq_zero.mpr hpp', hp', mul_add, mul_add,
          ← mul_assoc (Polynomial.X - Polynomial.C B), ← mul_assoc p, hm1, hp, add_mul,
          mul_assoc, mul_assoc, map_sub, map_mul, map_one]
        abel
    obtain ⟨c, hc⟩ :=
      (Matrix.isUnit_iff_isUnit_det P₀).mpr (Matrix.isUnit_det_of_right_inverse hP₀R₀)
    exact ⟨c, hc.symm ▸ hPA⟩

private theorem associated_prod_snf_det {R : Type u} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} {s : Fin (min d d) → R}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) (hPMQ : P * M * Q = smithDiagMatrix d d (min d d) s) :
    Associated (∏ i : Fin d, s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩) M.det := by
  have h1 := congrArg Matrix.det hPMQ
  rw [Matrix.det_mul, Matrix.det_mul, smithDiagMatrix_eq_diagonal, Matrix.det_diagonal] at h1
  obtain ⟨u, hu⟩ := hP.mul hQ
  refine ⟨u⁻¹, ?_⟩
  rw [← h1, show P.det * M.det * Q.det * (u⁻¹ : Rˣ) = M.det * (P.det * Q.det * (u⁻¹ : Rˣ)) by ring,
    ← hu, Units.mul_inv, mul_one]

private theorem charmatrix_companionMat_snf {F : Type u} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {f : Polynomial F} (hf : f.Monic) (hdeg : f.natDegree = d) :
    ∃ (P Q : Matrix (Fin d) (Fin d) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionMat d f) * Q =
        Matrix.diagonal fun i : Fin d => if i.val = d - 1 then f else 1 := by
  set M := Matrix.charmatrix (companionMat d f)
  obtain ⟨P, Q, s, hrest⟩ := exists_smithNormalForm M
  obtain ⟨hP, hQ, hPMQ, hdvd⟩ := hrest
  let s' : Fin d → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_unit : IsUnit (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) := by
    let f_emb : Fin (d - 1) ↪o Fin d :=
      OrderEmbedding.ofStrictMono (fun r => ⟨r.val + 1, by omega⟩)
        (fun _ _ h => Nat.add_lt_add_right h 1)
    let g_emb : Fin (d - 1) ↪o Fin d :=
      OrderEmbedding.ofStrictMono (fun c => ⟨c.val, by omega⟩) (fun _ _ h => h)
    let N : Matrix (Fin (d - 1)) (Fin (d - 1)) (Polynomial F) := M.submatrix f_emb g_emb
    have hf_val (r : Fin (d - 1)) : (f_emb r).val = r.val + 1 := rfl
    have hg_val (c : Fin (d - 1)) : (g_emb c).val = c.val := rfl
    have hne_fg (r c : Fin (d - 1)) (hcr : c.val ≤ r.val) : f_emb r ≠ g_emb c :=
      Fin.ne_of_val_ne (show r.val + 1 ≠ c.val by omega)
    have hN_tri : N.IsUpperTriangular := fun r c hcr => by
      have hcr' : c.val < r.val := hcr
      simp only [N, Matrix.submatrix_apply, M, Matrix.charmatrix_apply_ne _ _ _
        (hne_fg r c (le_of_lt hcr')), companionMat, Matrix.of_apply, hf_val, hg_val,
        show c.val + 1 ≠ r.val + 1 by omega, show c.val ≠ d - 1 by omega, ↓reduceIte, add_zero,
        map_zero, neg_zero]
    have hN_unit : IsUnit N.det := by
      rw [Matrix.det_of_isUpperTriangular hN_tri,
        Finset.prod_congr rfl fun r _ => (by
          simp only [N, Matrix.submatrix_apply, M, Matrix.charmatrix_apply_ne _ _ _
            (hne_fg r r le_rfl), companionMat, Matrix.of_apply, hf_val, hg_val, ↓reduceIte,
            show r.val ≠ d - 1 by omega, add_zero, map_one] : N r r = -1),
        Finset.prod_const, Finset.card_fin]
      exact isUnit_one.neg.pow (d - 1)
    exact isUnit_of_dvd_unit (Ideal.mem_span_singleton.mp <|
      detDivisorIdeal_eq_span_prod hP hQ hPMQ hdvd (k := d - 1) (by omega) ▸
        Ideal.subset_span ⟨f_emb, g_emb, rfl⟩) hN_unit
  have hs_unit (i : Fin d) (hi : i.val < d - 1) : IsUnit (s' i) :=
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun r : Fin (d - 1) => s ⟨r.val, by omega⟩)
      (Finset.mem_univ ⟨i.val, hi⟩)) hprod_unit
  have hlast_assoc : Associated (s' ⟨d - 1, by omega⟩) f := by
    have hdet_assoc : Associated (∏ i : Fin d, s' i) f :=
      (charpoly_and_minpoly_companionMat hf hdeg).left ▸ associated_prod_snf_det hP hQ hPMQ
    have hsplit : (∏ i : Fin d, s' i) =
        (∏ r : Fin (d - 1), s ⟨r.val, by omega⟩) * s' ⟨d - 1, by omega⟩ := by
      rw [← Fintype.prod_equiv (finCongr (Nat.sub_add_cancel hd).symm).symm
        (fun j : Fin ((d - 1) + 1) => s' ⟨j.val, by omega⟩) s' (fun _ => by congr 1),
        Fin.prod_univ_castSucc]
      rfl
    obtain ⟨u, hu⟩ := hprod_unit
    exact Associated.trans ⟨u, by ring⟩ (hu ▸ hsplit ▸ hdet_assoc)
  have hscale (i : Fin d) : ∃ u : (Polynomial F)ˣ,
      (u : Polynomial F) * s' i = if i.val = d - 1 then f else 1 := by
    by_cases hi : i.val = d - 1
    · obtain ⟨u, hu⟩ := hlast_assoc
      exact ⟨u, by
        simp only [hi, ↓reduceIte]
        rw [show i = ⟨d - 1, by omega⟩ from Fin.ext hi, mul_comm, hu]⟩
    · obtain ⟨u, hu⟩ := hs_unit i (by omega)
      exact ⟨u⁻¹, by simp only [hi, ↓reduceIte, ← hu, Units.inv_mul]⟩
  choose u hu using hscale
  obtain ⟨P', hP', hP'eq⟩ := diagonal_unit_scale hP hPMQ u hu
  exact ⟨P', Q, hP', hQ, hP'eq⟩

private theorem length_le_sum_natDegree {F : Type u} [CommRing F]
    (fs : List (Polynomial F)) (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    fs.length ≤ (fs.map Polynomial.natDegree).sum := by
  induction fs with
  | nil => exact le_rfl
  | cons f rest ih =>
    have hf := hdeg f (List.mem_cons_self ..)
    have hrest := ih fun g hg => hdeg g (List.mem_cons_of_mem f hg)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem isChain_dvd_getElem {R : Type*} [CommRing R] {fs : List R}
    (hchain : fs.IsChain (· ∣ ·)) {i j : ℕ} (hij : i ≤ j) (hj : j < fs.length) :
    fs[i]'(lt_of_le_of_lt hij hj) ∣ fs[j]'hj := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact dvd_refl _
  · exact List.pairwise_iff_getElem.mp hchain.pairwise i j (lt_of_lt_of_le hlt (le_of_lt hj)) hj hlt

private theorem charmatrix_companionBlockDiag_snf {F : Type u} [Field F]
    (fs : List (Polynomial F)) (hmonic : ∀ f ∈ fs, f.Monic)
    (hdeg : ∀ f ∈ fs, 1 ≤ f.natDegree) :
    ∃ (P Q : Matrix (Fin (fs.map Polynomial.natDegree).sum)
        (Fin (fs.map Polynomial.natDegree).sum) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix (companionBlockDiag fs) * Q =
        Matrix.diagonal fun i : Fin (fs.map Polynomial.natDegree).sum =>
          (List.replicate ((fs.map Polynomial.natDegree).sum - fs.length) 1 ++
            fs)[i.val]?.getD 1 := by
  let s := fs.length
  let d : Fin s → ℕ := fun k => (fs[k.val]'(k.isLt)).natDegree
  let N := (fs.map Polynomial.natDegree).sum
  let ι := (k : Fin s) × Fin (d k)
  let e : ι ≃ Fin N := finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))
  have hsN : s ≤ N := length_le_sum_natDegree fs hdeg
  choose Pk Qk hPk hQk hSNFk using fun k : Fin s =>
    charmatrix_companionMat_snf (hdeg _ (List.getElem_mem k.isLt))
      (hmonic _ (List.getElem_mem k.isLt)) rfl
  let P := Matrix.blockDiagonal' Pk
  let Q := Matrix.blockDiagonal' Qk
  have hP : IsUnit P.det := det_blockDiagonal' Pk ▸ IsUnit.prod_iff.mpr fun k _ => hPk k
  have hQ : IsUnit Q.det := det_blockDiagonal' Qk ▸ IsUnit.prod_iff.mpr fun k _ => hQk k
  have hblk : P * Matrix.charmatrix (Matrix.blockDiagonal' fun k : Fin s =>
      companionMat (d k) (fs[k.val]'(k.isLt))) * Q =
      Matrix.diagonal fun p : ι => if p.2.val = d p.1 - 1 then fs[p.1.val]'(p.1.isLt) else 1 := by
    rw [charmatrix_blockDiagonal', ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    dsimp only [d]
    simp_rw [hSNFk]
    exact Matrix.blockDiagonal'_diagonal _
  let isLast : ι → Prop := fun p => p.2.val = d p.1 - 1
  let eLast : Fin s ≃ { p : ι // isLast p } :=
    { toFun := fun k =>
        ⟨⟨k, ⟨d k - 1, Nat.sub_lt (hdeg _ (List.getElem_mem k.isLt)) Nat.zero_lt_one⟩⟩, rfl⟩
      invFun := fun p => p.val.fst
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨k, i⟩, hi⟩ => Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hi.symm))) }
  have hcard_notLast : Fintype.card (Fin (N - s)) = Fintype.card { p : ι // ¬ isLast p } := by
    have hsum := Fintype.card_subtype_compl isLast
    rw [Fintype.card_congr e, ← Fintype.card_congr eLast,
      Fintype.card_fin, Fintype.card_fin] at hsum
    rw [Fintype.card_fin]
    omega
  let e₁ : Fin (N - s) ⊕ Fin s ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hsN))
  let e₂ : Fin (N - s) ⊕ Fin s ≃ ι :=
    ((Fintype.equivOfCardEq hcard_notLast).sumCongr eLast).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl isLast))
  let σ : Fin N ≃ ι := e₁.symm.trans e₂
  let π : Equiv.Perm (Fin N) := σ.trans e
  have hdet_perm (M : Matrix ι ι (Polynomial F)) (hM : IsUnit M.det) :
      IsUnit (M.submatrix σ e.symm).det := by
    rw [show M.submatrix σ e.symm = (M.submatrix e.symm e.symm).submatrix π id from
        Matrix.ext fun i j => by
          simp only [Matrix.submatrix_apply, π, Equiv.trans_apply, Equiv.symm_apply_apply, id_eq],
      Matrix.det_permute, Matrix.det_submatrix_equiv_self]
    exact ((Equiv.Perm.sign π).map (Int.castRingHom (Polynomial F)).toMonoidHom).isUnit.mul hM
  refine ⟨P.submatrix σ e.symm, Q.submatrix e.symm σ, hdet_perm P hP,
    Matrix.det_transpose (Q.submatrix e.symm σ) ▸
      hdet_perm Q.transpose (Matrix.det_transpose Q ▸ hQ), ?_⟩
  rw [companionBlockDiag, Matrix.charmatrix_reindex, Matrix.reindex_apply,
    ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective,
    ← Matrix.submatrix_mul _ _ _ _ _ e.symm.bijective, hblk, Matrix.submatrix_diagonal_equiv]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  obtain ⟨j | j, rfl⟩ := e₁.surjective i
  · have hval : (e₁ (Sum.inl j)).val = j.val := by
      simp only [e₁, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd]
    have hσ : σ (e₁ (Sum.inl j)) = e₂ (Sum.inl j) := congrArg e₂ (e₁.symm_apply_apply _)
    rw [Function.comp_apply, hσ, hval,
      ite_eq_right_iff.mpr fun h => absurd h
        (show ¬ (e₂ (Sum.inl j)).2.val = d (e₂ (Sum.inl j)).1 - 1 from
          ((Fintype.equivOfCardEq hcard_notLast) j).property),
      List.getElem?_append_left (List.length_replicate.symm ▸ j.isLt), List.getElem?_replicate,
      ite_eq_left_iff.mpr fun h => absurd j.isLt h, Option.getD_some]
  · have hval : (e₁ (Sum.inr j)).val = (N - s) + j.val := by
      simp only [e₁, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd]
    have hσ : σ (e₁ (Sum.inr j)) = (eLast j).val := by
      simp only [σ, Equiv.trans_apply, e₁.symm_apply_apply, e₂, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.sumComm_apply, Sum.swap_inr, Equiv.sumCompl_apply_inl]
    rw [Function.comp_apply, hσ, hval,
      List.getElem?_append_right (List.length_replicate.symm ▸ Nat.le_add_right _ _),
      List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_eq_getElem j.isLt,
      Option.getD_some]
    simp only [eLast, Equiv.coe_fn_mk, ↓reduceIte]

private theorem isRCFList_charmatrix_snf {F : Type u} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} {fs : List (Polynomial F)} (hrcf : IsRCFList A fs) :
    let d : Fin (min n n) → Polynomial F :=
      fun i => (List.replicate (n - fs.length) 1 ++ fs)[i.val]?.getD 1
    ∃ (P Q : Matrix (Fin n) (Fin n) (Polynomial F)),
      IsUnit P.det ∧ IsUnit Q.det ∧
      P * Matrix.charmatrix A * Q = smithDiagMatrix n n (min n n) d ∧
      (∀ i j : Fin (min n n), i ≤ j → d i ∣ d j) ∧
      (∀ i : Fin (min n n), (d i).Monic) := by
  obtain ⟨hmonic, hdeg, hsum, hchain, hsim⟩ := hrcf
  have hpad_len : (List.replicate (n - fs.length) (1 : Polynomial F) ++ fs).length = n :=
    (List.length_append ..).trans <|
      (List.length_replicate ..) ▸ Nat.sub_add_cancel (hsum ▸ length_le_sum_natDegree fs hdeg)
  have hlt (i : Fin (min n n)) :
      i.val < (List.replicate (n - fs.length) (1 : Polynomial F) ++ fs).length :=
    hpad_len.symm ▸ Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left n n)
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hPAQ₀⟩ := (isConj_iff_charmatrix_equiv _ _).mp hsim
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hSNF₁⟩ := charmatrix_companionBlockDiag_snf fs hmonic hdeg
  let e : Fin (fs.map Polynomial.natDegree).sum ≃ Fin n := finCongr hsum
  let P₁' := P₁.submatrix e.symm e.symm
  let Q₁' := Q₁.submatrix e.symm e.symm
  refine ⟨P₁' * P₀, Q₀ * Q₁',
    (Matrix.det_mul P₁' P₀).symm ▸ (Matrix.det_submatrix_equiv_self e.symm P₁).symm ▸ hP₁.mul hP₀,
    (Matrix.det_mul Q₀ Q₁').symm ▸ (Matrix.det_submatrix_equiv_self e.symm Q₁).symm ▸ hQ₀.mul hQ₁,
    ?_, ?_, ?_⟩
  · have hcm_sub : Matrix.charmatrix
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) =
        (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm := by
      simpa only [Matrix.reindex_apply, e, finCongr_symm] using
        Matrix.charmatrix_reindex e (M := companionBlockDiag fs)
    rw [show (P₁' * P₀) * Matrix.charmatrix A * (Q₀ * Q₁') =
        P₁' * (P₀ * Matrix.charmatrix A * Q₀) * Q₁' by simp only [Matrix.mul_assoc],
      hPAQ₀, hcm_sub,
      show P₁' * (Matrix.charmatrix (companionBlockDiag fs)).submatrix e.symm e.symm * Q₁' =
        (P₁ * Matrix.charmatrix (companionBlockDiag fs) * Q₁).submatrix e.symm e.symm by
        simp only [P₁', Q₁', ← Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm],
      hSNF₁, Matrix.submatrix_diagonal_equiv, smithDiagMatrix_eq_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    simp only [Function.comp_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast, hsum]
  · intro i j hij
    dsimp only
    rw [List.getElem?_eq_getElem (hlt i), List.getElem?_eq_getElem (hlt j), Option.getD_some,
      Option.getD_some, List.getElem_append, List.getElem_append]
    split_ifs with h1 h2 h2
    · simp only [List.getElem_replicate, dvd_refl]
    · simp only [List.getElem_replicate, one_dvd]
    · simp only [List.length_replicate] at h1 h2
      exact absurd (lt_of_le_of_lt (show i.val ≤ j.val from hij) h2) h1
    · simp only [List.length_replicate]
      exact isChain_dvd_getElem hchain (Nat.sub_le_sub_right hij _) _
  · intro i
    dsimp only
    rw [List.getElem?_eq_getElem (hlt i), Option.getD_some]
    exact (List.mem_append.mp (List.getElem_mem (hlt i))).elim
      (fun h => (List.eq_of_mem_replicate h).symm ▸ Polynomial.monic_one) (hmonic _)

private theorem rcfList_unique {F : Type u} [Field F] {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    {fs gs : List (Polynomial F)} (hfs : IsRCFList A fs) (hgs : IsRCFList A gs) : gs = fs := by
  classical
  obtain ⟨Pa, Qa, hPa, hQa, hSNFa_rest⟩ := isRCFList_charmatrix_snf hgs
  obtain ⟨hSNFa, hdvda, hmona⟩ := hSNFa_rest
  obtain ⟨Pb, Qb, hPb, hQb, hSNFb_rest⟩ := isRCFList_charmatrix_snf hfs
  obtain ⟨hSNFb, hdvdb, hmonb⟩ := hSNFb_rest
  obtain ⟨_, hdeg_g, hsum_g, _, _⟩ := hgs
  obtain ⟨_, hdeg_f, hsum_f, _, _⟩ := hfs
  have hlen {l : List (Polynomial F)} (hd : ∀ f ∈ l, 1 ≤ f.natDegree)
      (hs : (l.map Polynomial.natDegree).sum = n) :
      (List.replicate (n - l.length) (1 : Polynomial F) ++ l).length = n :=
    (List.length_append ..).trans <|
      (List.length_replicate ..) ▸ Nat.sub_add_cancel (hs ▸ length_le_sum_natDegree l hd)
  have hpad_eq : List.replicate (n - gs.length) (1 : Polynomial F) ++ gs =
      List.replicate (n - fs.length) (1 : Polynomial F) ++ fs :=
    List.ext_getElem ((hlen hdeg_g hsum_g).trans (hlen hdeg_f hsum_f).symm) fun i hgi hfi => by
      have hi : i < min n n := Nat.lt_min.mpr ⟨hlen hdeg_g hsum_g ▸ hgi, hlen hdeg_g hsum_g ▸ hgi⟩
      simpa only [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hfi, Option.getD_some]
        using Polynomial.eq_of_monic_of_associated (hmona ⟨i, hi⟩) (hmonb ⟨i, hi⟩)
          (smithNormalForm_associated_unique hPa hQa hSNFa hdvda hPb hQb hSNFb hdvdb ⟨i, hi⟩)
  have hfilter {l : List (Polynomial F)} (hl : ∀ f ∈ l, 1 ≤ f.natDegree) :
      (List.replicate (n - l.length) (1 : Polynomial F) ++ l).filter (fun p => decide (p ≠ 1)) =
        l := by
    simp only [List.filter_append, List.filter_replicate, decide_eq_false (not_not.mpr rfl),
      Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact List.filter_eq_self.mpr fun p hp => decide_eq_true fun hp1 =>
      Nat.not_lt.mpr (hl p hp) (hp1 ▸ (Polynomial.natDegree_one (R := F)).symm ▸ Nat.zero_lt_one)
  rw [← hfilter hdeg_g, ← hfilter hdeg_f, hpad_eq]

/-- Existence and uniqueness of Frobenius's rational canonical form over every field `F`
[Frobenius1878; Frobenius1879] (including `n = 0` with unique `fs = []`). -/
theorem existsUnique_rcfList (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    ∃! fs : List (Polynomial F), IsRCFList A fs := by
  classical
  obtain ⟨P, Q, s, hrest⟩ := exists_smithNormalForm (Matrix.charmatrix A)
  obtain ⟨hP, hQ, hPAQ, hdvd⟩ := hrest
  let s' : Fin n → Polynomial F := fun i => s ⟨i.val, Nat.lt_min.mpr ⟨i.isLt, i.isLt⟩⟩
  have hprod_assoc := associated_prod_snf_det hP hQ hPAQ
  have hs_ne (i : Fin n) : s' i ≠ 0 := fun hi =>
    (Matrix.charpoly_monic A).ne_zero (associated_zero_iff.mp
      ((Finset.prod_eq_zero (Finset.mem_univ i) hi ▸ hprod_assoc).symm))
  let u : Fin n → (Polynomial F)ˣ := fun i => (Polynomial.isUnit_C.mpr
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i))).isUnit).unit
  let d' : Fin n → Polynomial F := fun i => (u i : Polynomial F) * s' i
  have hd'_monic (i : Fin n) : (d' i).Monic := by
    simp only [d', u, IsUnit.unit_spec, Polynomial.Monic, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr (hs_ne i))]
  have hd'_assoc (i : Fin n) : Associated (s' i) (d' i) := ⟨u i, mul_comm _ _⟩
  have hd'_dvd (i j : Fin n) (hij : i ≤ j) : d' i ∣ d' j :=
    (hd'_assoc i).symm.dvd.trans ((hdvd _ _ hij).trans (hd'_assoc j).dvd)
  have hsum_d' : ∑ i : Fin n, (d' i).natDegree = n := by
    simpa only [Polynomial.natDegree_prod _ _ (fun i _ => (hd'_monic i).ne_zero),
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using
      congrArg Polynomial.natDegree <| Polynomial.eq_of_monic_of_associated
        (Polynomial.monic_prod_of_monic _ _ fun i _ => hd'_monic i) (Matrix.charpoly_monic A)
        ((Associated.prod Finset.univ d' s' fun i _ => (hd'_assoc i).symm).trans hprod_assoc)
  let l : List (Polynomial F) := List.ofFn d'
  let pref := l.takeWhile (fun p => decide (p = 1))
  let fs := l.dropWhile (fun p => decide (p = 1))
  have hl_split : pref ++ fs = l := List.takeWhile_append_dropWhile
  have hpref_rep : List.replicate (n - fs.length) (1 : Polynomial F) ++ fs = l := by
    have hlen_split : pref.length + fs.length = n := by
      simpa only [l, List.length_append, List.length_ofFn] using congrArg List.length hl_split
    rwa [List.eq_replicate_iff.mpr ⟨show pref.length = n - fs.length by omega, fun p hp =>
      of_decide_eq_true (List.mem_takeWhile_imp (p := fun q => decide (q = 1)) hp)⟩] at hl_split
  have hfs_chain : fs.IsChain (· ∣ ·) :=
    (List.isChain_iff_getElem.mpr fun i _ => by
      simpa only [l, List.getElem_ofFn] using hd'_dvd _ _ (Nat.le_succ i)).suffix
      (hl_split ▸ List.suffix_append pref fs)
  have hfs_monic (f : Polynomial F) (hf : f ∈ fs) : f.Monic :=
    let ⟨j, hj⟩ := List.mem_ofFn.mp (hl_split ▸ List.mem_append_right pref hf)
    hj ▸ hd'_monic j
  have hfs_deg (f : Polynomial F) (hf : f ∈ fs) : 1 ≤ f.natDegree := by
    by_contra h0
    obtain ⟨f₀, rest, hfs_eq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hf)
    have hf₀_ne : f₀ ≠ 1 := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using
        List.find?_some ((List.find?_not_eq_head?_dropWhile _ l).trans (congrArg List.head? hfs_eq))
    have hdvd1 : f₀ ∣ 1 :=
      (Polynomial.eq_one_of_monic_natDegree_zero (hfs_monic f hf) (by omega)) ▸
        (List.mem_cons.mp (hfs_eq ▸ hf)).elim (fun h : f = f₀ => h ▸ dvd_refl f)
          ((List.pairwise_cons.mp (hfs_eq ▸ hfs_chain).pairwise).1 f)
    exact hf₀_ne <| Polynomial.eq_one_of_monic_natDegree_zero
      (hfs_monic f₀ (hfs_eq ▸ List.mem_cons_self ..))
      (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1))
  have hfs_sum : (fs.map Polynomial.natDegree).sum = n := by
    simpa only [List.map_append, List.map_replicate, Polynomial.natDegree_one, List.sum_append,
      List.sum_replicate, smul_zero, zero_add, l, List.map_ofFn, Function.comp_apply,
      List.sum_ofFn, hsum_d'] using congrArg (fun xs => (xs.map Polynomial.natDegree).sum) hpref_rep
  have hsim : IsConj A
      ((companionBlockDiag fs).submatrix (finCongr hfs_sum.symm) (finCongr hfs_sum.symm)) := by
    rw [isConj_iff_charmatrix_equiv]
    obtain ⟨P₁, hP₁, h1⟩ := diagonal_unit_scale hP hPAQ u fun _ => rfl
    obtain ⟨P₂, Q₂, hP₂, hQ₂, h2⟩ := charmatrix_companionBlockDiag_snf fs hfs_monic hfs_deg
    let e := finCongr hfs_sum
    refine unimodular_equiv_of_eq hP₁ hQ ((Matrix.det_reindex_self e P₂).symm ▸ hP₂)
      ((Matrix.det_reindex_self e Q₂).symm ▸ hQ₂) (h1.trans (Eq.symm ?_))
    rw [show (companionBlockDiag fs).submatrix (finCongr hfs_sum.symm) (finCongr hfs_sum.symm) =
      (companionBlockDiag fs).reindex e e from rfl, Matrix.charmatrix_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm, h2,
      Matrix.submatrix_diagonal_equiv]
    exact congrArg Matrix.diagonal (funext fun i => by
      simp only [Function.comp_apply, e, finCongr_symm, finCongr_apply, Fin.val_cast,
        hfs_sum, hpref_rep, l, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some,
        Fin.eta, d', s'])
  exact ⟨fs, ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩,
    fun gs hgs => rcfList_unique ⟨hfs_monic, hfs_deg, hfs_sum, hfs_chain, hsim⟩ hgs⟩

/-- Canonical list of non-unit monic Frobenius invariant factors of `A` over `F`. -/
@[expose] noncomputable def invariantFactors (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : List (Polynomial F) :=
  (existsUnique_rcfList F A).choose

private def conjAlgEquiv {F : Type u} [CommRing F] {n : ℕ}
    (c : (Matrix (Fin n) (Fin n) F)ˣ) :
    Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix (Fin n) (Fin n) F where
  toFun X := c.val * X * c⁻¹.val
  invFun Y := c⁻¹.val * Y * c.val
  left_inv X := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc c⁻¹.val c.val, Units.inv_mul,
      Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc c.val c⁻¹.val, Units.mul_inv,
      Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    calc c.val * (X * Y) * c⁻¹.val
        = c.val * X * (c⁻¹.val * c.val) * Y * c⁻¹.val := by
          simp only [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (c.val * X * c⁻¹.val) * (c.val * Y * c⁻¹.val) := by simp only [Matrix.mul_assoc]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Every matrix `A : Matrix (Fin n) (Fin n) F` is conjugate via an `F`-algebra equivalence to the
sigma-indexed `Matrix.blockDiagonal'` of companion matrices for `invariantFactors F A`. -/
theorem exists_algEquiv_blockDiagonal'_companionMat (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    let fs := invariantFactors F A
    let ι := (k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree
    ∃ φ : Matrix (Fin n) (Fin n) F ≃ₐ[F] Matrix ι ι F,
      φ A = Matrix.blockDiagonal' fun k : Fin fs.length =>
        companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt)) := by
  dsimp only
  set fs := invariantFactors F A
  have hrcf : IsRCFList A fs := (existsUnique_rcfList F A).choose_spec.left
  obtain ⟨_, _, hsum, _, hsim⟩ := hrcf
  obtain ⟨c, hc⟩ := hsim
  let e : ((k : Fin fs.length) × Fin (fs[k.val]'(k.isLt)).natDegree) ≃ Fin n :=
    (finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))).trans (finCongr hsum)
  refine ⟨(conjAlgEquiv c).trans (Matrix.reindexAlgEquiv F F e.symm), ?_⟩
  have h1 : conjAlgEquiv c A =
      (companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm) := by
    dsimp only [conjAlgEquiv, AlgEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [AlgEquiv.trans_apply, Matrix.coe_reindexAlgEquiv, h1, companionBlockDiag,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_submatrix,
    Matrix.submatrix_submatrix]
  ext ⟨k₁, i⟩ ⟨k₂, j⟩
  simp only [Matrix.submatrix_apply, Function.comp_apply, e, Equiv.symm_symm, Equiv.trans_apply]
  congr 1 <;>
    exact (finSigmaFinEquiv.trans (finCongr (fin_sum_natDegree_eq_sum_map fs))).symm_apply_apply _

/-- Complete specification of `invariantFactors F A` [Frobenius1878; Frobenius1879]: RCF validity,
product `= A.charpoly`, and last invariant factor `= minpoly F A` (for `1 ≤ n`). -/
theorem invariantFactors_spec (F : Type u) [Field F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    IsRCFList A (invariantFactors F A) ∧
    (invariantFactors F A).prod = A.charpoly ∧
    (1 ≤ n → (invariantFactors F A).getLast? = some (minpoly F A)) := by
  have hrcf : IsRCFList A (invariantFactors F A) := (existsUnique_rcfList F A).choose_spec.left
  set fs := invariantFactors F A
  obtain ⟨φ, hφA⟩ := exists_algEquiv_blockDiagonal'_companionMat F A
  obtain ⟨hmonic, hdeg, hsum, hchain, hsim⟩ := hrcf
  let Cblk : ∀ k : Fin fs.length, Matrix (Fin (fs[k.val]'(k.isLt)).natDegree)
      (Fin (fs[k.val]'(k.isLt)).natDegree) F :=
    fun k => companionMat (fs[k.val]'(k.isLt)).natDegree (fs[k.val]'(k.isLt))
  have hcp : fs.prod = A.charpoly := by
    obtain ⟨c, hc⟩ := hsim
    have hsim_cp : A.charpoly =
        ((companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm)).charpoly := by
      rw [show (companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm) =
          c.val * A * c⁻¹.val by rw [hc.eq, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one],
        Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [hsim_cp, show (companionBlockDiag fs).submatrix (finCongr hsum.symm) (finCongr hsum.symm) =
        (companionBlockDiag fs).reindex (finCongr hsum) (finCongr hsum) from rfl,
      Matrix.charpoly_reindex, companionBlockDiag, Matrix.charpoly_reindex, Matrix.charpoly,
      charmatrix_blockDiagonal', det_blockDiagonal',
      Finset.prod_congr rfl fun k _ =>
        (charpoly_and_minpoly_companionMat (hmonic _ (List.getElem_mem k.isLt)) rfl).left,
      ← List.prod_ofFn, List.ofFn_getElem]
  refine ⟨⟨hmonic, hdeg, hsum, hchain, hsim⟩, hcp, fun hn => ?_⟩
  have hne : fs ≠ [] := fun h0 =>
    Nat.ne_of_gt hn (hsum.symm.trans (congrArg (fun l => (l.map Polynomial.natDegree).sum) h0))
  rw [List.getLast?_eq_some_getLast hne, ← minpoly.algEquiv_eq φ A, hφA]
  congr 1
  let k₀ : Fin fs.length :=
    ⟨fs.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one⟩
  have hg_eq : fs.getLast hne = fs[k₀.val]'k₀.isLt := List.getLast_eq_getElem hne
  refine minpoly.unique' F (Matrix.blockDiagonal' Cblk) (hmonic _ (List.getLast_mem hne)) ?_
    fun q hq => or_iff_not_imp_left.mpr fun hq0 haeval => ?_
  · rw [aeval_blockDiagonal', ← Matrix.blockDiagonal'_zero]
    refine congrArg Matrix.blockDiagonal' (funext fun k => ?_)
    obtain ⟨r, hr⟩ := hg_eq ▸ isChain_dvd_getElem hchain (Nat.le_sub_one_of_lt k.isLt) k₀.isLt
    rw [hr, map_mul, aeval_companionMat_self (hdeg _ (List.getElem_mem k.isLt))
      (hmonic _ (List.getElem_mem k.isLt)) rfl, zero_mul]
    rfl
  · rw [aeval_blockDiagonal'] at haeval
    have haeval_k : Polynomial.aeval (Cblk k₀) q = 0 := Matrix.ext fun i j => by
      simpa only [Matrix.blockDiagonal'_apply_eq, Matrix.zero_apply] using
        congrFun (congrFun haeval ⟨k₀, i⟩) ⟨k₀, j⟩
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd (hg_eq.symm ▸
      (charpoly_and_minpoly_companionMat (hmonic _ (List.getElem_mem k₀.isLt)) rfl).right ▸
        minpoly.dvd F (Cblk k₀) haeval_k) hq0) hq

/-- Frobenius matrix-similarity classification (`iff`) [Frobenius1878; Frobenius1879]: two matrices
over `F` are similar (`IsConj`) iff they have identical invariant-factor lists. -/
theorem isConj_iff_invariantFactors_eq (F : Type u) [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    IsConj A B ↔ invariantFactors F A = invariantFactors F B := by
  have hA := (invariantFactors_spec F A).left
  have hB := (invariantFactors_spec F B).left
  refine ⟨fun hsim => ?_, fun heq => ?_⟩
  · obtain ⟨hmonic, hdeg, hsum, hchain, hAsim⟩ := hA
    exact ((existsUnique_rcfList F B).unique hB
      ⟨hmonic, hdeg, hsum, hchain, hsim.symm.trans hAsim⟩).symm
  · rw [heq] at hA
    obtain ⟨_, _, _, _, hAsim⟩ := hA
    obtain ⟨_, _, _, _, hBsim⟩ := hB
    exact hAsim.trans hBsim.symm

/-- Noether–Deuring / Frobenius field-extension similarity descent (`iff`) [Frobenius1878;
Frobenius1879]: for any field homomorphism `φ : F →+* K` (in particular `algebraMap F K` for any
field extension `K / F`, finite or infinite, separable or inseparable), `A` and `B` are similar
(`IsConj`) after mapping entries by `φ` iff they are similar over `F`. -/
theorem isConj_map_iff {F : Type u} {K : Type v} [Field F] [Field K] (φ : F →+* K)
    {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    IsConj (A.map φ) (B.map φ) ↔ IsConj A B := by
  refine ⟨fun hsim => ?_, fun h => (RingHom.mapMatrix φ).toMonoidHom.map_isConj h⟩
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hPQ₀⟩ := (isConj_iff_charmatrix_equiv _ _).mp hsim
  obtain ⟨PA, QA, hPA, hQA, hArest⟩ := isRCFList_charmatrix_snf (invariantFactors_spec F A).left
  obtain ⟨hSNFA, hdvdA, hmonA⟩ := hArest
  obtain ⟨PB, QB, hPB, hQB, hBrest⟩ := isRCFList_charmatrix_snf (invariantFactors_spec F B).left
  obtain ⟨hSNFB, hdvdB, hmonB⟩ := hBrest
  let ψ : Polynomial F →+* Polynomial K := Polynomial.mapRingHom φ
  have hmap_snf {M P Q : Matrix (Fin n) (Fin n) (Polynomial F)}
      {d : Fin (min n n) → Polynomial F} (h : P * M * Q = smithDiagMatrix n n (min n n) d) :
      P.map ψ * M.map ψ * Q.map ψ = smithDiagMatrix n n (min n n) (fun i => (d i).map φ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, h, smithDiagMatrix_eq_diagonal,
      smithDiagMatrix_eq_diagonal, Matrix.diagonal_map (map_zero ψ)]
    rfl
  have hdet_map {M : Matrix (Fin n) (Fin n) (Polynomial F)} (hM : IsUnit M.det) :
      IsUnit (M.map ψ).det := (RingHom.map_det ψ M).symm ▸ hM.map ψ
  have hA_K := hmap_snf hSNFA
  have hB_K := hmap_snf hSNFB
  rw [show (Matrix.charmatrix A).map ψ = Matrix.charmatrix (A.map φ) from
    (Matrix.charmatrix_map A φ).symm] at hA_K
  rw [show (Matrix.charmatrix B).map ψ = Matrix.charmatrix (B.map φ) from
    (Matrix.charmatrix_map B φ).symm, ← hPQ₀] at hB_K
  have hassoc := smithNormalForm_associated_unique (hdet_map hPA) (hdet_map hQA) hA_K
    (fun i j hij => Polynomial.map_dvd φ (hdvdA i j hij))
    ((Matrix.det_mul (PB.map ψ) P₀).symm ▸ (hdet_map hPB).mul hP₀)
    ((Matrix.det_mul Q₀ (QB.map ψ)).symm ▸ hQ₀.mul (hdet_map hQB))
    (by simpa only [Matrix.mul_assoc] using hB_K)
    (fun i j hij => Polynomial.map_dvd φ (hdvdB i j hij))
  have hdiag_eq : (fun i : Fin (min n n) =>
        (List.replicate (n - (invariantFactors F A).length) 1 ++ invariantFactors F A)[i.val]?.getD
          1) =
      (fun i : Fin (min n n) =>
        (List.replicate (n - (invariantFactors F B).length) 1 ++ invariantFactors F B)[i.val]?.getD
          1) :=
    funext fun i => Polynomial.map_injective φ φ.injective <|
      Polynomial.eq_of_monic_of_associated ((hmonA i).map φ) ((hmonB i).map φ) (hassoc i)
  rw [hdiag_eq, ← hSNFB] at hSNFA
  exact (isConj_iff_charmatrix_equiv A B).mpr (unimodular_equiv_of_eq hPA hQA hPB hQB hSNFA)

private def intertwinerSubmodule {F : Type u} [Field F] {d₁ d₂ : ℕ}
    (C₁ : Matrix (Fin d₁) (Fin d₁) F) (C₂ : Matrix (Fin d₂) (Fin d₂) F) :
    Submodule F (Matrix (Fin d₁) (Fin d₂) F) where
  carrier := {Y | C₁ * Y = Y * C₂}
  add_mem' := fun hX hY =>
    (Matrix.mul_add ..).trans <| (congrArg₂ (· + ·) hX hY).trans (Matrix.add_mul ..).symm
  zero_mem' := (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
  smul_mem' := fun c {_} hX =>
    (Matrix.mul_smul ..).trans <| (congrArg (c • ·) hX).trans (Matrix.smul_mul ..).symm

private theorem finrank_intertwiner_companionMat {F : Type u} [Field F] {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) {f₁ f₂ : Polynomial F}
    (hf₁ : f₁.Monic) (hf₂ : f₂.Monic) (hdeg₁ : f₁.natDegree = d₁) (hdeg₂ : f₂.natDegree = d₂)
    (hdvd : f₁ ∣ f₂ ∨ f₂ ∣ f₁) :
    Module.finrank F (intertwinerSubmodule (companionMat d₁ f₁) (companionMat d₂ f₂)) =
      min d₁ d₂ := by
  set C₁ := companionMat d₁ f₁
  set C₂ := companionMat d₂ f₂
  let K : Submodule F (Fin d₁ → F) := LinearMap.ker (Polynomial.aeval C₁ f₂).mulVecLin
  have hcol_rec (Y : Matrix (Fin d₁) (Fin d₂) F) (hY : C₁ * Y = Y * C₂) : ∀ j : Fin d₂,
      Y.mulVec (Pi.single j 1) = (C₁ ^ j.val).mulVec (Y.mulVec (Pi.single ⟨0, hd₂⟩ 1)) := by
    rintro ⟨j, hj⟩
    induction j with
    | zero => simp only [pow_zero, Matrix.one_mulVec]
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih (Nat.lt_of_succ_lt hj), Matrix.mulVec_mulVec,
        hY, ← Matrix.mulVec_mulVec, companionMat_mulVec_single_lt f₂ j hj]
  have hsum_aeval (v : Fin d₁ → F) : (Polynomial.aeval C₁ f₂).mulVec v =
      (C₁ ^ d₂).mulVec v + ∑ j : Fin d₂, f₂.coeff j.val • (C₁ ^ j.val).mulVec v := by
    conv_lhs => rw [monic_eq_X_pow_add_sum hf₂ hdeg₂]
    simp only [map_add, map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.add_mulVec,
      Matrix.sum_mulVec, Matrix.smul_mulVec, ← Fin.sum_univ_eq_sum_range]
  have hY_coeff (Y : Matrix (Fin d₁) (Fin d₂) F) (v : Fin d₁ → F)
      (hcol : ∀ c : Fin d₂, Y.mulVec (Pi.single c 1) = (C₁ ^ c.val).mulVec v) :
      Y.mulVec (fun c : Fin d₂ => -f₂.coeff c.val) =
        -(∑ c : Fin d₂, f₂.coeff c.val • (C₁ ^ c.val).mulVec v) := by
    rw [pi_eq_sum_univ' (fun c : Fin d₂ => -f₂.coeff c.val), Matrix.mulVec_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_smul, hcol c, neg_smul]
  let φ : intertwinerSubmodule C₁ C₂ ≃ₗ[F] K :=
    { toFun := fun Y => ⟨Y.val.mulVec (Pi.single ⟨0, hd₂⟩ 1), by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hsum_aeval,
          show C₁ ^ d₂ = C₁ * C₁ ^ (d₂ - 1) by rw [← pow_succ', Nat.sub_add_cancel hd₂],
          ← Matrix.mulVec_mulVec, ← hcol_rec Y.val Y.property ⟨d₂ - 1, by omega⟩,
          Matrix.mulVec_mulVec, Y.property, ← Matrix.mulVec_mulVec, companionMat_mulVec_last hd₂ f₂,
          hY_coeff Y.val _ (hcol_rec Y.val Y.property), neg_add_cancel]⟩
      invFun := fun v => ⟨Matrix.of fun i j => ((C₁ ^ j.val).mulVec v.val) i, by
        let Y : Matrix (Fin d₁) (Fin d₂) F := Matrix.of fun i j => ((C₁ ^ j.val).mulVec v.val) i
        have hcol_v : ∀ c, Y.mulVec (Pi.single c 1) = (C₁ ^ c.val).mulVec v.val :=
          Matrix.mulVec_single_one Y
        refine Matrix.ext fun i j => congrFun (?_ : (C₁ * Y).col j = (Y * C₂).col j) i
        rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hcol_v j]
        by_cases hj : j.val + 1 < d₂
        · rw [companionMat_mulVec_single_lt f₂ j.val hj, hcol_v ⟨j.val + 1, hj⟩,
            Matrix.mulVec_mulVec, ← pow_succ']
        · rw [show j = ⟨d₂ - 1, by omega⟩ from Fin.ext (show j.val = d₂ - 1 by omega),
            companionMat_mulVec_last hd₂ f₂, hY_coeff Y v.val hcol_v, Matrix.mulVec_mulVec,
            ← pow_succ', Nat.sub_add_cancel hd₂]
          exact eq_neg_of_add_eq_zero_left (hsum_aeval v.val ▸ v.property)⟩
      map_add' := fun X Y => Subtype.ext (Matrix.add_mulVec X.val Y.val _)
      map_smul' := fun c Y => Subtype.ext (Matrix.smul_mulVec c Y.val _)
      left_inv := fun Y => Subtype.ext (Matrix.ext fun i j => by
        simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply] using
          (congrFun (hcol_rec Y.val Y.property j) i).symm)
      right_inv := fun v => Subtype.ext (funext fun i => by
        simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply, pow_zero,
          Matrix.one_mulVec]) }
  rw [LinearEquiv.finrank_eq φ]
  rcases hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [Nat.min_eq_left (hdeg₁ ▸ hdeg₂ ▸ Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ hf₂.ne_zero),
      show K = ⊤ from eq_top_iff.mpr fun v _ => by
        simp only [K, C₁, LinearMap.mem_ker, Matrix.mulVecLin_apply, hq, map_mul,
          aeval_companionMat_self hd₁ hf₁ hdeg₁, zero_mul, Matrix.zero_mulVec],
      finrank_top, Module.finrank_fin_fun]
  · have hle : d₂ ≤ d₁ := hdeg₁ ▸ hdeg₂ ▸ Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ hf₁.ne_zero
    have hq_ne : q ≠ 0 := fun h0 => hf₁.ne_zero (by rw [hq, h0, mul_zero])
    have hmul_deg (g : Polynomial F) :
        q * g ∈ Polynomial.degreeLT F d₁ ↔ g ∈ Polynomial.degreeLT F d₂ := by
      rw [Polynomial.mem_degreeLT, Polynomial.mem_degreeLT, Polynomial.degree_mul,
        Polynomial.degree_eq_natDegree hq_ne,
        show (d₁ : WithBot ℕ) = (q.natDegree : WithBot ℕ) + (d₂ : WithBot ℕ) by
          exact_mod_cast (by rw [← hdeg₂, ← hdeg₁, hq, hf₂.natDegree_mul' hq_ne, add_comm] : _)]
      exact WithBot.add_lt_add_iff_left WithBot.coe_ne_bot
    let ψ : Polynomial.degreeLT F d₂ →ₗ[F] K :=
      { toFun := fun h => ⟨(Polynomial.aeval C₁ (q * h.val)).mulVec (Pi.single ⟨0, hd₁⟩ 1), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul,
            ← mul_assoc, ← hq, map_mul, aeval_companionMat_self hd₁ hf₁ hdeg₁, zero_mul,
            Matrix.zero_mulVec]⟩
        map_add' := fun _ _ => Subtype.ext <| by
          simp only [Submodule.coe_add, mul_add, map_add, Matrix.add_mulVec]
        map_smul' := fun _ _ => Subtype.ext <| by
          simp only [Submodule.coe_smul, mul_smul_comm, map_smul, Matrix.smul_mulVec,
            RingHom.id_apply] }
    rw [Nat.min_eq_right hle, ← LinearEquiv.finrank_eq (LinearEquiv.ofBijective ψ
        ⟨LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun a ha => (Submodule.mem_bot F).mpr <|
          Subtype.ext <| (mul_eq_zero.mp <|
            (Polynomial.degreeLTEquiv_eq_zero_iff_eq_zero ((hmul_deg a.val).mpr a.property)).mp <|
              (aeval_companionMat_mulVec_single_zero hd₁ f₁
                ((hmul_deg a.val).mpr a.property)).symm.trans
                (congrArg Subtype.val (LinearMap.mem_ker.mp ha))).resolve_left hq_ne,
        fun ⟨v, hv⟩ => by
          let p := (Polynomial.degreeLTEquiv F d₁).symm v
          have hpv := (aeval_companionMat_mulVec_single_zero hd₁ f₁ p.property).trans
            ((Polynomial.degreeLTEquiv F d₁).apply_symm_apply v)
          obtain ⟨r, hr⟩ : f₁ ∣ f₂ * p.val := (charpoly_and_minpoly_companionMat hf₁ hdeg₁).right ▸
            minpoly.dvd F C₁ (aeval_companionMat_eq_zero_of_mulVec_zero hd₁ f₁ _
              (by simpa only [map_mul, ← Matrix.mulVec_mulVec, hpv, Matrix.mulVecLin_apply] using
                LinearMap.mem_ker.mp hv))
          have hh : q * r = p.val := mul_left_cancel₀ hf₂.ne_zero (by rw [← mul_assoc, ← hq, hr])
          exact ⟨⟨r, (hmul_deg r).mp (hh ▸ p.property)⟩,
            Subtype.ext (show (Polynomial.aeval C₁ (q * r)).mulVec _ = v from hh ▸ hpv)⟩⟩),
      LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv F d₂), Module.finrank_fin_fun]

/-- Frobenius's exact centralizer dimension formula [Frobenius1878] for
`Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))` in terms of the degrees of the
invariant factors of `A` (valid for all `n ≥ 0`). -/
theorem finrank_matrixCentralizer (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    let fs := invariantFactors F A
    Module.finrank F (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      ∑ k : Fin fs.length, (2 * (fs.length - 1 - k.val) + 1) * (fs[k.val]'(k.isLt)).natDegree := by
  dsimp only
  set fs := invariantFactors F A
  obtain ⟨hmonic, hdeg, _, hchain, _⟩ := (invariantFactors_spec F A).left
  obtain ⟨φ, hφA⟩ := exists_algEquiv_blockDiagonal'_companionMat F A
  let d : Fin fs.length → ℕ := fun k => (fs[k.val]'(k.isLt)).natDegree
  let ι := (k : Fin fs.length) × Fin (d k)
  let Cblk (k : Fin fs.length) := companionMat (d k) (fs[k.val]'(k.isLt))
  let C : Matrix ι ι F := Matrix.blockDiagonal' Cblk
  have hmap_cent : Subalgebra.map φ.toAlgHom
      (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      Subalgebra.centralizer F ({C} : Set (Matrix ι ι F)) := by
    ext Y
    simp only [Subalgebra.mem_map, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq, AlgEquiv.coe_toAlgHom]
    exact ⟨fun ⟨X, hX, hXY⟩ =>
        hXY ▸ (show φ A = C from hφA) ▸ (map_mul φ A X).symm.trans (hX ▸ map_mul φ X A),
      fun hY => ⟨φ.symm Y, φ.injective <| by
        rw [map_mul, map_mul, hφA, φ.apply_symm_apply, hY], φ.apply_symm_apply Y⟩⟩
  rw [(Subalgebra.equivMapOfInjective _ φ.toAlgHom φ.injective).toLinearEquiv.finrank_eq, hmap_cent]
  have hCmul (M : Matrix ι ι F) (i j) (r c) :
      (C * M) ⟨i, r⟩ ⟨j, c⟩ = ∑ y : Fin (d i), Cblk i r y * M ⟨i, y⟩ ⟨j, c⟩ := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun x hx =>
      Finset.sum_eq_zero fun y _ => by
        simp only [C, Matrix.blockDiagonal'_apply_ne _ _ _ hx.symm, zero_mul]]
    simp only [C, Matrix.blockDiagonal'_apply_eq]
  have hmulC (M : Matrix ι ι F) (i j) (r c) :
      (M * C) ⟨i, r⟩ ⟨j, c⟩ = ∑ y : Fin (d j), M ⟨i, r⟩ ⟨j, y⟩ * Cblk j y c := by
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single j fun x hx =>
      Finset.sum_eq_zero fun y _ => by
        simp only [C, Matrix.blockDiagonal'_apply_ne _ _ _ hx, mul_zero]]
    simp only [C, Matrix.blockDiagonal'_apply_eq]
  let Φ : Subalgebra.centralizer F ({C} : Set (Matrix ι ι F)) ≃ₗ[F]
      (i : Fin fs.length) → (j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j) :=
    { toFun := fun Z i j => ⟨Matrix.of fun r c => Z.val ⟨i, r⟩ ⟨j, c⟩, Matrix.ext fun r c => by
        have hZ := congrFun (congrFun
          ((Subalgebra.mem_centralizer_iff (R := F)).mp Z.property C rfl) ⟨i, r⟩) ⟨j, c⟩
        rw [hCmul, hmulC] at hZ
        simpa only [Matrix.mul_apply, Matrix.of_apply] using hZ⟩
      invFun := fun B => ⟨Matrix.of fun p q => (B p.1 q.1).val p.2 q.2, by
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        exact Matrix.ext fun ⟨i, r⟩ ⟨j, c⟩ => by
          rw [hCmul, hmulC]
          simpa only [Matrix.mul_apply, Matrix.of_apply] using
            congrFun (congrFun (B i j).property r) c⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [LinearEquiv.finrank_eq Φ, Module.finrank_pi_fintype]
  have hinner (i : Fin fs.length) :
      Module.finrank F ((j : Fin fs.length) → intertwinerSubmodule (Cblk i) (Cblk j)) =
        ∑ j : Fin fs.length, d (min i j) := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (Monotone.map_min (f := d) fun a b hab => Polynomial.natDegree_le_of_dvd
      (isChain_dvd_getElem hchain hab b.isLt) (hmonic _ (List.getElem_mem b.isLt)).ne_zero).symm]
    exact finrank_intertwiner_companionMat (hdeg _ (List.getElem_mem i.isLt))
      (hdeg _ (List.getElem_mem j.isLt)) (hmonic _ (List.getElem_mem i.isLt))
      (hmonic _ (List.getElem_mem j.isLt)) rfl rfl
      ((le_total i.val j.val).imp (fun h => isChain_dvd_getElem hchain h j.isLt)
        (fun h => isChain_dvd_getElem hchain h i.isLt))
  simp_rw [hinner]
  have hsplit (i j : Fin fs.length) : d (min i j) =
      (if i ≤ j then d i else 0) + (if j < i then d j else 0) := by
    by_cases h : i ≤ j
    · simp only [min_eq_left h, h, not_lt.mpr h, ↓reduceIte, add_zero]
    · simp only [min_eq_right_of_lt (lt_of_not_ge h), h, lt_of_not_ge h, ↓reduceIte, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j : Fin fs.length => if j < i then d j else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul,
    show (Finset.univ.filter fun j : Fin fs.length => k ≤ j) = Finset.Ici k from
      Finset.ext fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ici],
    show (Finset.univ.filter fun j : Fin fs.length => k < j) = Finset.Ioi k from
      Finset.ext fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ioi],
    Fin.card_Ici, Fin.card_Ioi, show fs.length - k.val = fs.length - 1 - k.val + 1 by omega]
  ring

private theorem finrank_adjoin_singleton_eq_natDegree_minpoly {F : Type u} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    Module.finrank F (Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) =
      (minpoly F A).natDegree := by
  let S := Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))
  let : CommRing S := { (inferInstance : Ring S) with mul_comm := mul_comm }
  let x : S := ⟨A, Algebra.subset_adjoin rfl⟩
  have hx_int : IsIntegral F x :=
    (isIntegral_algHom_iff S.val Subtype.val_injective).mp (Matrix.isIntegral A)
  have hx_top : Algebra.adjoin F ({x} : Set S) = ⊤ := eq_top_iff.mpr fun ⟨y, hy⟩ _ => by
    dsimp only [S] at hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy ⊢
    obtain ⟨p, rfl⟩ := hy
    exact ⟨p, Subtype.ext (Polynomial.aeval_algHom_apply S.val x p).symm⟩
  rw [PowerBasis.finrank (PowerBasis.ofAdjoinEqTop hx_int hx_top), PowerBasis.ofAdjoinEqTop_dim,
    ← minpoly.algHom_eq S.val Subtype.val_injective x]
  rfl

/-- Complete nonderogatory (cyclic) matrix characterization [Frobenius1878] (valid for all `n : ℕ`,
including `n = 0`): `minpoly = charpoly` iff `finrank Z(A) = n` iff every matrix commuting with `A`
is a polynomial in `A`. -/
theorem minpoly_eq_charpoly_iff (F : Type u) [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    (minpoly F A = A.charpoly ↔
      Module.finrank F (Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))) = n) ∧
    (minpoly F A = A.charpoly ↔
      ∀ B : Matrix (Fin n) (Fin n) F,
        A * B = B * A → B ∈ Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmc : minpoly F A = A.charpoly :=
      (minpoly.subsingleton F A).trans Matrix.charpoly_isEmpty.symm
    exact ⟨iff_of_true hmc Module.finrank_zero_of_subsingleton,
      iff_of_true hmc fun B _ => Subsingleton.elim B 0 ▸ Subalgebra.zero_mem _⟩
  let S := Algebra.adjoin F ({A} : Set (Matrix (Fin n) (Fin n) F))
  let Z := Subalgebra.centralizer F ({A} : Set (Matrix (Fin n) (Fin n) F))
  have hcent : Module.finrank F Z = _ := finrank_matrixCentralizer F A
  obtain ⟨hrcf, hprod, hlast⟩ := invariantFactors_spec F A
  set fs := invariantFactors F A
  obtain ⟨_, hdeg, hsum, _, _⟩ := hrcf
  have hne : fs ≠ [] := fun h0 =>
    Nat.ne_of_gt hn (hsum.symm.trans (congrArg (fun l => (l.map Polynomial.natDegree).sum) h0))
  have h0_lt : 0 < fs.length := List.length_pos_of_ne_nil hne
  have hmin_last : minpoly F A = fs.getLast hne :=
    (Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans (hlast hn))).symm
  have hcp_deg : A.charpoly.natDegree = n :=
    (Matrix.charpoly_natDegree_eq_dim A).trans (Fintype.card_fin n)
  have hsum_fin : ∑ k : Fin fs.length, (fs[k.val]'(k.isLt)).natDegree = n :=
    (fin_sum_natDegree_eq_sum_map fs).trans hsum
  have hlen1_iff_min : minpoly F A = A.charpoly ↔ fs.length = 1 :=
    ⟨fun hmc => by
      have hdrop : (fs.dropLast.map Polynomial.natDegree).sum + n = n := by
        simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          ← hmin_last, hmc, hcp_deg] using
          (congrArg (fun l => (l.map Polynomial.natDegree).sum)
            (List.dropLast_append_getLast hne)).trans hsum
      have := length_le_sum_natDegree fs.dropLast fun f hf => hdeg f (List.dropLast_subset fs hf)
      rw [List.length_dropLast] at this
      omega,
    fun hlen1 => by
      obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp hlen1
      simp only [← hprod, hmin_last, hf, List.getLast_singleton, List.prod_singleton]⟩
  have hlen1_iff_cent : Module.finrank F Z = n ↔ fs.length = 1 :=
    ⟨fun hdim => by_contra fun hlen => absurd hdim <| ne_of_gt <| by
      rw [hcent, ← hsum_fin]
      exact Finset.sum_lt_sum (fun k _ => Nat.le_mul_of_pos_left _ (by omega))
        ⟨⟨0, h0_lt⟩, Finset.mem_univ _, lt_mul_of_one_lt_left (hdeg _ (List.getElem_mem h0_lt))
          (show 1 < 2 * (fs.length - 1 - 0) + 1 by omega)⟩,
    fun hlen1 => hcent.trans <| (Finset.sum_congr rfl fun k _ => by
      simp only [show fs.length - 1 - k.val = 0 by omega, mul_zero, zero_add, one_mul]).trans
      hsum_fin⟩
  have hfirst := hlen1_iff_min.trans hlen1_iff_cent.symm
  have hdim_S : Module.finrank F S.toSubmodule = (minpoly F A).natDegree :=
    finrank_adjoin_singleton_eq_natDegree_minpoly A
  refine ⟨hfirst, fun hmc B hAB => ?_, fun hall => hfirst.mpr <| le_antisymm
    ((Submodule.finrank_mono (s := Z.toSubmodule) (t := S.toSubmodule) fun B hB =>
      hall B ((Subalgebra.mem_centralizer_iff (R := F)).mp hB A rfl)).trans <|
      hdim_S ▸ (Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
        (Matrix.charpoly_monic A).ne_zero).trans_eq hcp_deg)
    (hcent ▸ hsum_fin ▸ Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ (by omega))⟩
  have hsub_eq : S.toSubmodule = Z.toSubmodule := Submodule.eq_of_le_of_finrank_eq
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr fun _ h => h ▸ rfl))
    ((hdim_S.trans (hmc ▸ hcp_deg)).trans (hfirst.mp hmc).symm)
  exact (hsub_eq.symm ▸ ((Subalgebra.mem_centralizer_iff (R := F)).mpr fun _ h => h ▸ hAB :
    B ∈ Z.toSubmodule) : B ∈ S.toSubmodule)

end Cslib.Matrix.FrobeniusRCF
