/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.InvariantTheory.NoetherMolien.NoetherBound
public import CslibFrontier.Init
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Molien's Hilbert-Series Theorem over Pure Algebra

Establishes T. Molien's (*Sitzungsber. Königl. Preuss. Akad. Wiss. Berlin*, 1897) Hilbert-series
theorem in characteristic zero and its `K`-valued positive-characteristic trace identity (mod
`char K`) whenever `(|G| : K) ≠ 0`, strictly over pure algebra without `Real` or `Complex`.

## Main results

- `Cslib.Algebra.InvariantTheory.molienDenom` and
  `Cslib.Algebra.InvariantTheory.molienSeriesCoeff`: the Molien denominator `det (I - X • M)` and
  the recursively defined formal inverse power-series coefficients `[X^d] det (I - X • M)⁻¹`.
- `Cslib.Algebra.InvariantTheory.molienDenom_mul_molienSeriesCoeff_eq_one_and_unique`: verifies
  `MolienSeriesInverseSpec M D`, certifying that `molienSeriesCoeff M` is the unique degree-`D`
  truncated formal inverse of `molienDenom M`.
- `Cslib.Algebra.InvariantTheory.molien_hilbert_series_of_card_ne_zero`: `K`-valued Molien trace
  identity `(|G| : K) * (finrank K (homogInvariants ρ d) : K) = ∑ g, molienSeriesCoeff (ρ g) d`
  whenever `(|G| : K) ≠ 0`.
- `Cslib.Algebra.InvariantTheory.molien_hilbert_series`: characteristic-zero specialization.

## Implementation notes

To avoid analytic eigenvalues or `Complex`, we pass via `algebraMap K (AlgebraicClosure K)` and
conjugate `M.map ι` to upper-triangular form (`exists_conj_upperTriangular`), built from three
elementary `GL(n + 1, L)` blocks (`swapRowColGL`, `firstColGL`, `blockLiftGL`). For an
upper-triangular matrix `U`, both `molienSeriesCoeff U d` and the trace of the induced linear
action on degree-`d` homogeneous polynomials equal `∑_{|α|=d} ∏_i U_{ii}^{α_i}`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.InvariantTheory

open scoped BigOperators
open Cslib.ForMathlib.MvPolynomial (linearSubst linearSubst_one)

universe u v

section MolienSeries

variable {K : Type v} [CommRing K] {n : ℕ}

/-- The Molien denominator `det(I - X • M) ∈ Polynomial K`. -/
@[expose] noncomputable def molienDenom (M : Matrix (Fin n) (Fin n) K) : Polynomial K :=
  ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
    (Polynomial.X : Polynomial K) • M.map Polynomial.C).det

/-- The formal power-series coefficients `[X^d] det(I - X • M)⁻¹` defined recursively. -/
@[expose] noncomputable def molienSeriesCoeff (M : Matrix (Fin n) (Fin n) K) : ℕ → K
  | 0 => 1
  | d + 1 => -∑ j ∈ (Finset.range (d + 1)).attach,
      (molienDenom M).coeff (d + 1 - j.val) * molienSeriesCoeff M j.val
termination_by d => d
decreasing_by exact Finset.mem_range.mp j.property

/-- A coefficient sequence `s : ℕ → K` is a degree-`D` truncated formal inverse of
`molienDenom M` when `(molienDenom M) * ∑_{d ≤ D} s(d) X^d ≡ 1 (mod X^{D + 1})`. -/
@[expose] def IsTruncatedMolienInverse (M : Matrix (Fin n) (Fin n) K) (D : ℕ) (s : ℕ → K) :
    Prop :=
  ∀ k ≤ D,
    (molienDenom M * ∑ d ∈ Finset.range (D + 1),
      Polynomial.C (s d) * Polynomial.X ^ d).coeff k =
    if k = 0 then 1 else 0

/-- Specification certifying that `molienSeriesCoeff M` is the unique degree-`D` truncated formal
inverse of `molienDenom M`. -/
structure MolienSeriesInverseSpec (M : Matrix (Fin n) (Fin n) K) (D : ℕ) : Prop where
  /-- `molienSeriesCoeff M` satisfies the truncated inverse identity through degree `D`. -/
  isInverse : IsTruncatedMolienInverse M D (molienSeriesCoeff M)
  /-- Any degree-`D` truncated formal inverse agrees with `molienSeriesCoeff M` through degree `D`.
  -/
  unique : ∀ s : ℕ → K, IsTruncatedMolienInverse M D s → ∀ d ≤ D, s d = molienSeriesCoeff M d

private theorem molienDenom_coeff_zero (M : Matrix (Fin n) (Fin n) K) :
    (molienDenom M).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, molienDenom]
  change (Polynomial.evalRingHom (0 : K)) _ = 1
  rw [RingHom.map_det]
  have hmap : ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • M.map Polynomial.C).map (Polynomial.evalRingHom (0 : K)) =
      (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom]
    split_ifs <;> simp
  change (((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • M.map Polynomial.C).map
      (Polynomial.evalRingHom (0 : K))).det = 1
  rw [hmap, Matrix.det_one]

private theorem coeff_sum_C_mul_X_pow {R : Type*} [CommRing R] (s : ℕ → R) (D b : ℕ) :
    (∑ d ∈ Finset.range (D + 1), Polynomial.C (s d) * Polynomial.X ^ d).coeff b =
      if b ≤ D then s b else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private theorem molienSeriesCoeff_succ (M : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    molienSeriesCoeff M (d + 1) =
      -∑ j ∈ Finset.range (d + 1),
        (molienDenom M).coeff (d + 1 - j) * molienSeriesCoeff M j := by
  rw [molienSeriesCoeff]
  congr 1
  exact Finset.sum_attach (Finset.range (d + 1))
    (fun j => (molienDenom M).coeff (d + 1 - j) * molienSeriesCoeff M j)

private theorem coeff_molienDenom_mul_trunc {D k : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (s : ℕ → K) (hk : k ≤ D) :
    (molienDenom M * ∑ d ∈ Finset.range (D + 1),
      Polynomial.C (s d) * Polynomial.X ^ d).coeff k =
    ∑ j ∈ Finset.range (k + 1), (molienDenom M).coeff (k - j) * s j := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_bij (fun p _ => p.snd) ?_ ?_ ?_ ?_
  · intro p hp
    have hadd := Finset.mem_antidiagonal.mp hp
    rw [Finset.mem_range]
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := Finset.mem_antidiagonal.mp hp₁
    have h2 := Finset.mem_antidiagonal.mp hp₂
    exact Prod.ext (by omega) heq
  · intro j hj
    have hjlt := Finset.mem_range.mp hj
    exact ⟨(k - j, j), Finset.mem_antidiagonal.mpr (by omega), rfl⟩
  · intro p hp
    have hadd := Finset.mem_antidiagonal.mp hp
    have hfst : p.fst = k - p.snd := by omega
    rw [hfst, coeff_sum_C_mul_X_pow s D p.snd, ite_eq_left (by omega)]

/-- `molienSeriesCoeff M` is the unique truncated formal inverse of `molienDenom M`. -/
theorem molienDenom_mul_molienSeriesCoeff_eq_one_and_unique {D : ℕ}
    (M : Matrix (Fin n) (Fin n) K) : MolienSeriesInverseSpec M D where
  isInverse k hk := by
    rw [coeff_molienDenom_mul_trunc M (molienSeriesCoeff M) hk]
    cases k with
    | zero =>
      simp [molienDenom_coeff_zero, molienSeriesCoeff]
    | succ d =>
      rw [Finset.sum_range_succ, Nat.sub_self, molienDenom_coeff_zero, one_mul,
        ite_eq_right (Nat.succ_ne_zero d), molienSeriesCoeff_succ, add_neg_cancel]
  unique s hs d hd := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      have hk := hs d hd
      rw [coeff_molienDenom_mul_trunc M s hd] at hk
      cases d with
      | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
          molienDenom_coeff_zero, one_mul, ↓reduceIte] at hk
        rw [molienSeriesCoeff]
        exact hk
      | succ d =>
        rw [Finset.sum_range_succ, Nat.sub_self, molienDenom_coeff_zero, one_mul,
          ite_eq_right (Nat.succ_ne_zero d)] at hk
        have hsum_eq : ∑ j ∈ Finset.range (d + 1), (molienDenom M).coeff (d + 1 - j) * s j =
            ∑ j ∈ Finset.range (d + 1),
              (molienDenom M).coeff (d + 1 - j) * molienSeriesCoeff M j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt := Finset.mem_range.mp hj
          rw [ih j hjlt (by omega)]
        rw [hsum_eq] at hk
        rw [molienSeriesCoeff_succ]
        exact eq_neg_of_add_eq_zero_right hk

private theorem molienDenom_conj (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (U : Matrix (Fin n) (Fin n) K) :
    molienDenom (Q.val * U * Q⁻¹.val) = molienDenom U := by
  let QP : Matrix (Fin n) (Fin n) (Polynomial K) := Q.val.map Polynomial.C
  let QPi : Matrix (Fin n) (Fin n) (Polynomial K) := Q⁻¹.val.map Polynomial.C
  have hQQi : QP * QPi = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.map_one Polynomial.C (map_zero _) (map_one _)]
  have hQiQ : QPi * QP = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one Polynomial.C (map_zero _) (map_one _)]
  have hmat : (1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) • (Q.val * U * Q⁻¹.val).map Polynomial.C =
      QP * ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • U.map Polynomial.C) * QPi := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hQQi, Matrix.mul_smul, Matrix.smul_mul]
  rw [molienDenom, molienDenom, hmat, Matrix.det_mul, Matrix.det_mul,
    mul_comm (QP.det * _), ← mul_assoc, ← Matrix.det_mul, hQiQ, Matrix.det_one, one_mul]

private theorem molienSeriesCoeff_conj (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (U : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    molienSeriesCoeff (Q.val * U * Q⁻¹.val) d = molienSeriesCoeff U d := by
  have hspec := molienDenom_mul_molienSeriesCoeff_eq_one_and_unique (D := d) (Q.val * U * Q⁻¹.val)
  refine (hspec.unique (molienSeriesCoeff U) (fun k hk => ?_) d le_rfl).symm
  rw [molienDenom_conj]
  exact (molienDenom_mul_molienSeriesCoeff_eq_one_and_unique (D := d) U).isInverse k hk

private theorem molienDenom_map {L : Type*} [CommRing L] (ι : K →+* L)
    (M : Matrix (Fin n) (Fin n) K) :
    molienDenom (M.map ι) = (molienDenom M).map ι := by
  rw [molienDenom, molienDenom]
  change _ = (Polynomial.mapRingHom ι) _
  rw [RingHom.map_det]
  change _ = (((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) • M.map Polynomial.C).map (Polynomial.mapRingHom ι)).det
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem molienSeriesCoeff_map {L : Type*} [CommRing L] (ι : K →+* L)
    (M : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    molienSeriesCoeff (M.map ι) d = ι (molienSeriesCoeff M d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => simp only [molienSeriesCoeff, map_one]
    | succ d =>
      rw [molienSeriesCoeff, molienSeriesCoeff, map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, molienDenom_map, Polynomial.coeff_map, ih j.val (Finset.mem_range.mp j.property)]

end MolienSeries

section HomogeneousTrace

private abbrev MonomIdx (n d : ℕ) :=
  {α : Fin n → ℕ // α ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
    fun α => ∑ i : Fin n, α i = d}

private theorem mem_monomIdx_iff {n d : ℕ} (α : Fin n → ℕ) :
    (α ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
      fun α => ∑ i : Fin n, α i = d) ↔ ∑ i : Fin n, α i = d := by
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · intro h
    exact h.right
  · intro hsum
    refine ⟨fun i => Finset.mem_range.mpr ?_, hsum⟩
    have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

private theorem monomBasis_invFun_mem (K : Type*) [Field K] (n d : ℕ) (c : MonomIdx n d →₀ K) :
    (∑ α : MonomIdx n d,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (c α)) ∈
      MvPolynomial.homogeneousSubmodule (Fin n) K d := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ => ?_
  refine MvPolynomial.isHomogeneous_monomial (c α) ?_
  change ∑ i ∈ (Finsupp.equivFunOnFinite.symm α.val).support,
      (Finsupp.equivFunOnFinite.symm α.val) i = d
  rw [Finset.sum_subset (Finset.subset_univ _)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  exact (mem_monomIdx_iff α.val).mp α.property

private theorem monomBasis_left_inv (K : Type*) [Field K] (n d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin n) K d) :
    (∑ α : MonomIdx n d,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val)
        ((Finsupp.equivFunOnFinite.symm fun α : MonomIdx n d =>
          p.val.coeff (Finsupp.equivFunOnFinite.symm α.val)) α)) = p.val := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp_rw [Finsupp.coe_equivFunOnFinite_symm, MvPolynomial.coeff_monomial]
  by_cases hsum : ∑ i : Fin n, m i = d
  · let α₀ : MonomIdx n d := ⟨(m : Fin n → ℕ), (mem_monomIdx_iff _).mpr hsum⟩
    rw [Finset.sum_eq_single α₀]
    · have hm : Finsupp.equivFunOnFinite.symm α₀.val = m :=
        Finsupp.equivFunOnFinite.symm_apply_apply m
      rw [hm, ite_eq_left rfl]
    · intro α _ hne
      refine ite_eq_right fun heq => hne (Subtype.ext ?_)
      have h1 := congrArg Finsupp.equivFunOnFinite heq
      rw [Finsupp.equivFunOnFinite.apply_symm_apply] at h1
      exact h1.symm
    · intro hnot
      exact absurd (Finset.mem_univ α₀) hnot
  · have h0 : p.val.coeff m = 0 := by
      by_contra hne
      have hw := (MvPolynomial.mem_homogeneousSubmodule d p.val).mp p.property hne
      rw [Finsupp.weight_apply] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hw
      exact hsum hw
    rw [h0]
    refine Finset.sum_eq_zero fun α _ => ?_
    refine ite_eq_right fun heq => hsum ?_
    have h1 : ∀ i : Fin n, m i = α.val i := fun i => by
      rw [heq, Finsupp.coe_equivFunOnFinite_symm]
    simp_rw [h1]
    exact (mem_monomIdx_iff α.val).mp α.property

private theorem monomBasis_right_inv (K : Type*) [Field K] (n d : ℕ) (c : MonomIdx n d →₀ K) :
    (Finsupp.equivFunOnFinite.symm fun α : MonomIdx n d =>
      (∑ β : MonomIdx n d,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β.val) (c β)).coeff
          (Finsupp.equivFunOnFinite.symm α.val)) = c := by
  ext α
  simp only [Finsupp.coe_equivFunOnFinite_symm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single α]
  · rw [ite_eq_left rfl]
  · intro β _ hne
    exact ite_eq_right fun heq =>
        hne (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective heq.symm))
  · intro hnot
    exact absurd (Finset.mem_univ α) hnot

private noncomputable def monomBasis (K : Type*) [Field K] (n d : ℕ) :
    Module.Basis (MonomIdx n d) K (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
  Module.Basis.ofRepr
    { toFun := fun p =>
        Finsupp.equivFunOnFinite.symm fun α =>
          p.val.coeff (Finsupp.equivFunOnFinite.symm α.val)
      map_add' := fun p q => Finsupp.ext fun _ =>
        DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p.val q.val) _
      map_smul' := fun r p => Finsupp.ext fun _ =>
        DFunLike.congr_fun (AddMonoidAlgebra.coeff_smul r p.val) _
      invFun := fun c =>
        ⟨∑ α : MonomIdx n d,
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (c α),
          monomBasis_invFun_mem K n d c⟩
      left_inv := fun p => Subtype.ext (monomBasis_left_inv K n d p)
      right_inv := monomBasis_right_inv K n d }

private theorem monomBasis_apply (K : Type*) [Field K] (n d : ℕ) (α : MonomIdx n d) :
    (monomBasis K n d α).val =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (1 : K) := by
  change (∑ β : MonomIdx n d,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β.val)
        (Finsupp.single α (1 : K) β)) = _
  rw [Finset.sum_eq_single α]
  · rw [Finsupp.single_eq_same]
  · intro β _ hne
    rw [Finsupp.single_eq_of_ne hne, MvPolynomial.monomial_zero]
  · intro hnot
    exact absurd (Finset.mem_univ α) hnot

private theorem monomBasis_repr_apply (K : Type*) [Field K] (n d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin n) K d) (α : MonomIdx n d) :
    (monomBasis K n d).repr p α = p.val.coeff (Finsupp.equivFunOnFinite.symm α.val) :=
  rfl

private noncomputable def homogAct {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    Module.End K (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
  (linearSubst M.transpose).toLinearMap.restrict fun _ hf => by
    simpa only [linearSubst, AlgHom.toLinearMap_apply, MvPolynomial.mem_homogeneousSubmodule,
      one_mul] using hf.aeval _ fun i =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
          MvPolynomial.isHomogeneous_C_mul_X (M.transpose i j) j

private theorem homogAct_mul {K : Type*} [Field K] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    homogAct (M * N) d = (homogAct M d).comp (homogAct N d) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change linearSubst (M * N).transpose p.val =
    linearSubst M.transpose (linearSubst N.transpose p.val)
  rw [Matrix.transpose_mul, MvPolynomial.linearSubst_linearSubst]

private theorem homogAct_one {K : Type*} [Field K] {n : ℕ} (d : ℕ) :
    homogAct (1 : Matrix (Fin n) (Fin n) K) d = LinearMap.id := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  change linearSubst (1 : Matrix (Fin n) (Fin n) K).transpose p.val = p.val
  rw [Matrix.transpose_one, linearSubst_one]

private theorem trace_homogAct_conj {K : Type*} [Field K] {n : ℕ}
    (Q : Matrix.GeneralLinearGroup (Fin n) K) (U : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    LinearMap.trace K _ (homogAct (Q.val * U * Q⁻¹.val) d) =
      LinearMap.trace K _ (homogAct U d) := by
  let e : MvPolynomial.homogeneousSubmodule (Fin n) K d ≃ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin n) K d :=
    { toLinearMap := homogAct Q.val d
      invFun := homogAct Q⁻¹.val d
      left_inv := fun p =>
        congrArg (fun f : Module.End K _ => f p)
          ((homogAct_mul Q⁻¹.val Q.val d).symm.trans (by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, homogAct_one]))
      right_inv := fun p =>
        congrArg (fun f : Module.End K _ => f p)
          ((homogAct_mul Q.val Q⁻¹.val d).symm.trans (by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, homogAct_one])) }
  have hconj : homogAct (Q.val * U * Q⁻¹.val) d = e.conj (homogAct U d) := by
    ext p
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, e]
    rw [homogAct_mul, homogAct_mul]
    rfl
  rw [hconj]
  exact LinearMap.trace_conj' (homogAct U d) e

private theorem trace_homogAct_map {K L : Type*} [Field K] [Field L] {n : ℕ}
    (ι : K →+* L) (M : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    ι (LinearMap.trace K _ (homogAct M d)) = LinearMap.trace L _ (homogAct (M.map ι) d) := by
  have hcomm : ∀ f : MvPolynomial (Fin n) K,
      MvPolynomial.map ι (linearSubst M.transpose f) =
        linearSubst (M.map ι).transpose (MvPolynomial.map ι f) := by
    have hhom : (MvPolynomial.map ι).comp (linearSubst M.transpose).toRingHom =
        (linearSubst (M.map ι).transpose).toRingHom.comp (MvPolynomial.map ι) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
          MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
          MvPolynomial.algebraMap_eq]
      · intro i
        simp [linearSubst]
    intro f
    exact RingHom.congr_fun hhom f
  rw [LinearMap.trace_eq_matrix_trace K (monomBasis K n d),
    LinearMap.trace_eq_matrix_trace L (monomBasis L n d),
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, monomBasis_repr_apply]
  change ι ((linearSubst M.transpose (monomBasis K n d α).val).coeff
      (Finsupp.equivFunOnFinite.symm α.val)) =
    (linearSubst (M.map ι).transpose (monomBasis L n d α).val).coeff
      (Finsupp.equivFunOnFinite.symm α.val)
  rw [monomBasis_apply, monomBasis_apply]
  have h1 := congrArg (fun p : MvPolynomial (Fin n) L =>
      p.coeff (Finsupp.equivFunOnFinite.symm α.val))
    (hcomm (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (1 : K)))
  rw [MvPolynomial.coeff_map, MvPolynomial.map_monomial, map_one (f := ι)] at h1
  exact h1

end HomogeneousTrace

section UpperTriangularization

variable {L : Type*} [Field L]

/-- Involution in `GL(n + 1, L)` swapping coordinates `0` and `j₀`. -/
private def swapRowColGL {n : ℕ} (j₀ : Fin (n + 1)) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) L :=
  let Smat : Matrix (Fin (n + 1)) (Fin (n + 1)) L :=
    Matrix.of fun i j => if i = Equiv.swap (0 : Fin (n + 1)) j₀ j then 1 else 0
  have hsq : Smat * Smat = 1 := by
    ext i k
    simp only [Smat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ j : Fin (n + 1),
        (if i = Equiv.swap (0 : Fin (n + 1)) j₀ j then (1 : L) else 0) *
          (if j = Equiv.swap (0 : Fin (n + 1)) j₀ k then 1 else 0) =
        if j = Equiv.swap (0 : Fin (n + 1)) j₀ k then
          (if i = Equiv.swap (0 : Fin (n + 1)) j₀ j then (1 : L) else 0)
        else 0 := by
      intro j
      split_ifs <;> simp
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Equiv.swap_apply_self]
  ⟨Smat, Smat, hsq, hsq⟩

private theorem swapRowColGL_inv {n : ℕ} (j₀ : Fin (n + 1)) :
    (swapRowColGL (L := L) j₀)⁻¹ = swapRowColGL j₀ :=
  Units.ext rfl

private theorem swapRowColGL_mulVec {n : ℕ} (j₀ : Fin (n + 1))
    (x : Fin (n + 1) → L) (i : Fin (n + 1)) :
    Matrix.mulVec (swapRowColGL j₀).val x i = x (Equiv.swap (0 : Fin (n + 1)) j₀ i) := by
  simp only [Matrix.mulVec, dotProduct, swapRowColGL, Matrix.of_apply]
  have hterm : ∀ k : Fin (n + 1),
      (if i = Equiv.swap (0 : Fin (n + 1)) j₀ k then (1 : L) else 0) * x k =
      if k = Equiv.swap (0 : Fin (n + 1)) j₀ i then x k else 0 := by
    intro k
    have hiff : i = Equiv.swap (0 : Fin (n + 1)) j₀ k ↔
        k = Equiv.swap (0 : Fin (n + 1)) j₀ i := by
      constructor
      · intro h
        rw [h, Equiv.swap_apply_self]
      · intro h
        rw [h, Equiv.swap_apply_self]
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem firstColMat_mul_inv {n : ℕ} (w : Fin (n + 1) → L) (hw0 : w 0 ≠ 0) :
    (Matrix.of fun i j : Fin (n + 1) => if j = 0 then w i else if i = j then 1 else 0) *
      (Matrix.of fun i j : Fin (n + 1) =>
        if j = 0 then (if i = 0 then (w 0)⁻¹ else -(w 0)⁻¹ * w i)
        else if i = j then 1 else 0) = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.succ_ne_zero, ↓reduceIte]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte]
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      have hrest : ∑ x : Fin n,
          (if (0 : Fin (n + 1)) = x.succ then (1 : L) else 0) * (-(w 0)⁻¹ * w x.succ) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [ite_eq_right (Fin.succ_ne_zero x).symm, zero_mul]
      rw [hrest, add_zero, mul_inv_cancel₀ hw0]
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      have hterm : ∀ x : Fin n,
          (if i'.succ = x.succ then (1 : L) else 0) * (-(w 0)⁻¹ * w x.succ) =
          if x = i' then -(w 0)⁻¹ * w i'.succ else 0 := by
        intro x
        by_cases hxi : x = i'
        · subst hxi
          simp only [↓reduceIte, one_mul]
        · rw [ite_eq_right (fun h => hxi (Fin.succ_injective _ h).symm), ite_eq_right hxi,
            zero_mul]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_eq_right hi]
      field_simp [hw0]
      ring
  · obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
    simp only [Fin.succ_ne_zero, (Fin.succ_ne_zero k').symm, ↓reduceIte, mul_zero, zero_add]
    have hterm : ∀ x : Fin n,
        (if i = x.succ then (1 : L) else 0) * (if x.succ = k'.succ then (1 : L) else 0) =
        if x = k' then (if i = k'.succ then (1 : L) else 0) else 0 := by
      intro x
      by_cases hxk : x = k'
      · subst hxk
        simp only [↓reduceIte, mul_one]
      · rw [ite_eq_right (fun h => hxk (Fin.succ_injective _ h)), ite_eq_right hxk, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Elementary invertible matrix with first column `w` (`w 0 ≠ 0`) and remaining columns standard
basis vectors. -/
private def firstColGL {n : ℕ} (w : Fin (n + 1) → L) (hw0 : w 0 ≠ 0) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) L :=
  ⟨Matrix.of fun i j => if j = 0 then w i else if i = j then 1 else 0,
   Matrix.of fun i j =>
     if j = 0 then (if i = 0 then (w 0)⁻¹ else -(w 0)⁻¹ * w i)
     else if i = j then 1 else 0,
   firstColMat_mul_inv w hw0, mul_eq_one_comm.mp (firstColMat_mul_inv w hw0)⟩

/-- Block-diagonal lift `1 ⊕ A` from `n × n` to `(n + 1) × (n + 1)` matrices. -/
private def blockLiftMat {n : ℕ} (A : Matrix (Fin n) (Fin n) L) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) L :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => A i' j') j) i

private theorem blockLiftMat_zero_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) L) :
    blockLiftMat A 0 0 = 1 := rfl

private theorem blockLiftMat_zero_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (j : Fin n) :
    blockLiftMat A 0 j.succ = 0 := rfl

private theorem blockLiftMat_succ_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (i : Fin n) :
    blockLiftMat A i.succ 0 = 0 := rfl

private theorem blockLiftMat_succ_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    blockLiftMat A i.succ j.succ = A i j := rfl

private theorem blockLiftMat_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) L) :
    blockLiftMat A * blockLiftMat B = blockLiftMat (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockLiftMat_zero_zero, blockLiftMat_zero_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockLiftMat_zero_zero, blockLiftMat_zero_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockLiftMat_succ_zero, blockLiftMat_succ_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockLiftMat_zero_succ, blockLiftMat_succ_zero,
      blockLiftMat_succ_succ]

private theorem blockLiftMat_one {n : ℕ} :
    blockLiftMat (1 : Matrix (Fin n) (Fin n) L) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [blockLiftMat_zero_zero]
  · simp [blockLiftMat_zero_succ, (Fin.succ_ne_zero j').symm]
  · simp [blockLiftMat_succ_zero, Fin.succ_ne_zero i']
  · simp [blockLiftMat_succ_succ, Matrix.one_apply]

private def blockLiftGL {n : ℕ} (Q₀ : Matrix.GeneralLinearGroup (Fin n) L) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) L :=
  ⟨blockLiftMat Q₀.val, blockLiftMat Q₀⁻¹.val,
    by rw [blockLiftMat_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, blockLiftMat_one],
    by rw [blockLiftMat_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, blockLiftMat_one]⟩

/-- Every square matrix over an algebraically closed field is conjugate in `GL(n, L)` to an
upper-triangular matrix. -/
private theorem exists_conj_upperTriangular [IsAlgClosed L] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) L),
      ∃ (Q : Matrix.GeneralLinearGroup (Fin n) L) (U : Matrix (Fin n) (Fin n) L),
        (∀ i j : Fin n, j < i → U i j = 0) ∧ M = Q.val * U * Q⁻¹.val
  | 0, M => ⟨1, M, fun i => Fin.elim0 i, by simp⟩
  | n + 1, M => by
    -- Pick an eigenvector `v ≠ 0` of `M` and swap a nonzero entry `v j₀ ≠ 0` into slot `0`.
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (M.mulVecLin)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have hMv : Matrix.mulVec M v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hex_j : ∃ j₀ : Fin (n + 1), v j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    rcases hex_j with ⟨j₀, hj₀⟩
    let S := swapRowColGL (L := L) j₀
    let w : Fin (n + 1) → L := Matrix.mulVec S.val v
    have hw0 : w 0 ≠ 0 := by
      change Matrix.mulVec S.val v 0 ≠ 0
      rw [swapRowColGL_mulVec, Equiv.swap_apply_left]
      exact hj₀
    have hMw : Matrix.mulVec (S.val * M * S.val) w = μ • w := by
      have hS_inv : S⁻¹ = S := swapRowColGL_inv j₀
      have hSS : S.val * S.val = 1 := by
        calc S.val * S.val = S.val * S⁻¹.val := by rw [hS_inv]
          _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc Matrix.mulVec (S.val * M * S.val) (Matrix.mulVec S.val v)
          = Matrix.mulVec (S.val * M * (S.val * S.val)) v := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Matrix.mulVec (S.val * M) v := by rw [hSS, Matrix.mul_one]
        _ = Matrix.mulVec S.val (Matrix.mulVec M v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Matrix.mulVec S.val (μ • v) := by rw [hMv]
        _ = μ • Matrix.mulVec S.val v := Matrix.mulVec_smul _ _ _
    -- Conjugate by `firstColGL w hw0` so the first column vanishes below the diagonal.
    let E := firstColGL w hw0
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) L := E⁻¹.val * (S.val * M * S.val) * E.val
    have hM₁_col0 : ∀ i : Fin n, M₁ i.succ 0 = 0 := by
      intro i
      let e0 : Fin (n + 1) → L := fun j => if j = 0 then 1 else 0
      have hEe0 : Matrix.mulVec E.val e0 = w := by
        ext k
        simp [Matrix.mulVec, dotProduct, E, firstColGL, e0]
      have hM₁e0 : Matrix.mulVec M₁ e0 = μ • e0 := by
        calc Matrix.mulVec M₁ e0
            = Matrix.mulVec E⁻¹.val
                (Matrix.mulVec (S.val * M * S.val) (Matrix.mulVec E.val e0)) := by
              simp only [M₁, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Matrix.mulVec E⁻¹.val (μ • w) := by rw [hEe0, hMw]
          _ = μ • Matrix.mulVec E⁻¹.val (Matrix.mulVec E.val e0) := by
              rw [hEe0, Matrix.mulVec_smul]
          _ = μ • e0 := by rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, Matrix.one_mulVec]
      have hcol : M₁ i.succ 0 = Matrix.mulVec M₁ e0 i.succ := by
        simp [Matrix.mulVec, dotProduct, e0]
      rw [hcol, hM₁e0, Pi.smul_apply, smul_eq_mul]
      simp only [e0, Fin.succ_ne_zero, ↓reduceIte, mul_zero]
    -- Recursively triangularize the trailing `n × n` block and lift by `blockLiftGL`.
    let M₂ : Matrix (Fin n) (Fin n) L := M₁.submatrix Fin.succ Fin.succ
    obtain ⟨Q₀, U₀, hU₀_tri, hM₂_eq⟩ := exists_conj_upperTriangular M₂
    let B := blockLiftGL Q₀
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) L := B⁻¹.val * M₁ * B.val
    refine ⟨S * E * B, U, ?_, ?_⟩
    · intro i j hji
      refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun i' hji' => ?_) i hji
      refine Fin.cases (fun _ => ?_) (fun j' hlt => ?_) j hji'
      · have hU0 : U i'.succ 0 = ∑ x : Fin n, Q₀⁻¹.val i' x * M₁ x.succ 0 := by
          change (blockLiftMat Q₀⁻¹.val * M₁ * blockLiftMat Q₀.val) i'.succ 0 = _
          simp [Matrix.mul_apply, Fin.sum_univ_succ, blockLiftMat_zero_zero,
            blockLiftMat_succ_zero, blockLiftMat_succ_succ]
        rw [hU0]
        exact Finset.sum_eq_zero fun x _ => by rw [hM₁_col0 x, mul_zero]
      · have hsub : U.submatrix Fin.succ Fin.succ = Q₀⁻¹.val * M₂ * Q₀.val := by
          ext a b
          change (blockLiftMat Q₀⁻¹.val * M₁ * blockLiftMat Q₀.val) a.succ b.succ = _
          simp [Matrix.mul_apply, Fin.sum_univ_succ, M₂, blockLiftMat_zero_succ,
            blockLiftMat_succ_zero, blockLiftMat_succ_succ]
        have hU0 : Q₀⁻¹.val * M₂ * Q₀.val = U₀ := by
          rw [hM₂_eq]
          simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mul]
          rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
        have hU_sub : U i'.succ j'.succ = U₀ i' j' :=
          congrFun (congrFun (hsub.trans hU0) i') j'
        rw [hU_sub]
        exact hU₀_tri i' j' (Fin.succ_lt_succ_iff.mp hlt)
    · have hU_eq : U = (S * E * B)⁻¹.val * M * (S * E * B).val := by
        simp only [U, M₁, mul_inv_rev, Units.val_mul, S, swapRowColGL_inv, Matrix.mul_assoc]
      rw [hU_eq]
      simp only [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mul]
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

private theorem molienSeriesCoeff_of_upperTriangular {n : ℕ}
    (U : Matrix (Fin n) (Fin n) L) (hU : ∀ i j : Fin n, j < i → U i j = 0) (d : ℕ) :
    molienSeriesCoeff U d = ∑ α : MonomIdx n d, ∏ i : Fin n, U i i ^ α.val i := by
  -- For upper-triangular `U`, `molienDenom U = ∏ i, (1 - U i i * X)`.
  have hdenom : molienDenom U = ∏ i : Fin n, (1 - Polynomial.C (U i i) * Polynomial.X) := by
    rw [molienDenom, Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [mul_comm Polynomial.X]
    · intro i j hji
      have hne : i ≠ j := ne_of_gt hji
      simp [hne, hU i j hji]
  let s : ℕ → L := fun k => ∑ α : MonomIdx n k, ∏ i : Fin n, U i i ^ α.val i
  have hspec := molienDenom_mul_molienSeriesCoeff_eq_one_and_unique (D := d) U
  refine (hspec.unique s (fun k hk => ?_) d le_rfl).symm
  -- Truncate each geometric factor `∑_{a ≤ d} (U i i * X)^a` and match coefficients through `d`.
  let Q : Polynomial L :=
    ∏ i : Fin n, ∑ a ∈ Finset.range (d + 1), (Polynomial.C (U i i) * Polynomial.X) ^ a
  have hQ_coeff : ∀ j ≤ d, Q.coeff j = s j := by
    intro j hj
    have hQexp : Q = ∑ α ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1)),
        Polynomial.C (∏ i : Fin n, U i i ^ α i) * Polynomial.X ^ (∑ i : Fin n, α i) := by
      simp only [Q, Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp_rw [mul_pow, ← map_pow]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [hQexp]
    change (Polynomial.lcoeff L j) _ = _
    rw [map_sum]
    have hterm : ∀ α ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1)),
        (Polynomial.lcoeff L j)
          (Polynomial.C (∏ i : Fin n, U i i ^ α i) * Polynomial.X ^ (∑ i : Fin n, α i)) =
        if ∑ i : Fin n, α i = j then ∏ i : Fin n, U i i ^ α i else 0 := by
      intro α _
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hsum : ∑ i : Fin n, α i = j
      · rw [hsum, ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right hsum, ite_eq_right (Ne.symm hsum), mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter
          (fun α => ∑ i : Fin n, α i = j) =
        (Fintype.piFinset fun _ : Fin n => Finset.range (j + 1)).filter
          (fun α => ∑ i : Fin n, α i = j) := by
      ext α
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      constructor
      · rintro ⟨_, hsum⟩
        refine ⟨fun i => ?_, hsum⟩
        have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · rintro ⟨h1, hsum⟩
        refine ⟨fun i => ?_, hsum⟩
        have := h1 i
        omega
    rw [hfilt]
    exact (Finset.sum_attach _ _).symm
  have htrunc_eq : (molienDenom U * ∑ m ∈ Finset.range (d + 1),
      Polynomial.C (s m) * Polynomial.X ^ m).coeff k = (molienDenom U * Q).coeff k := by
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hadd := Finset.mem_antidiagonal.mp hp
    congr 1
    rw [hQ_coeff p.snd (by omega), coeff_sum_C_mul_X_pow s d p.snd, ite_eq_left (by omega)]
  rw [htrunc_eq, hdenom, ← Finset.prod_mul_distrib]
  have hgeom : ∀ i : Fin n,
      (1 - Polynomial.C (U i i) * Polynomial.X) *
        ∑ a ∈ Finset.range (d + 1), (Polynomial.C (U i i) * Polynomial.X) ^ a =
      1 + (-(Polynomial.C (U i i) * Polynomial.X) ^ (d + 1)) := by
    intro i
    rw [mul_comm, geom_sum_mul_neg, sub_eq_add_neg]
  simp_rw [hgeom]
  rw [Finset.prod_add]
  change (Polynomial.lcoeff L k) _ = _
  rw [map_sum]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin n))]
  · simp only [Finset.prod_const_one, Finset.sdiff_self, Finset.prod_empty, mul_one,
      Polynomial.lcoeff_apply, Polynomial.coeff_one]
  · intro S _ hne
    have hcompl_ne : ((Finset.univ : Finset (Fin n)) \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hne (Finset.eq_univ_of_forall fun i => hempty (Finset.mem_univ i))
    have hprod_eq : (∏ _i ∈ S, (1 : Polynomial L)) *
        ∏ i ∈ Finset.univ \ S, -(Polynomial.C (U i i) * Polynomial.X) ^ (d + 1) =
        Polynomial.C (∏ i ∈ Finset.univ \ S, (-(U i i) ^ (d + 1))) *
          Polynomial.X ^ ((Finset.univ \ S).card * (d + 1)) := by
      rw [Finset.prod_const_one, one_mul]
      have hfactor : ∀ i : Fin n,
          -(Polynomial.C (U i i) * Polynomial.X) ^ (d + 1) =
          Polynomial.C (-(U i i) ^ (d + 1)) * Polynomial.X ^ (d + 1) := by
        intro i
        rw [mul_pow, ← map_pow, map_neg, neg_mul]
      simp_rw [hfactor]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, ← pow_mul, mul_comm (d + 1)]
    rw [hprod_eq, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hge : d + 1 ≤ ((Finset.univ : Finset (Fin n)) \ S).card * (d + 1) := by
      have hpos : 1 ≤ ((Finset.univ : Finset (Fin n)) \ S).card := hcompl_ne.card_pos
      nlinarith
    rw [ite_eq_right (by omega), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hnot

private theorem trace_homogAct_of_upperTriangular {n : ℕ}
    (U : Matrix (Fin n) (Fin n) L) (hU : ∀ i j : Fin n, j < i → U i j = 0) (d : ℕ) :
    LinearMap.trace L _ (homogAct U d) =
      ∑ α : MonomIdx n d, ∏ i : Fin n, U i i ^ α.val i := by
  rw [LinearMap.trace_eq_matrix_trace L (monomBasis L n d), Matrix.trace]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, monomBasis_repr_apply]
  let βf : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm β.val
  change (linearSubst U.transpose (monomBasis L n d β).val).coeff βf = _
  rw [monomBasis_apply]
  have hβsum : ∑ i : Fin n, βf i = d := by
    simp only [βf, Finsupp.coe_equivFunOnFinite_symm]
    exact (mem_monomIdx_iff β.val).mp β.property
  obtain ⟨v, hv⟩ := exists_fin_prod_X_eq_monomial (K := L) βf hβsum
  rw [← hv, map_prod]
  -- Upper-triangularity restricts each `linearSubst U.transpose (X (v r))` to indices `i ≤ v r`.
  have hXact : ∀ r : Fin d,
      linearSubst U.transpose (MvPolynomial.X (v r)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ v r),
          MvPolynomial.C (U i (v r)) * MvPolynomial.X i := by
    intro r
    simp only [linearSubst, MvPolynomial.aeval_X, Matrix.transpose_apply]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hgt : v r < i := by
      rw [Finset.mem_filter] at hi
      push Not at hi
      exact hi (Finset.mem_univ i)
    rw [hU i (v r) hgt, map_zero, zero_mul]
  simp_rw [hXact]
  rw [Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  have hv_mem : v ∈ Fintype.piFinset (fun r : Fin d =>
      Finset.univ.filter (fun i : Fin n => i ≤ v r)) := by
    rw [Fintype.mem_piFinset]
    intro r
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hprodX_eq : ∀ (g : Fin d → Fin n),
      ∏ r : Fin d, (MvPolynomial.X (g r) : MvPolynomial (Fin n) L) =
        MvPolynomial.monomial (∑ r : Fin d, Finsupp.single (g r) (1 : ℕ)) (1 : L) := by
    intro g
    have haux : ∀ s : Finset (Fin d),
        ∏ r ∈ s, (MvPolynomial.X (g r) : MvPolynomial (Fin n) L) =
          MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (g r) 1) (1 : L) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.monomial_zero', map_one]
      | @insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
    exact haux Finset.univ
  have hμv : (∑ r : Fin d, Finsupp.single (v r) (1 : ℕ)) = βf := by
    have heq := (hprodX_eq v).symm.trans hv
    have hc := congrArg (fun p : MvPolynomial (Fin n) L => p.coeff βf) heq
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl] at hc
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hc
    exact zero_ne_one hc
  -- Only the diagonal choice `f = v` reproduces the monomial `βf`, by coordinate-sum monotonicity.
  have hterm : ∀ f ∈ Fintype.piFinset (fun r : Fin d =>
        Finset.univ.filter (fun i : Fin n => i ≤ v r)),
      (∏ r : Fin d, (MvPolynomial.C (U (f r) (v r)) * MvPolynomial.X (f r))).coeff βf =
      if f = v then ∏ r : Fin d, U (v r) (v r) else 0 := by
    intro f hf
    have hfle : ∀ r : Fin d, f r ≤ v r :=
      fun r => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf r)).right
    let μf : Fin n →₀ ℕ := ∑ r : Fin d, Finsupp.single (f r) 1
    have hprod_mon : (∏ r : Fin d, (MvPolynomial.C (U (f r) (v r)) * MvPolynomial.X (f r))) =
        MvPolynomial.monomial μf (∏ r : Fin d, U (f r) (v r)) := by
      rw [Finset.prod_mul_distrib, ← map_prod, hprodX_eq f, MvPolynomial.C_mul_monomial, mul_one]
    rw [hprod_mon, MvPolynomial.coeff_monomial]
    have hiff : μf = βf ↔ f = v := by
      constructor
      · intro hμ
        have hsum_val : ∑ r : Fin d, (f r).val = ∑ r : Fin d, (v r).val := by
          have hwt : ∀ g : Fin d → Fin n,
              ∑ r : Fin d, (g r).val =
                ∑ i : Fin n, (∑ r : Fin d, Finsupp.single (g r) (1 : ℕ)) i * i.val := by
            intro g
            have h1 : ∀ i : Fin n,
                (∑ r : Fin d, Finsupp.single (g r) (1 : ℕ)) i * i.val =
                  ∑ r : Fin d, Finsupp.single (g r) (1 : ℕ) i * i.val := by
              intro i
              rw [sum_apply, Finset.sum_mul]
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Finsupp.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          rw [hwt f, hwt v]
          change ∑ i : Fin n, μf i * i.val =
            ∑ i : Fin n, (∑ r : Fin d, Finsupp.single (v r) (1 : ℕ)) i * i.val
          rw [hμ, hμv]
        funext r
        apply Fin.ext
        exact (Finset.sum_eq_sum_iff_of_le (f := fun r => (f r).val) (g := fun r => (v r).val)
          (fun r' _ => hfle r')).mp hsum_val r (Finset.mem_univ r)
      · intro hfv
        subst hfv
        exact hμv
    by_cases hfv : f = v
    · rw [ite_eq_left (hiff.mpr hfv).symm, ite_eq_left hfv, hfv]
    · rw [ite_eq_right (fun h => hfv (hiff.mp h.symm)), ite_eq_right hfv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hv_mem]
  -- Group `∏ r, U (v r) (v r)` by index `i : Fin n` to recover `∏ i, U i i ^ β.val i`.
  have hfib : ∏ r : Fin d, U (v r) (v r) =
      ∏ i : Fin n, ∏ _r ∈ Finset.univ.filter (fun r : Fin d => v r = i), U i i := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n)))
      (fun _ _ => Finset.mem_univ _) (fun r => U (v r) (v r))]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r hr => ?_
    rw [(Finset.mem_filter.mp hr).right]
  rw [hfib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_const]
  congr 1
  have hi := congrArg (fun f : Fin n →₀ ℕ => f i) hμv
  rw [sum_apply] at hi
  simp only [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id, eq_comm (a := i)] at hi
  rw [← Finsupp.coe_equivFunOnFinite_symm (f := β.val)]
  exact hi

end UpperTriangularization

section MolienTheorem

variable {G : Type u} {K : Type v} [Group G] [Fintype G] [Field K] {n : ℕ}

private theorem trace_homogAct_eq_molienSeriesCoeff (M : Matrix (Fin n) (Fin n) K) (d : ℕ) :
    LinearMap.trace K _ (homogAct M d) = molienSeriesCoeff M d := by
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  apply ι.injective
  rw [trace_homogAct_map ι M d, ← molienSeriesCoeff_map ι M d]
  obtain ⟨Q, U, hU, hMU⟩ := exists_conj_upperTriangular (M.map ι)
  rw [hMU, trace_homogAct_conj Q U d, molienSeriesCoeff_conj Q U d,
    trace_homogAct_of_upperTriangular U hU d, molienSeriesCoeff_of_upperTriangular U hU d]

/-- `K`-valued positive-characteristic Molien trace identity (mod `char K`) whenever
`(|G| : K) ≠ 0`. -/
theorem molien_hilbert_series_of_card_ne_zero (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (hG : (Fintype.card G : K) ≠ 0) (d : ℕ) :
    (Fintype.card G : K) * (Module.finrank K (homogInvariants ρ d) : K) =
      ∑ g : G, molienSeriesCoeff (ρ g).val d := by
  let V := MvPolynomial.homogeneousSubmodule (Fin n) K d
  let P : Module.End K V := (Fintype.card G : K)⁻¹ • ∑ g : G, homogAct (ρ g).val d
  let pSub : Submodule K V := (homogInvariants ρ d).comap V.subtype
  have hRey := reynoldsOp_isReynoldsProjection ρ hG
  -- Identify `P` as the Reynolds projection onto `pSub ≃ₗ[K] homogInvariants ρ d`.
  have hP_val : ∀ v : V, (P v).val = reynoldsOp ρ v.val := by
    intro v
    simp only [P, reynoldsOp, LinearMap.smul_apply, LinearMap.sum_apply, SetLike.val_smul]
    congr 1
    exact map_sum V.subtype _ _
  have hProj : LinearMap.IsProj pSub P := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · change (P v).val ∈ homogInvariants ρ d
      rw [hP_val]
      exact ⟨reynoldsOp_isHomogeneous ρ v.property, hRey.mem_invariant v.val⟩
    · apply Subtype.ext
      rw [hP_val]
      exact hRey.apply_eq_self hv.right
  -- Compute `trace P` via `IsProj.trace` and via `trace_homogAct_eq_molienSeriesCoeff`.
  have hVfin : FiniteDimensional K V :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin n) K d)
  have hpfin : Module.Finite K pSub := Module.Finite.of_injective pSub.subtype Subtype.val_injective
  have hkfin : Module.Finite K (LinearMap.ker P) :=
    Module.Finite.of_injective (LinearMap.ker P).subtype Subtype.val_injective
  have hpfree : Module.Free K pSub := Module.Free.of_divisionRing K pSub
  have hkfree : Module.Free K (LinearMap.ker P) := Module.Free.of_divisionRing K (LinearMap.ker P)
  have htr_proj : LinearMap.trace K V P = (Module.finrank K pSub : K) :=
    LinearMap.IsProj.trace hProj
  have hequiv : pSub ≃ₗ[K] homogInvariants ρ d :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨⟨y.val, y.property.left⟩, y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hequiv.finrank_eq] at htr_proj
  have htr_sum : LinearMap.trace K V P =
      (Fintype.card G : K)⁻¹ * ∑ g : G, molienSeriesCoeff (ρ g).val d := by
    simp only [P, map_smul, map_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => trace_homogAct_eq_molienSeriesCoeff (ρ g).val d
  rw [htr_proj] at htr_sum
  calc (Fintype.card G : K) * (Module.finrank K (homogInvariants ρ d) : K)
      = (Fintype.card G : K) *
          ((Fintype.card G : K)⁻¹ * ∑ g : G, molienSeriesCoeff (ρ g).val d) := by rw [htr_sum]
    _ = ((Fintype.card G : K) * (Fintype.card G : K)⁻¹) *
          ∑ g : G, molienSeriesCoeff (ρ g).val d := by ring
    _ = ∑ g : G, molienSeriesCoeff (ρ g).val d := by rw [mul_inv_cancel₀ hG, one_mul]

/-- **Molien's (1897) Hilbert-series theorem** in characteristic zero (`0 Real`, `0 Complex`). -/
theorem molien_hilbert_series [CharZero K] (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (d : ℕ) :
    (Fintype.card G : K) * (Module.finrank K (homogInvariants ρ d) : K) =
      ∑ g : G, molienSeriesCoeff (ρ g).val d :=
  molien_hilbert_series_of_card_ne_zero ρ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) d

end MolienTheorem

end Cslib.Algebra.InvariantTheory
