/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CslibFrontier.Foundations.Algebra.CentralSimpleAlgebrasBrauerGroupAndFrobeniusDivAlg
import CslibFrontier.Foundations.LinearAlgebra.Matrix.SchurComplement

/-!
# Quadratic Complexification Norm, Levy–Desplanques, Gershgorin, and Fiedler–Pták `M`-Matrices

Topology-free matrix-norm, eigenvalue-localization, and nonsingular `M`-matrix theory over
arbitrary linearly ordered commutative rings and fields `F`, without `ℝ`, `ℂ`, or `Topology`,
privately reusing `Cslib.Algebra.BrauerAndCentralSimple.instFactNotSqNegOne` for the field
structure on `QuadraticAlgebra F (-1) 0` and `Cslib.ForMathlib.Matrix.det_eq_pivot_mul_schur` /
`Cslib.ForMathlib.Matrix.isUnit_and_inv_pivot_schur` (`SchurComplement.lean`) for top-left pivot
Schur-complement determinant and inverse factorizations.

## Scope relative to Mathlib

Mathlib's `Mathlib.LinearAlgebra.Matrix.Gershgorin` proves Gershgorin disc containment
(`eigenvalue_mem_ball`) and strict-diagonal-dominance nonsingularity
(`det_ne_zero_of_sum_row_lt_diag`) over `[NormedField K]` using metric-space norms, and
`Mathlib.LinearAlgebra.Matrix.ZMatrix` proves a positive-definite spectral bound for Z-matrices.
This module develops a purely algebraic, topology-free counterpart over arbitrary linearly ordered
commutative rings and fields `F`: `gershgorin_disc_quadratic` bounds complexified eigenvalues in
`QuadraticAlgebra F (-1) 0` for matrices `A` with entries in `F` (narrower than Gershgorin's 1931
statement over `M_n(ℂ)`), `levy_desplanques_det_pos_of_diag_dom` establishes `0 < A.det`, and the
Fiedler–Pták theorems characterize nonsingular `M`-matrices among arbitrary Z-matrices `M`
(`∀ i j, i ≠ j → M i j ≤ 0`).

## Main definitions

* `Cslib.LinearAlgebra.GershgorinAndMMatrix.sylvesterLeadingMinor`: leading `(k + 1) × (k + 1)`
  principal minor determinant of a matrix on `Fin n` (with subtype-determinant characterization
  `Cslib.LinearAlgebra.GershgorinAndMMatrix.sylvesterLeadingMinor_eq_subtype_det`).

## Main results

* `Cslib.LinearAlgebra.GershgorinAndMMatrix.quadraticNegOne_norm_sum_le`,
  `Cslib.LinearAlgebra.GershgorinAndMMatrix.quadraticNegOne_norm_sum_eq_pair_dot`,
  `Cslib.LinearAlgebra.GershgorinAndMMatrix.exists_max_quadraticNegOne_norm`: square-root-free
  Lagrange Cauchy–Schwarz triangle inequality, equality condition, and maximizer helper on
  `QuadraticAlgebra F (-1) 0`.
* `Cslib.LinearAlgebra.GershgorinAndMMatrix.gershgorin_disc_quadratic`,
  `Cslib.LinearAlgebra.GershgorinAndMMatrix.gershgorin_disc_real`: Gershgorin disc containment over
  `QuadraticAlgebra F (-1) 0` and `F` for matrices with entries in `F`.
* `Cslib.LinearAlgebra.GershgorinAndMMatrix.levy_desplanques_isUnit`,
  `Cslib.LinearAlgebra.GershgorinAndMMatrix.levy_desplanques_det_pos_of_diag_dom`: Levy–Desplanques
  strict-diagonal-dominance invertibility and positive determinant.
* `Cslib.LinearAlgebra.GershgorinAndMMatrix.fiedler_ptak_mMatrix_inv_nonneg_iff`,
  `Cslib.LinearAlgebra.GershgorinAndMMatrix.fiedler_ptak_mMatrix_sylvester_iff`,
  `Cslib.LinearAlgebra.GershgorinAndMMatrix.fiedler_ptak_mMatrix_principal_det_pos`: Fiedler–Pták
  nonsingular `M`-matrix characterizations for Z-matrices `M` (`∀ i j, i ≠ j → M i j ≤ 0`).

## References

Historical credits below record standard bibliographic metadata; exact section/theorem locators
were not directly verified against primary PDFs.

* S. Gershgorin, "Über die Abgrenzung der Eigenwerte einer Matrix", *Izv. Akad. Nauk SSSR Ser.
  Fiz.-Mat.* (1931), no. 6, 749–754.
* L. Lévy, "Sur la possibilité de l'équilibre électrique", *C. R. Acad. Sci. Paris* 93 (1881),
  706–708.
* J. Desplanques, "Théorème d'algèbre", *J. Math. Spéc.* (3) 1 (1887), 12–13.
* M. Fiedler and V. Pták, "On matrices with non-positive off-diagonal elements and positive
  principal minors", *Czechoslovak Math. J.* 12 (87) (1962), 382–400.
-/

public section

namespace Cslib.LinearAlgebra.GershgorinAndMMatrix

open scoped BigOperators Matrix
open Cslib.ForMathlib.Matrix (det_eq_pivot_mul_schur isUnit_and_inv_pivot_schur)

universe u

/-! ### 1. Square-root-free Cauchy–Schwarz norm bounds on `QuadraticAlgebra F (-1) 0` -/

private theorem quadraticNegOne_norm_eq {F : Type u} [CommRing F]
    (z : QuadraticAlgebra F (-1) 0) :
    QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
  simp only [QuadraticAlgebra.norm_def, neg_mul, one_mul, sub_neg_eq_add, zero_mul, add_zero, sq]

private theorem quadraticNegOne_norm_nonneg {F : Type u} [CommRing F] [LinearOrder F]
    [IsOrderedRing F] (z : QuadraticAlgebra F (-1) 0) :
    0 ≤ QuadraticAlgebra.norm z :=
  quadraticNegOne_norm_eq z ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem quadraticNegOne_pair_dot_le {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] (z w : QuadraticAlgebra F (-1) 0) {r s : F}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hz : QuadraticAlgebra.norm z ≤ r ^ 2) (hw : QuadraticAlgebra.norm w ≤ s ^ 2) :
    z.re * w.re + z.im * w.im ≤ r * s := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hr hs)
  have hmul := mul_le_mul hz hw (quadraticNegOne_norm_nonneg w) (sq_nonneg r)
  rw [quadraticNegOne_norm_eq, quadraticNegOne_norm_eq] at hmul
  nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]

private theorem quadraticNegOne_norm_sum_eq_sum_dots {F : Type u} [CommRing F] {ι : Type*}
    (s : Finset ι) (zs : ι → QuadraticAlgebra F (-1) 0) :
    QuadraticAlgebra.norm (∑ j ∈ s, zs j) =
      ∑ j ∈ s, ∑ k ∈ s, ((zs j).re * (zs k).re + (zs j).im * (zs k).im) := by
  rw [quadraticNegOne_norm_eq,
    show (∑ j ∈ s, zs j).re = ∑ j ∈ s, (zs j).re from map_sum (QuadraticAlgebra.reₗ (-1) 0) zs s,
    show (∑ j ∈ s, zs j).im = ∑ j ∈ s, (zs j).im from map_sum (QuadraticAlgebra.imₗ (-1) 0) zs s,
    sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm

/-- Square-root-free Lagrange Cauchy–Schwarz triangle inequality for `QuadraticAlgebra.norm` on
`QuadraticAlgebra F (-1) 0` over any linearly ordered commutative ring `F` and finite index set. -/
theorem quadraticNegOne_norm_sum_le {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {ι : Type*} (s : Finset ι)
    (zs : ι → QuadraticAlgebra F (-1) 0) (rs : ι → F)
    (hr : ∀ j ∈ s, 0 ≤ rs j) (hzr : ∀ j ∈ s, QuadraticAlgebra.norm (zs j) ≤ rs j ^ 2) :
    QuadraticAlgebra.norm (∑ j ∈ s, zs j) ≤ (∑ j ∈ s, rs j) ^ 2 := by
  rw [quadraticNegOne_norm_sum_eq_sum_dots, sq, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk =>
    quadraticNegOne_pair_dot_le (zs j) (zs k) (hr j hj) (hr k hk) (hzr j hj) (hzr k hk)

/-- Equality characterization in `quadraticNegOne_norm_sum_le`: if the squared-norm triangle
inequality holds with equality, then every pairwise real dot product attains its Cauchy–Schwarz
upper bound `rs j * rs k`. -/
theorem quadraticNegOne_norm_sum_eq_pair_dot {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {ι : Type*} {s : Finset ι}
    {zs : ι → QuadraticAlgebra F (-1) 0} {rs : ι → F}
    (hr : ∀ j ∈ s, 0 ≤ rs j) (hzr : ∀ j ∈ s, QuadraticAlgebra.norm (zs j) ≤ rs j ^ 2)
    (heq : QuadraticAlgebra.norm (∑ j ∈ s, zs j) = (∑ j ∈ s, rs j) ^ 2)
    {j k : ι} (hj : j ∈ s) (hk : k ∈ s) :
    (zs j).re * (zs k).re + (zs j).im * (zs k).im = rs j * rs k := by
  rw [quadraticNegOne_norm_sum_eq_sum_dots, sq, Finset.sum_mul_sum] at heq
  have hle : ∀ a ∈ s, ∀ b ∈ s, (zs a).re * (zs b).re + (zs a).im * (zs b).im ≤ rs a * rs b :=
    fun a ha b hb => quadraticNegOne_pair_dot_le _ _ (hr a ha) (hr b hb) (hzr a ha) (hzr b hb)
  have h1 := (Finset.sum_eq_sum_iff_of_le fun a ha => Finset.sum_le_sum (hle a ha)).mp heq j hj
  exact (Finset.sum_eq_sum_iff_of_le (hle j hj)).mp h1 k hk

/-- Every nonzero vector `z : ι → QuadraticAlgebra F (-1) 0` on a finite index type attains a
strictly positive maximum norm at some coordinate `i₀`. -/
theorem exists_max_quadraticNegOne_norm {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {ι : Type*} [Finite ι] {z : ι → QuadraticAlgebra F (-1) 0}
    (hzne : z ≠ 0) :
    ∃ i₀ : ι, z i₀ ≠ 0 ∧ 0 < QuadraticAlgebra.norm (z i₀) ∧
      ∀ j : ι, QuadraticAlgebra.norm (z j) ≤ QuadraticAlgebra.norm (z i₀) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hzne
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun j => QuadraticAlgebra.norm (z j))
    ⟨i, Finset.mem_univ i⟩
  have hpos₀ : 0 < QuadraticAlgebra.norm (z i₀) := (lt_of_le_of_ne (quadraticNegOne_norm_nonneg _)
    fun h => hi <| ((add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _)).mp
      ((quadraticNegOne_norm_eq (z i)).symm.trans h.symm)).elim fun hre him =>
        QuadraticAlgebra.ext (sq_eq_zero_iff.mp hre) (sq_eq_zero_iff.mp him)).trans_le
    (hi₀ i (Finset.mem_univ i))
  exact ⟨i₀, fun h => hpos₀.ne' (h ▸ QuadraticAlgebra.norm_zero), hpos₀,
    fun j => hi₀ j (Finset.mem_univ j)⟩

/-! ### 2. Gershgorin disc containment and Levy–Desplanques diagonal dominance -/

/-- **S. A. Gershgorin's Disc Containment Theorem (1931, `QuadraticAlgebra F (-1) 0`):** every
complexified eigenvalue `mu : QuadraticAlgebra F (-1) 0` of `A` lies in some squared-norm disc
`QuadraticAlgebra.norm (mu - algebraMap F _ (A i i)) ≤ (∑_{j ≠ i} |A i j|) ^ 2`. -/
theorem gershgorin_disc_quadratic {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) {mu : QuadraticAlgebra F (-1) 0}
    (hmu : (A.charpoly.map (algebraMap F (QuadraticAlgebra F (-1) 0))).eval mu = 0) :
    ∃ i : Fin n,
      QuadraticAlgebra.norm (mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i i)) ≤
        (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j|) ^ 2 := by
  rw [← Matrix.charpoly_map A _, Matrix.eval_charpoly, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal] at hmu
  obtain ⟨z, hzne, hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmu
  obtain ⟨i₀, hzi₀_ne, hnorm_pos, hi₀max⟩ := exists_max_quadraticNegOne_norm hzne
  refine ⟨i₀, ?_⟩
  have hrow : mu - algebraMap F _ (A i₀ i₀) =
      ∑ j ∈ Finset.univ.erase i₀, algebraMap F _ (A i₀ j) * (z j * (z i₀)⁻¹) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hMz
    have h := sub_eq_zero.mp (congrFun hMz i₀)
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at h
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h
    apply mul_right_cancel₀ hzi₀_ne
    rw [Finset.sum_mul, sub_mul, sub_eq_iff_eq_add, add_comm, h]
    exact congrArg (algebraMap F _ (A i₀ i₀) * z i₀ + ·)
      (Finset.sum_congr rfl fun j _ => by simp only [mul_assoc, inv_mul_cancel₀ hzi₀_ne, mul_one])
  rw [hrow]
  refine quadraticNegOne_norm_sum_le _ _ (fun j => |A i₀ j|) (fun _ _ => abs_nonneg _) fun j _ => ?_
  rw [map_mul, map_mul, QuadraticAlgebra.norm_algebraMap,
    show QuadraticAlgebra.norm (z i₀)⁻¹ = (QuadraticAlgebra.norm (z i₀))⁻¹ from
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hzi₀_ne, map_one]), ← sq_abs]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hi₀max j)
    (inv_nonneg.mpr hnorm_pos.le)).trans_eq (mul_inv_cancel₀ hnorm_pos.ne'))
    (sq_nonneg _)).trans_eq (mul_one _)

/-- **S. A. Gershgorin's Disc Containment Theorem (1931, Ordered Field `F`):** every eigenvalue
`lam : F` of `A` lies in some Gershgorin interval `|lam - A i i| ≤ ∑_{j ≠ i} |A i j|`. -/
theorem gershgorin_disc_real {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) {lam : F} (hlam : A.charpoly.eval lam = 0) :
    ∃ i : Fin n, |lam - A i i| ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| := by
  obtain ⟨i, hi⟩ := gershgorin_disc_quadratic A
    (by rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hlam, map_zero])
  rw [← map_sub, QuadraticAlgebra.norm_algebraMap, ← sq_abs] at hi
  exact ⟨i, le_of_sq_le_sq hi (Finset.sum_nonneg fun _ _ => abs_nonneg _)⟩

/-- **Levy–Desplanques Invertibility Theorem (All Ordered Fields):** every strictly row diagonally
dominant matrix `A` over a linearly ordered field `F` is invertible over both `F` and
`QuadraticAlgebra F (-1) 0`. -/
theorem levy_desplanques_isUnit {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hdom : ∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < |A i i|) :
    IsUnit A ∧ IsUnit (A.map (algebraMap F (QuadraticAlgebra F (-1) 0))) := by
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨i, hi⟩ := gershgorin_disc_real A (by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, zero_smul,
        zero_sub, Matrix.det_neg, hdet0, mul_zero])
    rw [zero_sub, abs_neg] at hi
    exact (hdom i).not_ge hi
  exact ⟨hA, hA.map (RingHom.mapMatrix (algebraMap F (QuadraticAlgebra F (-1) 0)))⟩

/-- **Levy–Desplanques Positive-Determinant Theorem (All Ordered Fields):** if every diagonal entry
strictly exceeds the sum of absolute values of off-diagonal entries in its row, then `0 < A.det`. -/
theorem levy_desplanques_det_pos_of_diag_dom {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) F},
      (∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < A i i) →
      0 < A.det
  | 0, A, _ => (Matrix.det_fin_zero (A := A)).symm ▸ zero_lt_one
  | m + 1, A, hdom => by
    have hd_pos : 0 < A 0 0 := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans_lt (hdom 0)
    rw [det_eq_pivot_mul_schur A hd_pos.ne']
    refine mul_pos hd_pos (levy_desplanques_det_pos_of_diag_dom fun i => ?_)
    have hdom0 : |A 0 i.succ| + ∑ j ∈ Finset.univ.erase i, |A 0 j.succ| < A 0 0 := by
      linarith [hdom 0, Fin.sum_univ_succ (fun k : Fin (m + 1) => |A 0 k|),
        Finset.add_sum_erase Finset.univ (fun k : Fin (m + 1) => |A 0 k|) (Finset.mem_univ 0),
        Finset.add_sum_erase Finset.univ (fun j : Fin m => |A 0 j.succ|) (Finset.mem_univ i)]
    have hdomi : |A i.succ 0| + ∑ j ∈ Finset.univ.erase i, |A i.succ j.succ| < A i.succ i.succ := by
      linarith [hdom i.succ, Fin.sum_univ_succ (fun k : Fin (m + 1) => |A i.succ k|),
        Finset.add_sum_erase Finset.univ (fun k : Fin (m + 1) => |A i.succ k|)
          (Finset.mem_univ i.succ),
        Finset.add_sum_erase Finset.univ (fun j : Fin m => |A i.succ j.succ|) (Finset.mem_univ i)]
    have htri : ∑ j ∈ Finset.univ.erase i, |A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ| ≤
        (∑ j ∈ Finset.univ.erase i, |A i.succ j.succ|) +
        |A i.succ 0| * (A 0 0)⁻¹ * ∑ j ∈ Finset.univ.erase i, |A 0 j.succ| := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => (abs_sub _ _).trans_eq
        (by rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)])
    have hbound0 := mul_le_mul_of_nonneg_left
      (by linarith : ∑ j ∈ Finset.univ.erase i, |A 0 j.succ| ≤ A 0 0 - |A 0 i.succ|)
      (mul_nonneg (abs_nonneg (A i.succ 0)) (inv_nonneg.mpr hd_pos.le))
    have hcancel : |A i.succ 0| * (A 0 0)⁻¹ * A 0 0 = |A i.succ 0| := by
      rw [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one]
    have hdiag_le := mul_le_mul_of_nonneg_right
      ((le_abs_self (A i.succ 0 * A 0 i.succ)).trans_eq (abs_mul _ _)) (inv_nonneg.mpr hd_pos.le)
    change ∑ j ∈ Finset.univ.erase i, |A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ| <
      A i.succ i.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 i.succ
    linarith

/-! ### 3. Fiedler–Pták nonsingular `M`-matrix characterizations -/

/-- Leading `(k.val + 1) × (k.val + 1)` Sylvester principal minor determinant of `M`. -/
@[expose] def sylvesterLeadingMinor {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (k : Fin n) : R :=
  (M.submatrix
    (fun r : Fin (k.val + 1) =>
      ⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)
    (fun c : Fin (k.val + 1) =>
      ⟨c.val, Nat.lt_of_lt_of_le c.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)).det

/-- The leading `(k.val + 1) × (k.val + 1)` Sylvester minor equals the determinant of the principal
submatrix indexed by `Finset.Iic k`. -/
theorem sylvesterLeadingMinor_eq_subtype_det {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    sylvesterLeadingMinor M k =
      (M.submatrix (fun i : Finset.Iic k => i.val) (fun j : Finset.Iic k => j.val)).det :=
  Matrix.det_submatrix_equiv_self
    { toFun := fun r =>
        ⟨⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩,
          Finset.mem_Iic.mpr (Nat.le_of_lt_succ r.is_lt)⟩
      invFun := fun x =>
        ⟨x.val.val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp x.property))⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    (M.submatrix (fun i : Finset.Iic k => i.val) (fun j : Finset.Iic k => j.val))

private theorem zMatrix_inv_nonneg_of_leadingMinors_pos {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) F),
      (∀ i j : Fin n, i ≠ j → M i j ≤ 0) →
      (∀ k : Fin n, 0 < sylvesterLeadingMinor M k) →
      IsUnit M ∧ ∀ i j : Fin n, 0 ≤ M⁻¹ i j
  | 0, M, _, _ => (Matrix.ext fun i => Fin.elim0 i : M = 1) ▸ ⟨isUnit_one, fun i => Fin.elim0 i⟩
  | m + 1, M, hZ, hlead => by
    have hd_pos : 0 < M 0 0 := by
      have h0 : 0 < (M.submatrix (fun r : Fin 1 => (⟨r.val, by omega⟩ : Fin (m + 1)))
          (fun c : Fin 1 => (⟨c.val, by omega⟩ : Fin (m + 1)))).det := hlead 0
      rwa [Matrix.det_fin_one] at h0
    have hd_inv : 0 ≤ (M 0 0)⁻¹ := inv_nonneg.mpr hd_pos.le
    have h0r : ∀ j : Fin m, M 0 j.succ ≤ 0 := fun j => hZ 0 j.succ (Fin.succ_ne_zero j).symm
    have hr0 : ∀ i : Fin m, M i.succ 0 ≤ 0 := fun i => hZ i.succ 0 (Fin.succ_ne_zero i)
    let S : Matrix (Fin m) (Fin m) F :=
      Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ
    have hSZ : ∀ i j : Fin m, i ≠ j → S i j ≤ 0 := fun i j hij =>
      sub_nonpos.mpr ((hZ i.succ j.succ ((Fin.succ_injective _).ne hij)).trans
        (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (hr0 i) hd_inv) (h0r j)))
    have hSlead : ∀ k : Fin m, 0 < sylvesterLeadingMinor S k := fun k => by
      let Mk : Matrix (Fin (k.val + 1 + 1)) (Fin (k.val + 1 + 1)) F :=
        M.submatrix (fun a => ⟨a.val, by omega⟩) (fun b => ⟨b.val, by omega⟩)
      have h0 : 0 < Mk.det := hlead k.succ
      rw [det_eq_pivot_mul_schur Mk hd_pos.ne'] at h0
      exact pos_of_mul_pos_right h0 hd_pos.le
    obtain ⟨hSunit, hSinv⟩ := zMatrix_inv_nonneg_of_leadingMinors_pos S hSZ hSlead
    obtain ⟨hMunit, h00, h0s, hs0, hss⟩ := isUnit_and_inv_pivot_schur M hd_pos.ne' hSunit
    refine ⟨hMunit, fun i j => ?_⟩
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · exact h00.symm ▸ add_nonneg hd_inv (mul_nonneg (mul_nonneg hd_inv
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg_of_nonpos_of_nonpos
            (mul_nonpos_of_nonpos_of_nonneg (h0r a) (hSinv a b)) (hr0 b))) hd_inv)
    · exact (h0s j').symm ▸ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hd_inv
        (Finset.sum_nonpos fun a _ => mul_nonpos_of_nonpos_of_nonneg (h0r a) (hSinv a j')))
    · exact (hs0 i').symm ▸ neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (Finset.sum_nonpos fun b _ => mul_nonpos_of_nonneg_of_nonpos (hSinv i' b) (hr0 b)) hd_inv)
    · exact (hss i' j').symm ▸ hSinv i' j'

private theorem zMatrix_all_principal_minors_pos_of_witness {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hZ : ∀ i j : Fin n, i ≠ j → M i j ≤ 0)
    {x : Fin n → F} (hx : ∀ i : Fin n, 0 < x i) (hMx : ∀ i : Fin n, 0 < (M *ᵥ x) i)
    (S : Finset (Fin n)) :
    0 < (M.submatrix (fun i : S => i.val) (fun j : S => j.val)).det := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [← Matrix.det_submatrix_equiv_self e]
  let B : Matrix (Fin S.card) (Fin S.card) F :=
    M.submatrix (fun i => (e i).val) (fun j => (e j).val) * Matrix.diagonal fun i => x (e i).val
  have hBdet : 0 < B.det := levy_desplanques_det_pos_of_diag_dom fun i => by
    have hB : ∀ j, B i j = M (e i).val (e j).val * x (e j).val := fun j =>
      Matrix.mul_diagonal _ _ i j
    have hoff : ∀ j ∈ Finset.univ.erase i, |B i j| = -(B i j) := fun j hj =>
      (hB j).symm ▸ abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (hZ _ _ fun h => (Finset.ne_of_mem_erase hj).symm (e.injective (Subtype.ext h))) (hx _).le)
    rw [Finset.sum_congr rfl hoff, Finset.sum_neg_distrib, neg_lt_iff_pos_add,
      Finset.add_sum_erase Finset.univ (fun j => B i j) (Finset.mem_univ i),
      Finset.sum_congr rfl fun j _ => hB j,
      (Equiv.sum_comp e fun j : S => M (e i).val j.val * x j.val).trans
        (Finset.sum_coe_sort S fun j => M (e i).val j * x j)]
    have hrest : ∑ j ∈ Finset.univ \ S, M (e i).val j * x j ≤ 0 :=
      Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
        (hZ _ _ fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ (e i).property)) (hx j).le
    have hsplit : (M *ᵥ x) (e i).val =
        ∑ j ∈ Finset.univ \ S, M (e i).val j * x j + ∑ j ∈ S, M (e i).val j * x j :=
      (Finset.sum_sdiff (Finset.subset_univ S)).symm
    exact (hMx (e i).val).trans_le (hsplit ▸ add_le_of_nonpos_left hrest)
  rw [Matrix.det_mul, Matrix.det_diagonal] at hBdet
  exact pos_of_mul_pos_left hBdet (Finset.prod_nonneg fun i _ => (hx (e i).val).le)

private theorem zMatrix_witness_of_inv_nonneg {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hunit : IsUnit M) (hinv_nn : ∀ i j : Fin n, 0 ≤ M⁻¹ i j) :
    ∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, 0 < (M *ᵥ x) i := by
  refine ⟨M⁻¹ *ᵥ fun _ => 1, fun i => ?_, fun i => by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit), Matrix.one_mulVec]
    exact zero_lt_one⟩
  have hleft : ∑ j, M⁻¹ i j * M j i = 1 := by
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
      Matrix.one_apply_eq]
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hleft.symm ▸ one_ne_zero)
  exact (lt_of_le_of_ne (hinv_nn i j) (left_ne_zero_of_mul hj).symm).trans_le (by
    simpa only [Matrix.mulVec, dotProduct, mul_one] using
      Finset.single_le_sum (fun k _ => hinv_nn i k) (Finset.mem_univ j))

/-- **Fiedler–Pták (1962) Nonsingular `M`-Matrix Sylvester-Minor Characterization:** for any
Z-matrix `M` (`∀ i j, i ≠ j → M i j ≤ 0`), `∃ x > 0, M *ᵥ x > 0` iff all leading Sylvester
principal minors of `M` are strictly positive. -/
theorem fiedler_ptak_mMatrix_sylvester_iff {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hZ : ∀ i j : Fin n, i ≠ j → M i j ≤ 0) :
    (∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, 0 < (M *ᵥ x) i) ↔
      ∀ k : Fin n, 0 < sylvesterLeadingMinor M k :=
  ⟨fun ⟨_, hx, hMx⟩ k =>
      (sylvesterLeadingMinor_eq_subtype_det M k).symm ▸
        zMatrix_all_principal_minors_pos_of_witness hZ hx hMx (Finset.Iic k),
    fun hsylv => (zMatrix_inv_nonneg_of_leadingMinors_pos M hZ hsylv).elim
      zMatrix_witness_of_inv_nonneg⟩

/-- **Fiedler–Pták (1962) Nonsingular `M`-Matrix Inverse-Positivity Characterization:** for any
Z-matrix `M` (`∀ i j, i ≠ j → M i j ≤ 0`), `M` is invertible with entrywise nonnegative inverse iff
there exists a strictly positive vector `x` with `M *ᵥ x > 0`. -/
theorem fiedler_ptak_mMatrix_inv_nonneg_iff {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hZ : ∀ i j : Fin n, i ≠ j → M i j ≤ 0) :
    (IsUnit M ∧ ∀ i j : Fin n, 0 ≤ M⁻¹ i j) ↔
      ∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, 0 < (M *ᵥ x) i :=
  ⟨fun ⟨hunit, hinv_nn⟩ => zMatrix_witness_of_inv_nonneg hunit hinv_nn,
    fun hex => zMatrix_inv_nonneg_of_leadingMinors_pos M hZ
      ((fiedler_ptak_mMatrix_sylvester_iff hZ).mp hex)⟩

/-- **Fiedler–Pták (1962) All-Principal-Minors Positivity:** for any Z-matrix `M`
(`∀ i j, i ≠ j → M i j ≤ 0`), if all leading Sylvester minors of `M` are strictly positive, then
every principal minor of `M` is strictly positive. -/
theorem fiedler_ptak_mMatrix_principal_det_pos {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hZ : ∀ i j : Fin n, i ≠ j → M i j ≤ 0)
    (hsylv : ∀ k : Fin n, 0 < sylvesterLeadingMinor M k)
    (S : Finset (Fin n)) :
    0 < (M.submatrix (fun i : S => i.val) (fun j : S => j.val)).det :=
  ((fiedler_ptak_mMatrix_sylvester_iff hZ).mpr hsylv).elim fun _ ⟨hx, hMx⟩ =>
    zMatrix_all_principal_minors_pos_of_witness hZ hx hMx S

end Cslib.LinearAlgebra.GershgorinAndMMatrix
