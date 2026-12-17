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
import Mathlib.Algebra.Order.Field.Basic

/-!
# Quadratic Complexification Norm, Levy–Desplanques, Gershgorin, and Fiedler–Pták `M`-Matrices

Topology-free matrix-norm, eigenvalue-localization, and nonsingular `M`-matrix theory over
arbitrary linearly ordered commutative rings and fields `F`, without `ℝ`, `ℂ`, or `Topology`,
privately reusing `Cslib.Algebra.BrauerAndCentralSimple.instFactNotSqNegOne` for the field
structure on `QuadraticAlgebra F (-1) 0` and `Matrix.det_eq_pivot_mul_schur` /
`Matrix.isUnit_and_inv_pivot_schur` (`SchurComplement.lean`) for top-left pivot Schur-complement
determinant and inverse factorizations.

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

universe u

/-! ### 1. Square-root-free Cauchy–Schwarz norm bounds on `QuadraticAlgebra F (-1) 0` -/

private theorem quadraticNegOne_norm_eq {F : Type u} [CommRing F]
    (z : QuadraticAlgebra F (-1) 0) :
    QuadraticAlgebra.norm z = z.re ^ 2 + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

private theorem quadraticNegOne_norm_nonneg {F : Type u} [CommRing F] [LinearOrder F]
    [IsOrderedRing F] (z : QuadraticAlgebra F (-1) 0) :
    0 ≤ QuadraticAlgebra.norm z := by
  rw [quadraticNegOne_norm_eq]
  exact add_nonneg (sq_nonneg z.re) (sq_nonneg z.im)

private theorem quadraticNegOne_pair_dot_le {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] (z w : QuadraticAlgebra F (-1) 0) {r s : F}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hz : QuadraticAlgebra.norm z ≤ r ^ 2) (hw : QuadraticAlgebra.norm w ≤ s ^ 2) :
    z.re * w.re + z.im * w.im ≤ r * s := by
  have hlag : (z.re * w.re + z.im * w.im) ^ 2 + (z.re * w.im - z.im * w.re) ^ 2 =
      QuadraticAlgebra.norm z * QuadraticAlgebra.norm w := by
    rw [quadraticNegOne_norm_eq, quadraticNegOne_norm_eq]
    ring
  have hmul : QuadraticAlgebra.norm z * QuadraticAlgebra.norm w ≤ (r * s) ^ 2 := by
    calc QuadraticAlgebra.norm z * QuadraticAlgebra.norm w
        ≤ r ^ 2 * s ^ 2 := mul_le_mul hz hw (quadraticNegOne_norm_nonneg w) (sq_nonneg r)
      _ = (r * s) ^ 2 := by ring
  have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (r * s) ^ 2 := by
    linarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  by_contra hgt
  push Not at hgt
  have hpos : 0 ≤ r * s := mul_nonneg hr hs
  have hlt : (r * s) ^ 2 < (z.re * w.re + z.im * w.im) ^ 2 := by nlinarith
  linarith

private theorem quadraticNegOne_norm_sum_eq_sum_dots {F : Type u} [CommRing F] {ι : Type*}
    (s : Finset ι) (zs : ι → QuadraticAlgebra F (-1) 0) :
    QuadraticAlgebra.norm (∑ j ∈ s, zs j) =
      ∑ j ∈ s, ∑ k ∈ s, ((zs j).re * (zs k).re + (zs j).im * (zs k).im) := by
  have hre : (∑ j ∈ s, zs j).re = ∑ j ∈ s, (zs j).re := map_sum (QuadraticAlgebra.reₗ (-1) 0) zs s
  have him : (∑ j ∈ s, zs j).im = ∑ j ∈ s, (zs j).im := map_sum (QuadraticAlgebra.imₗ (-1) 0) zs s
  rw [quadraticNegOne_norm_eq, hre, him, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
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
  have hterm : ∀ a ∈ s, ∀ b ∈ s,
      0 ≤ rs a * rs b - ((zs a).re * (zs b).re + (zs a).im * (zs b).im) := fun a ha b hb =>
    sub_nonneg.mpr (quadraticNegOne_pair_dot_le (zs a) (zs b) (hr a ha) (hr b hb)
      (hzr a ha) (hzr b hb))
  have hsum0 : ∑ a ∈ s, ∑ b ∈ s,
      (rs a * rs b - ((zs a).re * (zs b).re + (zs a).im * (zs b).im)) = 0 := by
    have hsub : (∑ j ∈ s, rs j) ^ 2 - QuadraticAlgebra.norm (∑ j ∈ s, zs j) = 0 := by
      rw [heq, sub_self]
    rw [sq, Finset.sum_mul_sum, quadraticNegOne_norm_sum_eq_sum_dots,
      ← Finset.sum_sub_distrib] at hsub
    simpa only [Finset.sum_sub_distrib] using hsub
  have hall_a := (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
    Finset.sum_nonneg fun b hb => hterm a ha b hb).mp hsum0
  have hall_b := (Finset.sum_eq_zero_iff_of_nonneg fun b hb => hterm j hj b hb).mp (hall_a j hj)
  exact (sub_eq_zero.mp (hall_b k hk)).symm

/-- Every nonzero vector `z : ι → QuadraticAlgebra F (-1) 0` on a finite index type attains a
strictly positive maximum norm at some coordinate `i₀`. -/
theorem exists_max_quadraticNegOne_norm {F : Type u} [CommRing F] [LinearOrder F]
    [IsStrictOrderedRing F] {ι : Type*} [Finite ι] {z : ι → QuadraticAlgebra F (-1) 0}
    (hzne : z ≠ 0) :
    ∃ i₀ : ι, z i₀ ≠ 0 ∧ 0 < QuadraticAlgebra.norm (z i₀) ∧
      ∀ j : ι, QuadraticAlgebra.norm (z j) ≤ QuadraticAlgebra.norm (z i₀) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hnorm0 : ∀ w : QuadraticAlgebra F (-1) 0, QuadraticAlgebra.norm w = 0 → w = 0 :=
    fun w hw => by
      rw [quadraticNegOne_norm_eq] at hw
      rcases (add_eq_zero_iff_of_nonneg (sq_nonneg w.re) (sq_nonneg w.im)).mp hw with ⟨hre, him⟩
      exact QuadraticAlgebra.ext (sq_eq_zero_iff.mp hre) (sq_eq_zero_iff.mp him)
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hzne (funext fun i => False.elim (Finset.notMem_empty i (hemp ▸ Finset.mem_univ i)))
  rcases Finset.exists_max_image Finset.univ (fun i : ι => QuadraticAlgebra.norm (z i)) hne
    with ⟨i₀, _, hi₀max⟩
  have hzi₀_ne : z i₀ ≠ 0 := fun h0 => hzne <| funext fun i => by
    have hle : QuadraticAlgebra.norm (z i) ≤ 0 := by
      have h := hi₀max i (Finset.mem_univ i)
      rwa [h0, QuadraticAlgebra.norm_zero] at h
    exact hnorm0 (z i) (le_antisymm hle (quadraticNegOne_norm_nonneg (z i)))
  have hnorm_pos : 0 < QuadraticAlgebra.norm (z i₀) :=
    lt_of_le_of_ne (quadraticNegOne_norm_nonneg (z i₀)) (Ne.symm (mt (hnorm0 (z i₀)) hzi₀_ne))
  exact ⟨i₀, hzi₀_ne, hnorm_pos, fun j => hi₀max j (Finset.mem_univ j)⟩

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
  rw [← Matrix.charpoly_map A (algebraMap F (QuadraticAlgebra F (-1) 0)), Matrix.eval_charpoly,
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hmu
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hmu with ⟨z, hzne, hMz⟩
  rcases exists_max_quadraticNegOne_norm hzne with ⟨i₀, hzi₀_ne, hnorm_pos, hi₀max⟩
  refine ⟨i₀, ?_⟩
  have hrow : (mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀)) * z i₀ =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
        algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hMz
    have h := congrFun hMz i₀
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply] at h
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h
    have hsub := sub_eq_zero.mp h
    rw [sub_mul, sub_eq_iff_eq_add, add_comm]
    exact hsub
  have heq : mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀) =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
        algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * (z j * (z i₀)⁻¹) := by
    calc mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀)
        = ((mu - algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ i₀)) * z i₀) * (z i₀)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hzi₀_ne, mul_one]
      _ = (∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
            algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * z j) * (z i₀)⁻¹ := by rw [hrow]
      _ = ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i₀,
            algebraMap F (QuadraticAlgebra F (-1) 0) (A i₀ j) * (z j * (z i₀)⁻¹) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [heq]
  refine quadraticNegOne_norm_sum_le _ _ (fun j => |A i₀ j|) (fun _ _ => abs_nonneg _) fun j _ => ?_
  have hinv_norm : QuadraticAlgebra.norm (z i₀)⁻¹ = (QuadraticAlgebra.norm (z i₀))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hzi₀_ne, map_one])
  rw [map_mul, QuadraticAlgebra.norm_algebraMap, map_mul, hinv_norm, ← sq_abs (A i₀ j),
    ← div_eq_mul_inv]
  calc |A i₀ j| ^ 2 * (QuadraticAlgebra.norm (z j) / QuadraticAlgebra.norm (z i₀))
      ≤ |A i₀ j| ^ 2 * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hnorm_pos).mpr (hi₀max j)) (sq_nonneg _)
    _ = |A i₀ j| ^ 2 := mul_one _

/-- **S. A. Gershgorin's Disc Containment Theorem (1931, Ordered Field `F`):** every eigenvalue
`lam : F` of `A` lies in some Gershgorin interval `|lam - A i i| ≤ ∑_{j ≠ i} |A i j|`. -/
theorem gershgorin_disc_real {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) {lam : F} (hlam : A.charpoly.eval lam = 0) :
    ∃ i : Fin n, |lam - A i i| ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| := by
  have hmu : (A.charpoly.map (algebraMap F (QuadraticAlgebra F (-1) 0))).eval
      (algebraMap F (QuadraticAlgebra F (-1) 0) lam) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, hlam, map_zero]
  rcases gershgorin_disc_quadratic A hmu with ⟨i, hi⟩
  rw [← map_sub, QuadraticAlgebra.norm_algebraMap, ← sq_abs] at hi
  refine ⟨i, le_of_not_gt fun hgt => ?_⟩
  have hnn : 0 ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith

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
    have h0 : A.charpoly.eval 0 = 0 := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, zero_smul,
        zero_sub, Matrix.det_neg, hdet0, mul_zero]
    rcases gershgorin_disc_real A h0 with ⟨i, hi⟩
    rw [zero_sub, abs_neg] at hi
    linarith [hdom i]
  exact ⟨hA, hA.map (RingHom.mapMatrix (algebraMap F (QuadraticAlgebra F (-1) 0)))⟩

/-- **Levy–Desplanques Positive-Determinant Theorem (All Ordered Fields):** if every diagonal entry
strictly exceeds the sum of absolute values of off-diagonal entries in its row, then `0 < A.det`. -/
theorem levy_desplanques_det_pos_of_diag_dom {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) F},
      (∀ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, |A i j| < A i i) →
      0 < A.det := by
  intro n
  induction n with
  | zero =>
    intro A _
    rw [Matrix.det_fin_zero]
    exact zero_lt_one
  | succ m ih =>
    intro A hdom
    have hd_pos : 0 < A 0 0 := lt_of_le_of_lt
      (Finset.sum_nonneg fun j _ => abs_nonneg (A 0 j)) (hdom 0)
    let S : Matrix (Fin m) (Fin m) F :=
      Matrix.of fun i j => A i.succ j.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 j.succ
    have hSdom : ∀ i : Fin m, ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |S i j| < S i i := by
      intro i
      have hdom0 : |A 0 i.succ| +
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| < A 0 0 := by
        have h1 := Fin.sum_univ_succ (fun k : Fin (m + 1) => |A 0 k|)
        have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin (m + 1) => |A 0 k|)
          (Finset.mem_univ 0)
        have h3 := Finset.add_sum_erase Finset.univ (fun j : Fin m => |A 0 j.succ|)
          (Finset.mem_univ i)
        linarith [hdom 0]
      have hdomi : |A i.succ 0| +
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A i.succ j.succ| < A i.succ i.succ := by
        have h1 := Fin.sum_univ_succ (fun k : Fin (m + 1) => |A i.succ k|)
        have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin (m + 1) => |A i.succ k|)
          (Finset.mem_univ i.succ)
        have h3 := Finset.add_sum_erase Finset.univ (fun j : Fin m => |A i.succ j.succ|)
          (Finset.mem_univ i)
        linarith [hdom i.succ]
      have htri : ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |S i j| ≤
          (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A i.succ j.succ|) +
          |A i.succ 0| * (A 0 0)⁻¹ *
            ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
      have hbound0 : |A i.succ 0| * (A 0 0)⁻¹ *
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| ≤
          |A i.succ 0| - |A i.succ 0| * (A 0 0)⁻¹ * |A 0 i.succ| := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith :
          ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |A 0 j.succ| ≤ A 0 0 - |A 0 i.succ|)
          (mul_nonneg (abs_nonneg (A i.succ 0)) (inv_nonneg.mpr hd_pos.le))
        have hcancel : |A i.succ 0| * (A 0 0)⁻¹ * A 0 0 = |A i.succ 0| := by
          rw [mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one]
        linarith
      have hdiag_le : A i.succ 0 * (A 0 0)⁻¹ * A 0 i.succ ≤
          |A i.succ 0| * (A 0 0)⁻¹ * |A 0 i.succ| := by
        have h1 : A i.succ 0 * A 0 i.succ ≤ |A i.succ 0| * |A 0 i.succ| := by
          rw [← abs_mul]
          exact le_abs_self _
        have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hd_pos.le)
        linarith
      change ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, |S i j| <
        A i.succ i.succ - A i.succ 0 * (A 0 0)⁻¹ * A 0 i.succ
      linarith
    rw [Matrix.det_eq_pivot_mul_schur A hd_pos.ne']
    exact mul_pos hd_pos (ih hSdom)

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
      (M.submatrix (fun i : Finset.Iic k => i.val) (fun j : Finset.Iic k => j.val)).det := by
  let e : Fin (k.val + 1) ≃ Finset.Iic k :=
    { toFun := fun r =>
        ⟨⟨r.val, Nat.lt_of_lt_of_le r.is_lt (Nat.succ_le_of_lt k.is_lt)⟩,
          Finset.mem_Iic.mpr (Nat.le_of_lt_succ r.is_lt)⟩
      invFun := fun x =>
        ⟨x.val.val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp x.property))⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
  exact Matrix.det_submatrix_equiv_self e
    (M.submatrix (fun i : Finset.Iic k => i.val) (fun j : Finset.Iic k => j.val))

private theorem zMatrix_inv_nonneg_of_leadingMinors_pos {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) F),
      (∀ i j : Fin n, i ≠ j → M i j ≤ 0) →
      (∀ k : Fin n, 0 < sylvesterLeadingMinor M k) →
      IsUnit M ∧ ∀ i j : Fin n, 0 ≤ M⁻¹ i j := by
  intro n
  induction n with
  | zero =>
    exact fun M _ _ =>
      (Matrix.ext fun i => Fin.elim0 i : M = 1) ▸ ⟨isUnit_one, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro M hZ hlead
    have hd_pos : 0 < M 0 0 := by
      have h0 : 0 < (M.submatrix (fun r : Fin 1 => (⟨r.val, by omega⟩ : Fin (m + 1)))
          (fun c : Fin 1 => (⟨c.val, by omega⟩ : Fin (m + 1)))).det := hlead 0
      rwa [Matrix.det_fin_one] at h0
    let S : Matrix (Fin m) (Fin m) F :=
      Matrix.of fun i j => M i.succ j.succ - M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ
    have hSZ : ∀ i j : Fin m, i ≠ j → S i j ≤ 0 := fun i j hij => by
      have h1 := mul_nonneg (inv_nonneg.mpr hd_pos.le) (mul_nonneg_of_nonpos_of_nonpos
        (hZ i.succ 0 (Fin.succ_ne_zero i)) (hZ 0 j.succ (Fin.succ_ne_zero j).symm))
      change M i.succ j.succ - M i.succ 0 * (M 0 0)⁻¹ * M 0 j.succ ≤ 0
      linarith [hZ i.succ j.succ (fun h => hij (Fin.succ_inj.mp h))]
    have hSlead : ∀ k : Fin m, 0 < sylvesterLeadingMinor S k := fun k => by
      let Mk : Matrix (Fin (k.val + 1 + 1)) (Fin (k.val + 1 + 1)) F :=
        M.submatrix (fun a => ⟨a.val, Nat.lt_of_lt_of_le a.is_lt (Nat.succ_le_of_lt k.succ.is_lt)⟩)
          (fun b => ⟨b.val, Nat.lt_of_lt_of_le b.is_lt (Nat.succ_le_of_lt k.succ.is_lt)⟩)
      have hsub : (Matrix.of fun i j : Fin (k.val + 1) =>
          Mk i.succ j.succ - Mk i.succ 0 * (Mk 0 0)⁻¹ * Mk 0 j.succ) =
          S.submatrix (fun a => ⟨a.val, Nat.lt_of_lt_of_le a.is_lt (Nat.succ_le_of_lt k.is_lt)⟩)
            (fun b => ⟨b.val, Nat.lt_of_lt_of_le b.is_lt (Nat.succ_le_of_lt k.is_lt)⟩) :=
        Matrix.ext fun _ _ => rfl
      have h0 : 0 < Mk.det := hlead k.succ
      rw [Matrix.det_eq_pivot_mul_schur Mk hd_pos.ne', hsub] at h0
      exact pos_of_mul_pos_right h0 hd_pos.le
    rcases ih S hSZ hSlead with ⟨hSunit, hSinv_nn⟩
    rcases Matrix.isUnit_and_inv_pivot_schur M hd_pos.ne' hSunit with ⟨hMunit, h00, h0s, hs0, hss⟩
    refine ⟨hMunit, fun i j => ?_⟩
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · rw [h00]
      have hsum_nn : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, M 0 a.succ * S⁻¹ a b * M b.succ 0 :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          have hprod := mul_nonneg_of_nonpos_of_nonpos
            (hZ 0 a.succ (Fin.succ_ne_zero a).symm) (hZ b.succ 0 (Fin.succ_ne_zero b))
          simpa only [mul_assoc, mul_left_comm] using mul_nonneg (hSinv_nn a b) hprod
      exact add_nonneg (inv_nonneg.mpr hd_pos.le)
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr hd_pos.le) hsum_nn) (inv_nonneg.mpr hd_pos.le))
    · rw [h0s, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd_pos.le)
        (Finset.sum_nonpos fun a _ =>
          mul_nonpos_of_nonpos_of_nonneg (hZ 0 a.succ (Fin.succ_ne_zero a).symm) (hSinv_nn a j'))
    · rw [hs0, neg_nonneg]
      exact mul_nonpos_of_nonpos_of_nonneg
        (Finset.sum_nonpos fun b _ =>
          mul_nonpos_of_nonneg_of_nonpos (hSinv_nn i' b) (hZ b.succ 0 (Fin.succ_ne_zero b)))
        (inv_nonneg.mpr hd_pos.le)
    · rw [hss]
      exact hSinv_nn i' j'

private theorem zMatrix_all_principal_minors_pos_of_witness {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hZ : ∀ i j : Fin n, i ≠ j → M i j ≤ 0)
    {x : Fin n → F} (hx : ∀ i : Fin n, 0 < x i) (hMx : ∀ i : Fin n, 0 < (M *ᵥ x) i)
    (S : Finset (Fin n)) :
    0 < (M.submatrix (fun i : S => i.val) (fun j : S => j.val)).det := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [← Matrix.det_submatrix_equiv_self e]
  let MS : Matrix (Fin S.card) (Fin S.card) F :=
    M.submatrix (fun i => (e i).val) (fun j => (e j).val)
  let xS : Fin S.card → F := fun i => x (e i).val
  let B : Matrix (Fin S.card) (Fin S.card) F := MS * Matrix.diagonal xS
  have hBdom : ∀ i : Fin S.card,
      ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, |B i j| < B i i := by
    intro i
    have hoff : ∀ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, |B i j| = -B i j :=
      fun j hj => by
        simp only [B, Matrix.mul_diagonal, MS, Matrix.submatrix_apply, xS]
        exact abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (hZ _ _ fun h => (Finset.ne_of_mem_erase hj).symm (e.injective (Subtype.ext h)))
          (hx _).le)
    rw [Finset.sum_congr rfl hoff, Finset.sum_neg_distrib]
    have hsumB : B i i + ∑ j ∈ (Finset.univ : Finset (Fin S.card)).erase i, B i j =
        ∑ j ∈ S, M (e i).val j * x j := by
      rw [Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [B, Matrix.mul_diagonal, MS, Matrix.submatrix_apply, xS]
      exact (Equiv.sum_comp e fun j : S => M (e i).val j.val * x j.val).trans
        (Finset.sum_coe_sort S fun j => M (e i).val j * x j)
    have hge : (M *ᵥ x) (e i).val ≤ ∑ j ∈ S, M (e i).val j * x j := by
      change ∑ j : Fin n, M (e i).val j * x j ≤ ∑ j ∈ S, M (e i).val j * x j
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hrest_np : ∑ j ∈ Finset.univ \ S, M (e i).val j * x j ≤ 0 :=
        Finset.sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
          (hZ _ _ fun h => (Finset.mem_sdiff.mp hj).2 (h ▸ (e i).property)) (hx j).le
      linarith
    linarith [hMx (e i).val]
  have hBdet : 0 < B.det := levy_desplanques_det_pos_of_diag_dom hBdom
  rw [Matrix.det_mul, Matrix.det_diagonal] at hBdet
  exact pos_of_mul_pos_left hBdet (Finset.prod_nonneg fun i _ => (hx (e i).val).le)

private theorem zMatrix_witness_of_inv_nonneg {F : Type u} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] {n : ℕ} {M : Matrix (Fin n) (Fin n) F}
    (hunit : IsUnit M) (hinv_nn : ∀ i j : Fin n, 0 ≤ M⁻¹ i j) :
    ∃ x : Fin n → F, (∀ i : Fin n, 0 < x i) ∧ ∀ i : Fin n, 0 < (M *ᵥ x) i := by
  let x : Fin n → F := M⁻¹ *ᵥ (fun _ => 1)
  have hMx : M *ᵥ x = fun _ => 1 := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit), Matrix.one_mulVec]
  refine ⟨x, fun i => ?_, fun i => by rw [congrFun hMx i]; exact zero_lt_one⟩
  have hnn : 0 ≤ x i := by
    simpa only [x, Matrix.mulVec, dotProduct, mul_one] using
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hinv_nn i j
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 => (zero_ne_one (α := F)) ?_)
  have hrow0 : ∀ j, M⁻¹ i j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hinv_nn i k).mp
      (by simpa only [x, Matrix.mulVec, dotProduct, mul_one] using h0) j (Finset.mem_univ j)
  have hleft : (M⁻¹ * M) i i = 1 := by
    rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hunit), Matrix.one_apply_eq]
  rw [← hleft, Matrix.mul_apply]
  exact (Finset.sum_eq_zero fun j _ => by rw [hrow0 j, zero_mul]).symm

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
    fun hsylv => by
      rcases zMatrix_inv_nonneg_of_leadingMinors_pos M hZ hsylv with ⟨hunit, hinv_nn⟩
      exact zMatrix_witness_of_inv_nonneg hunit hinv_nn⟩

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
    0 < (M.submatrix (fun i : S => i.val) (fun j : S => j.val)).det := by
  rcases (fiedler_ptak_mMatrix_sylvester_iff hZ).mpr hsylv with ⟨_, hx, hMx⟩
  exact zMatrix_all_principal_minors_pos_of_witness hZ hx hMx S

end Cslib.LinearAlgebra.GershgorinAndMMatrix
