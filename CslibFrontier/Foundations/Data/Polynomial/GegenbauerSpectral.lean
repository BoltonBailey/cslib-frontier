/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Polynomial.GegenbauerRoots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.GershgorinAndMMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sum Quadrature Agreement and Spectral Root Bounds for Gegenbauer Polynomials

Finite-sum quadrature agreement across orders (`n ≤ m`, `P.natDegree < 2 * n`) and Rayleigh /
Gershgorin spectral brackets for `largestRoot lam (k + 1)`, advancing #17961 on top of
`CslibFrontier.Foundations.Data.Polynomial.GegenbauerRoots` and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Tridiagonal`.

Weighted-integral equality for Gaussian quadrature, downstream spherical-code consumers, and
`CslibFrontierResults/` registration remain tracked in #17961.

## Main results

* `Cslib.ForMathlib.Polynomial.Gegenbauer.sum_christoffelWeight_mul_eval_eq`: finite-sum agreement
  of Christoffel-weight sums across orders `n ≤ m` for every polynomial `P` with
  `P.natDegree < 2 * n` (weighted-integral equality for Gaussian quadrature remains open in
  #17961).
* `Cslib.ForMathlib.Polynomial.Gegenbauer.largestRoot_le_two_mul_sqrt_jacobiBeta`: Gershgorin upper
  bound `largestRoot lam (k + 1) ≤ 2 * √(jacobiBeta lam (k - 1))` for `0 < lam` and `1 ≤ k`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.symmJacobiMatrix_rayleigh_eq`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.two_mul_cos_le_largestRoot_of_le_sqrt_jacobiBeta`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot_of_le_one`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.cos_le_largestRoot_of_le_one`: Jacobi quadratic form and
  block Rayleigh–Chebyshev lower bounds for `largestRoot lam (k + 1)`.
-/

public section

open Finset Polynomial
open Cslib.ForMathlib.Matrix
open scoped MatrixOrder

namespace Cslib.ForMathlib.Polynomial.Gegenbauer

section QuadratureAgreement

private theorem eq_sum_gegenbauer_of_natDegree_lt {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    {P : ℝ[X]} (hP : P.natDegree < n) :
    ∃ c : Fin n → ℝ, P = ∑ k : Fin n, C (c k) * gegenbauer lam k.val := by
  let S := gegenbauerSequence lam fun k => (ascPochhammer_pos k lam hlam).ne'
  have hspan : P ∈ Submodule.span ℝ (Set.range fun k : Fin n => S k.val) := by
    have hset : Set.range (fun k : Fin n => S k.val) = S '' Set.Iic (n - 1) := by
      ext p
      simp only [Set.mem_range, Set.mem_image, Set.mem_Iic]
      exact ⟨fun ⟨k, hk⟩ => ⟨k.val, by omega, hk⟩, fun ⟨k, hk, hp⟩ => ⟨⟨k, by omega⟩, hp⟩⟩
    rw [hset, S.span_degreeLE fun i _ =>
        isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero i)),
      Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le (by omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  refine ⟨c, hc.symm.trans (Fintype.sum_congr _ _ fun k => ?_)⟩
  rw [Polynomial.smul_eq_C_mul, gegenbauerSequence_apply]

private theorem sum_christoffelWeight_mul_eval_of_lt {lam : ℝ} (hlam : 0 < lam) {n m : ℕ}
    (hnm : n ≤ m) {R : ℝ[X]} (hR : R.natDegree < n) :
    ∑ r ∈ (monicGegenbauer lam m).roots.toFinset, christoffelWeight lam m r * R.eval r =
      ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * R.eval r := by
  obtain ⟨c, rfl⟩ := eq_sum_gegenbauer_of_natDegree_lt hlam hR
  let k0 : Fin n := ⟨0, by omega⟩
  have heval (t : ℕ) (hnt : n ≤ t) : ∑ r ∈ (monicGegenbauer lam t).roots.toFinset,
      christoffelWeight lam t r * (∑ k : Fin n, C (c k) * gegenbauer lam k.val).eval r =
      c k0 * lam⁻¹ := by
    simp only [eval_finsetSum, eval_mul, eval_C, mul_sum]
    rw [sum_comm]
    refine (sum_eq_single k0 (fun k _ hk => ?_) fun h => absurd (mem_univ k0) h).trans ?_
    · have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      have h1 := sum_christoffelWeight_mul_gegenbauer hlam (lt_of_lt_of_le k.isLt hnt)
        (by omega : 0 < t)
      simp only [gegenbauer_zero, eval_one, mul_one, ite_eq_right hk0] at h1
      simp_rw [mul_left_comm (christoffelWeight lam t _) (c k), ← mul_sum, h1, mul_zero]
    · have h1 : ∑ r ∈ (monicGegenbauer lam t).roots.toFinset,
          christoffelWeight lam t r * (gegenbauer lam k0.val).eval r = lam⁻¹ := by
        simpa [k0] using sum_christoffelWeight hlam (by omega : 1 ≤ t)
      simp_rw [mul_left_comm (christoffelWeight lam t _) (c k0), ← mul_sum, h1]
  rw [heval m hnm, heval n le_rfl]

/-- **Finite-sum quadrature agreement across orders**: for `0 < lam`, `n ≤ m`, and any
polynomial `P` with `P.natDegree < 2 * n`, the `m`-node and `n`-node finite Christoffel-weight sums
coincide (weighted-integral equality for Gaussian quadrature remains open in #17961). -/
theorem sum_christoffelWeight_mul_eval_eq {lam : ℝ} (hlam : 0 < lam) {n m : ℕ}
    (hnm : n ≤ m) {P : ℝ[X]} (hP : P.natDegree < 2 * n) :
    ∑ r ∈ (monicGegenbauer lam m).roots.toFinset, christoffelWeight lam m r * P.eval r =
      ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * P.eval r := by
  have hn : 1 ≤ n := by omega
  let g := monicGegenbauer lam n
  have hg_monic : g.Monic := monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne'
  have hg_deg : g.natDegree = n := natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne'
  let Q := P /ₘ g
  let R := P %ₘ g
  have hRdeg : R.natDegree < n := hg_deg ▸ natDegree_modByMonic_lt P hg_monic
    (ne_of_apply_ne natDegree (by rw [hg_deg, natDegree_one]; omega))
  have hQdeg : Q.natDegree < n := by rw [natDegree_divByMonic P hg_monic, hg_deg]; omega
  have hsplit : P = R + g * Q := (modByMonic_add_div P g).symm
  have hmul0 : ∑ r ∈ (monicGegenbauer lam m).roots.toFinset,
      christoffelWeight lam m r * (g * Q).eval r = 0 := by
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact sum_eq_zero fun r hr => by
        rw [eval_mul, ((mem_roots hg_monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)).eq_zero,
          zero_mul, mul_zero]
    · obtain ⟨c, hc⟩ := eq_sum_gegenbauer_of_natDegree_lt hlam hQdeg
      calc ∑ r ∈ (monicGegenbauer lam m).roots.toFinset,
              christoffelWeight lam m r * (g * Q).eval r
          = ((n.factorial : ℝ) / (2 ^ n * (ascPochhammer ℝ n).eval lam)) *
              ∑ k : Fin n, c k * ∑ r ∈ (monicGegenbauer lam m).roots.toFinset,
                christoffelWeight lam m r * (gegenbauer lam n).eval r *
                  (gegenbauer lam k.val).eval r := by
            simp_rw [eval_mul, show g = monicGegenbauer lam n from rfl, monicGegenbauer_def lam n,
              hc, eval_mul, eval_C, eval_finsetSum, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
            rw [eval_mul, eval_C]
            ring
        _ = 0 := mul_eq_zero.mpr (Or.inr (sum_eq_zero fun k _ => by
              rw [sum_christoffelWeight_mul_gegenbauer hlam hlt (k.isLt.trans hlt),
                ite_eq_right k.isLt.ne', mul_zero]))
  calc ∑ r ∈ (monicGegenbauer lam m).roots.toFinset, christoffelWeight lam m r * P.eval r
      = ∑ r ∈ (monicGegenbauer lam m).roots.toFinset, christoffelWeight lam m r * R.eval r := by
          simp_rw [hsplit, eval_add, mul_add, sum_add_distrib, hmul0, add_zero]
    _ = ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * R.eval r :=
          sum_christoffelWeight_mul_eval_of_lt hlam hnm hRdeg
    _ = ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * P.eval r :=
          sum_congr rfl fun r hr => by
            have hrm := (mem_roots hg_monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)
            rw [hsplit, eval_add, eval_mul, hrm.eq_zero, zero_mul, add_zero]

end QuadratureAgreement

section SpectralBounds

private theorem symmJacobiMatrix_eq_tridiagonal (lam : ℝ) (n : ℕ) :
    symmJacobiMatrix lam n =
      tridiagonal (fun m => √(jacobiBeta lam m)) 0 (fun m => √(jacobiBeta lam m)) n := by
  ext i j
  rw [symmJacobiMatrix_apply, tridiagonal_apply]
  simp only [Pi.zero_apply]

private theorem largestRoot_eq_sup_eigenvalues {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    largestRoot lam (k + 1) = Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_symmJacobiMatrix lam (k + 1)).eigenvalues := by
  let hJ := isHermitian_symmJacobiMatrix lam (k + 1)
  have hchar : (symmJacobiMatrix lam (k + 1)).charpoly = monicGegenbauer lam (k + 1) :=
    charpoly_symmJacobiMatrix hlam (k + 1)
  have hle : Finset.univ.sup' Finset.univ_nonempty hJ.eigenvalues ≤ largestRoot lam (k + 1) := by
    refine Finset.sup'_le _ _ fun i _ => le_largestRoot hlam ?_
    refine (mem_roots
      (monic_monicGegenbauer (ascPochhammer_pos (k + 1) lam hlam).ne').ne_zero).mp ?_
    rw [← hchar, hJ.roots_charpoly_eq_eigenvalues]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hge : largestRoot lam (k + 1) ≤ Finset.univ.sup' Finset.univ_nonempty hJ.eigenvalues := by
    have hrm := largestRoot_mem_roots hlam (Nat.succ_pos k)
    rw [← hchar, hJ.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hrm
    obtain ⟨i, _, hi⟩ := hrm
    rw [← hi]
    exact Finset.le_sup' hJ.eigenvalues (Finset.mem_univ i)
  exact le_antisymm hge hle

private theorem one_le_two_mul_sqrt_jacobiBeta {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (m : ℕ) : 1 ≤ 2 * √(jacobiBeta lam m) := by
  have h4 : 1 ≤ 4 * jacobiBeta lam m := by
    rw [four_mul_jacobiBeta hlam0 m]
    have hnum : lam * (lam - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam0.le (sub_nonpos.mpr hlam1)
    have hden : 0 < (lam + (m : ℝ)) * (lam + (m : ℝ) + 1) := by positivity
    linarith [div_nonpos_of_nonpos_of_nonneg hnum hden.le]
  have hsq : (1 : ℝ) ^ 2 ≤ (2 * √(jacobiBeta lam m)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ jacobiBeta lam m)]
    linarith
  nlinarith [Real.sqrt_nonneg (jacobiBeta lam m)]

/-- **Gershgorin upper bound** for `largestRoot`: for `0 < lam` and `1 ≤ k`,
`largestRoot lam (k + 1) ≤ 2 * √(jacobiBeta lam (k - 1))`. -/
theorem largestRoot_le_two_mul_sqrt_jacobiBeta {lam : ℝ} (hlam : 0 < lam) {k : ℕ}
    (hk : 1 ≤ k) :
    largestRoot lam (k + 1) ≤ 2 * √(jacobiBeta lam (k - 1)) := by
  by_cases hlam1 : lam ≤ 1
  · exact (largestRoot_lt_one hlam (k + 1)).le.trans
      (one_le_two_mul_sqrt_jacobiBeta hlam hlam1 (k - 1))
  · have hlam_ge : 1 ≤ lam := (not_le.mp hlam1).le
    have hroot : (symmJacobiMatrix lam (k + 1)).charpoly.eval (largestRoot lam (k + 1)) = 0 := by
      rw [charpoly_symmJacobiMatrix hlam (k + 1)]
      exact eval_largestRoot_eq_zero hlam (Nat.succ_pos k)
    obtain ⟨i0, hi0⟩ := Cslib.LinearAlgebra.GershgorinAndMMatrix.gershgorin_disc_real
      (symmJacobiMatrix lam (k + 1)) hroot
    rw [symmJacobiMatrix_apply, ite_eq_left rfl, sub_zero,
      abs_of_nonneg (largestRoot_nonneg lam (k + 1))] at hi0
    have hrow : ∑ j ∈ Finset.univ.erase i0, |symmJacobiMatrix lam (k + 1) i0 j| =
        (symmJacobiMatrix lam (k + 1)).mulVec (fun _ : Fin (k + 1) => (1 : ℝ)) i0 := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
        (fun j => symmJacobiMatrix lam (k + 1) i0 j * 1) (Finset.mem_univ i0),
        symmJacobiMatrix_apply, ite_eq_left rfl, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [abs_of_nonneg (by rw [symmJacobiMatrix_apply]; split_ifs <;> positivity), mul_one]
    have hmv : (symmJacobiMatrix lam (k + 1)).mulVec (fun j : Fin (k + 1) => (1 : ℝ)) i0 =
        (if i0.val + 1 < k + 1 then √(jacobiBeta lam i0.val) else 0) +
          (if 0 < i0.val then √(jacobiBeta lam (i0.val - 1)) else 0) := by
      rw [symmJacobiMatrix_eq_tridiagonal]
      simpa using tridiagonal_mulVec (fun m => √(jacobiBeta lam m)) 0
        (fun m => √(jacobiBeta lam m)) (fun _ => (1 : ℝ)) (k + 1) i0
    have hb1 : (if i0.val + 1 < k + 1 then √(jacobiBeta lam i0.val) else 0) ≤
        √(jacobiBeta lam (k - 1)) := by
      split_ifs with hlt <;> [exact Real.sqrt_le_sqrt (jacobiBeta_mono hlam_ge (by omega));
        exact Real.sqrt_nonneg _]
    have hb2 : (if 0 < i0.val then √(jacobiBeta lam (i0.val - 1)) else 0) ≤
        √(jacobiBeta lam (k - 1)) := by
      split_ifs with hpos <;>
        [exact Real.sqrt_le_sqrt (jacobiBeta_mono hlam_ge (by have := i0.isLt; omega));
        exact Real.sqrt_nonneg _]
    linarith

/-- Rayleigh quadratic form of `symmJacobiMatrix lam (k + 1)` on `v : ℕ → ℝ`. -/
theorem symmJacobiMatrix_rayleigh_eq (lam : ℝ) (k : ℕ) (v : ℕ → ℝ) :
    dotProduct (fun i : Fin (k + 1) => v i.val)
        ((symmJacobiMatrix lam (k + 1)).mulVec fun i : Fin (k + 1) => v i.val) =
      2 * ∑ m ∈ range k, √(jacobiBeta lam m) * (v m * v (m + 1)) := by
  rw [symmJacobiMatrix_eq_tridiagonal, dotProduct_tridiagonal_mulVec]
  simp [two_mul, add_mul, mul_sum]

private theorem rayleigh_le_largestRoot {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (v : Fin (k + 1) → ℝ) :
    dotProduct v ((symmJacobiMatrix lam (k + 1)).mulVec v) ≤
      largestRoot lam (k + 1) * dotProduct v v := by
  let hJ := isHermitian_symmJacobiMatrix lam (k + 1)
  have hle : symmJacobiMatrix lam (k + 1) ≤
      largestRoot lam (k + 1) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :=
    hJ.le_smul_one_iff_eigenvalues_le.mpr fun i => by
      rw [largestRoot_eq_sup_eigenvalues hlam k]
      exact Finset.le_sup' hJ.eigenvalues (Finset.mem_univ i)
  have hnn : 0 ≤ star v ⬝ᵥ ((largestRoot lam (k + 1) •
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) - symmJacobiMatrix lam (k + 1)).mulVec v) :=
    (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hnn
  linarith

/-- **Block Rayleigh–Chebyshev lower bound**: if `c` lower-bounds `√(jacobiBeta lam m)` on
`[k + 1 - M, k - 1]` (`1 ≤ M ≤ k + 1`), then
`2 * c * cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`. -/
theorem two_mul_cos_le_largestRoot_of_le_sqrt_jacobiBeta {lam : ℝ} (hlam : 0 < lam) {k M : ℕ}
    (hM : 1 ≤ M) (hMk : M ≤ k + 1) {c : ℝ}
    (hc : ∀ m : ℕ, k + 1 - M ≤ m → m < k → c ≤ √(jacobiBeta lam m)) :
    2 * c * Real.cos (Real.pi / ((M : ℝ) + 1)) ≤ largestRoot lam (k + 1) := by
  let r0 := k + 1 - M
  let θ := Real.pi / ((M : ℝ) + 1)
  let u : ℕ → ℝ := fun t => Real.sin ((t : ℝ) * θ)
  let v : ℕ → ℝ := fun i => if r0 ≤ i then u (i - r0 + 1) else 0
  let vv : ℝ := dotProduct (fun i : Fin (k + 1) => v i.val) (fun i : Fin (k + 1) => v i.val)
  have hkM : k + 1 = r0 + M := (Nat.sub_add_cancel hMk).symm
  have hM1 : M = (M - 1) + 1 := by omega
  have hu_pos {t : ℕ} (ht1 : 1 ≤ t) (htM : t ≤ M) : 0 < u t :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((mul_div_assoc' (t : ℝ) Real.pi ((M : ℝ) + 1)).symm ▸ (div_lt_iff₀ (by positivity)).mpr
        (mul_comm ((M : ℝ) + 1) Real.pi ▸ mul_lt_mul_of_pos_right
          (by exact_mod_cast (by omega : t < M + 1) : (t : ℝ) < (M : ℝ) + 1) Real.pi_pos))
  have hvv : vv = ∑ j ∈ range M, (u (j + 1)) ^ 2 := by
    rw [show vv = ∑ i ∈ range (k + 1), v i * v i from
        Fin.sum_univ_eq_sum_range (fun i => v i * v i) (k + 1), hkM, sum_range_add,
      sum_eq_zero fun i hi => by simp [v, mem_range.mp hi], zero_add]
    exact sum_congr rfl fun j _ => by simp [v, sq]
  have hvv_pos : 0 < vv := by
    rw [hvv, hM1, sum_range_succ']
    exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => sq_nonneg _)
      (sq_pos_of_pos (hu_pos le_rfl (by omega)))
  have htrig : 2 * ∑ j ∈ range (M - 1), u (j + 1) * u (j + 2) = 2 * Real.cos θ * vv := by
    have hsum : ∑ j ∈ range M, u j * u (j + 1) + ∑ j ∈ range M, u (j + 2) * u (j + 1) =
        2 * Real.cos θ * vv := by
      rw [← sum_add_distrib, hvv, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [u]
      have h2c : (((j + 2 : ℕ) : ℝ)) = (j : ℝ) + 2 := by rw [Nat.cast_add, Nat.cast_ofNat]
      rw [h2c, show (j : ℝ) * θ = ((j : ℝ) + 1) * θ - θ by ring,
        show ((j : ℝ) + 2) * θ = ((j : ℝ) + 1) * θ + θ by ring,
        Nat.cast_succ, Real.sin_sub, Real.sin_add]
      ring
    have hl1 : ∑ j ∈ range M, u j * u (j + 1) =
        ∑ j ∈ range (M - 1), u (j + 1) * u (j + 2) := by
      conv_lhs => rw [hM1, sum_range_succ', show u 0 = 0 by simp [u], zero_mul, add_zero]
    have hl2 : ∑ j ∈ range M, u (j + 2) * u (j + 1) =
        ∑ j ∈ range (M - 1), u (j + 1) * u (j + 2) := by
      conv_lhs => rw [hM1, sum_range_succ, show M - 1 + 2 = M + 1 by omega,
        show u (M + 1) = 0 by simp [u, θ, Nat.cast_add, Nat.cast_one,
          mul_div_cancel₀ _ (by positivity : (M : ℝ) + 1 ≠ 0)], zero_mul, add_zero]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hl1, hl2] at hsum
    linarith
  have hray : c * (2 * ∑ j ∈ range (M - 1), u (j + 1) * u (j + 2)) ≤
      dotProduct (fun i : Fin (k + 1) => v i.val)
        ((symmJacobiMatrix lam (k + 1)).mulVec fun i : Fin (k + 1) => v i.val) := by
    rw [symmJacobiMatrix_rayleigh_eq, show k = r0 + (M - 1) by omega]
    conv_rhs => rw [sum_range_add, sum_eq_zero fun m hm => by simp [v, mem_range.mp hm], zero_add]
    rw [← mul_assoc, mul_comm c 2, mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) zero_le_two
    have hjM : j < M - 1 := mem_range.mp hj
    rw [show v (r0 + j) = u (j + 1) by simp [v], show v (r0 + j + 1) = u (j + 2) by
      simp [v, show r0 ≤ r0 + j + 1 by omega, show r0 + j + 1 - r0 + 1 = j + 2 by omega]]
    exact mul_le_mul_of_nonneg_right (hc (r0 + j) (Nat.le_add_right _ _) (by omega))
      (mul_nonneg (hu_pos (by omega) (by omega)).le (hu_pos (by omega) (by omega)).le)
  exact le_of_mul_le_mul_right ((show 2 * c * Real.cos θ * vv = c * (2 * Real.cos θ * vv) by
    ring).trans_le ((htrig ▸ hray).trans (rayleigh_le_largestRoot hlam k _))) hvv_pos

/-- **Rayleigh–Chebyshev lower bound** for `1 ≤ lam` and `M ≤ k + 1`:
`2 * √(jacobiBeta lam (k + 1 - M)) * cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`.
Note: for `0 < lam < 1`, `jacobiBeta lam` is decreasing, so the `1 ≤ lam` assumption is sharp
(e.g. at `lam = 1/2, k = 2, M = 3`, `2 * √(jacobiBeta (1/2) 0) * cos(π/4) = √(2/3) > √(3/5)`). -/
theorem two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot {lam : ℝ} (hlam : 1 ≤ lam) {k M : ℕ}
    (hMk : M ≤ k + 1) :
    2 * √(jacobiBeta lam (k + 1 - M)) * Real.cos (Real.pi / ((M : ℝ) + 1)) ≤
      largestRoot lam (k + 1) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hcos_le : Real.cos (Real.pi / ((0 : ℕ) + 1)) ≤ 0 := by norm_num [Real.cos_pi]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos_le).trans
      (largestRoot_nonneg lam (k + 1))
  · exact two_mul_cos_le_largestRoot_of_le_sqrt_jacobiBeta hlam0 hM hMk
      fun _ hm _ => Real.sqrt_le_sqrt (jacobiBeta_mono hlam hm)

/-- **Rayleigh–Chebyshev lower bound** for `0 < lam ≤ 1`, `1 ≤ k`, and `M ≤ k + 1`:
`2 * √(jacobiBeta lam (k - 1)) * cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`
(and in particular `cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`). -/
theorem two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot_of_le_one {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) {k M : ℕ} (hk : 1 ≤ k) (hMk : M ≤ k + 1) :
    2 * √(jacobiBeta lam (k - 1)) * Real.cos (Real.pi / ((M : ℝ) + 1)) ≤
      largestRoot lam (k + 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hcos_le : Real.cos (Real.pi / ((0 : ℕ) + 1)) ≤ 0 := by norm_num [Real.cos_pi]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcos_le).trans
      (largestRoot_nonneg lam (k + 1))
  · exact two_mul_cos_le_largestRoot_of_le_sqrt_jacobiBeta hlam0 hM hMk
      fun _ _ hm => Real.sqrt_le_sqrt (jacobiBeta_anti hlam0 hlam1 (by omega))

/-- For `0 < lam ≤ 1` and `M ≤ k + 1`, `cos (π / (M + 1)) ≤ largestRoot lam (k + 1)`. -/
theorem cos_le_largestRoot_of_le_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {k M : ℕ}
    (hMk : M ≤ k + 1) :
    Real.cos (Real.pi / ((M : ℝ) + 1)) ≤ largestRoot lam (k + 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · norm_num [Real.cos_pi]
    exact (by linarith : (-1 : ℝ) ≤ 0).trans (largestRoot_nonneg lam (k + 1))
  · simpa using two_mul_cos_le_largestRoot_of_le_sqrt_jacobiBeta (c := 1 / 2) hlam0 hM hMk
      fun m _ _ => by linarith [one_le_two_mul_sqrt_jacobiBeta hlam0 hlam1 m]

end SpectralBounds

-- Non-trivial concrete spectral evaluations at `λ = 2, k = 1, M = 2` (`√(1/6) ≤ r ≤ √(2/3) < 1`),
-- `λ = 1, k = 2, M = 2` (`1/2 ≤ largestRoot 1 3`), and `λ = 1, n = 1, m = 2` quadrature sum `= 1`.
private example :
    0 < 2 * √(jacobiBeta (2 : ℝ) 0) * Real.cos (Real.pi / 3) ∧
    2 * √(jacobiBeta (2 : ℝ) 0) * Real.cos (Real.pi / 3) ≤ largestRoot 2 2 ∧
    largestRoot 2 2 ≤ 2 * √(jacobiBeta (2 : ℝ) 0) ∧
    2 * √(jacobiBeta (2 : ℝ) 0) < 1 ∧
    (1 / 2 : ℝ) ≤ largestRoot 1 3 ∧
    ∑ r ∈ (monicGegenbauer (1 : ℝ) 2).roots.toFinset,
        christoffelWeight 1 2 r * (1 : ℝ[X]).eval r = 1 := by
  have hb : jacobiBeta (2 : ℝ) 0 = 1 / 6 := by
    rw [jacobiBeta_def]
    norm_num
  have hlo := two_mul_sqrt_jacobiBeta_mul_cos_le_largestRoot (lam := 2) (k := 1) (M := 2)
    (by norm_num) (by decide)
  have hhi := largestRoot_le_two_mul_sqrt_jacobiBeta (lam := 2) (k := 1) (by norm_num) (by decide)
  have hcos := cos_le_largestRoot_of_le_one (lam := 1) (k := 2) (M := 2)
    zero_lt_one le_rfl (by decide)
  have hquad := sum_christoffelWeight_mul_eval_eq (lam := 1) (n := 1) (m := 2) zero_lt_one
    (by decide) (P := (1 : ℝ[X])) (by simp)
  rw [show (1 + 1 - 2 : ℕ) = 0 from rfl] at hlo
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at hlo hcos
  rw [show (1 - 1 : ℕ) = 0 from rfl] at hhi
  refine ⟨?_, hlo, hhi, ?_, ?_, ?_⟩
  · rw [hb, Real.cos_pi_div_three]
    positivity
  · rw [hb]
    have hsq : (2 * √(1 / 6 : ℝ)) ^ 2 = 2 / 3 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  · simpa [Real.cos_pi_div_three] using hcos
  · rw [hquad]
    simpa using sum_christoffelWeight (lam := 1) (n := 1) zero_lt_one le_rfl

end Cslib.ForMathlib.Polynomial.Gegenbauer
