/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.RingTheory.MvPolynomial.Line
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Directions avoiding a polynomial image

## Main results

The cone of rays through an image parametrized by `h` variables is parametrized by
one extra variable. In more than `h + 1` coordinates,
`Cslib.ForMathlib.MvPolynomial.exists_homogeneous_relation_of_lt_coordinates` extracts a nonzero
homogeneous equation over any integral domain. This algebraic step is used in the projection
argument of Section 17 of [OpenAI2026HamiltonianPermanent].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial

variable {K : Type*} [CommRing K] [IsDomain K]

/-- A polynomial map with more output coordinates than parameters has a nonzero relation. -/
private theorem exists_relation_of_lt_coordinates {h n : ℕ} (Y : Fin n → MvPolynomial (Fin h) K)
    (hn : h < n) : ∃ F : MvPolynomial (Fin n) K, F ≠ 0 ∧ aeval Y F = 0 := by
  by_contra! hh
  have hi : AlgebraicIndependent K Y := algebraicIndependent_iff.mpr (by
    intro P hp
    by_contra hP
    exact hh P hP hp)
  have hcard := hi.lift_cardinalMk_le_trdeg
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
    Nat.cast_le] at hcard
  omega

omit [IsDomain K] in
private theorem homogeneous_of_line {σ ι : Type*} (Y : ι → MvPolynomial σ K)
    (F : MvPolynomial ι K) (hF : F ≠ 0)
    (h : line Y (map (algebraMap K (MvPolynomial σ K)) F) = 0) :
    ∃ (k : ℕ) (H : MvPolynomial ι K), H.IsHomogeneous k ∧ H ≠ 0 ∧ aeval Y H = 0 := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ i ∈ Finset.range (F.totalDegree + 1), homogeneousComponent i F) ≠ 0 by
      rwa [sum_homogeneousComponent])
  refine ⟨k, _, homogeneousComponent_isHomogeneous _ _, hk, ?_⟩
  have he := congrArg (fun p : Polynomial (MvPolynomial σ K) => p.coeff k) h
  let f := algebraMap K (MvPolynomial σ K)
  have hm : homogeneousComponent k (map f F) = map f (homogeneousComponent k F) := by
    ext d : 1
    rw [coeff_homogeneousComponent, coeff_map, coeff_map, coeff_homogeneousComponent]
    split <;> simp
  rw [coeff_line, hm, eval_map, Polynomial.coeff_zero] at he
  exact he

/-- In ambient dimension above `h + 1`, a polynomial image with `h` parameters
has a nonzero homogeneous relation on its cone of rays. -/
theorem exists_homogeneous_relation_of_lt_coordinates {h n : ℕ}
    (Y : Fin n → MvPolynomial (Fin h) K) (hn : h + 1 < n) :
    ∃ (k : ℕ) (H : MvPolynomial (Fin n) K), H.IsHomogeneous k ∧ H ≠ 0 ∧ aeval Y H = 0 := by
  let Z (i : Fin n) : MvPolynomial (Fin (h + 1)) K := X 0 * rename Fin.succ (Y i)
  obtain ⟨F, hF, hZ⟩ := exists_relation_of_lt_coordinates Z hn
  apply homogeneous_of_line Y F hF
  let P := MvPolynomial (Fin h) K
  let x : Fin (h + 1) → Polynomial P := Fin.cons Polynomial.X (fun i => Polynomial.C (X i))
  have hx (i : Fin n) : aeval x (Z i) = Polynomial.C (Y i) * Polynomial.X := by
    unfold Z
    rw [map_mul, aeval_X, aeval_rename, mul_comm]
    have hC : aeval (x ∘ Fin.succ) = (IsScalarTower.toAlgHom K P (Polynomial P)) := by
      ext j
      simp [x, P]
    rw [hC]
    rfl
  have he (G : MvPolynomial (Fin n) K) :
      line Y (map (algebraMap K P) G) = aeval x (aeval Z G) := by
    induction G using induction_on with
    | C a => simp [P, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin h) K) (Polynomial P)]
    | add _ _ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
    | mul_X _ i ih => rw [map_mul, map_mul, map_mul, map_mul, map_X, aeval_X, hx, ih, line_X]
  rw [he, hZ, map_zero]

end Cslib.ForMathlib.MvPolynomial
