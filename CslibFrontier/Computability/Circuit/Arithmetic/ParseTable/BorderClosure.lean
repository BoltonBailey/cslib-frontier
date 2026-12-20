/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PrimeDescent
public import CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ImageHypersurface

/-!
# Border circuits give points of the parse-table image closure

For the ideal test in Sections 16–17 of [OpenAI2026HamiltonianPermanent], apply each
relation to the Laurent-series specialization of the table. The output coefficients have
no poles, so taking their constant terms preserves the relation.

## Main results

* `coefficient_mem_closure_of_degree_border` places the target coefficients in the
  closure of the parse-table image.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16–17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Cslib.ForMathlib.MvPolynomial

private theorem ofPowerSeries_coefficients {K : Type*} [Field K] (q : LaurentSeries K) (z : K)
    (h : ∀ i : ℤ, i ≤ 0 → q.coeff i = if i = 0 then z else 0) :
    ∃ u : PowerSeries K, HahnSeries.ofPowerSeries ℤ K u = q ∧ PowerSeries.constantCoeff u = z := by
  let u := PowerSeries.mk fun j => q.coeff (j : ℤ)
  refine ⟨u, ?_, ?_⟩
  · ext j
    cases j with
    | ofNat j => exact (HahnSeries.ofPowerSeries_apply_coeff u j).trans (PowerSeries.coeff_mk _ _)
    | negSucc j =>
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      · simpa using (h (.negSucc j) (by omega)).symm
      · rintro ⟨i, hi⟩
        change (i : ℤ) = Int.negSucc j at hi
        omega
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simpa using h 0 le_rfl

/-- Degree-`n` coefficients of a polynomial with a size-`s` border circuit lie in the
Zariski closure of the degree-`n` parse-table image over every infinite field. -/
theorem coefficient_mem_closure_of_degree_border {K : Type*} [Field K] [Infinite K]
    {m n s : ℕ} {P : MvPolynomial (Fin m) K} (hn : 1 ≤ n) (hc : ApproximatedWithinDegree P n s) :
    (fun v : DegreeIndex m n => P.coeff v.val) ∈
      zeroLocus K (vanishingIdeal K (coefficientImage K m s n)) := by
  classical
  obtain ⟨Q, hQ, hsize⟩ := hc
  obtain ⟨x, hx⟩ := exists_coeff_eq_spec_coord hsize hn
  let Y (v : DegreeIndex m n) := MvPolynomial.map (Int.castRingHom K) (coord m s n v.val)
  have hy (v : DegreeIndex m n) : aeval x (Y v) = Q.coeff v.val := by
    dsimp only [Y]
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom]
    have h := hx v.val
    simp only [coeff_homogeneousComponent, v.property, ite_true] at h
    rw [Subsingleton.elim ((algebraMap K (LaurentSeries K)).comp (Int.castRingHom K))
      (Int.castRingHom (LaurentSeries K))]
    exact h.symm
  choose u hu hconst using fun v : DegreeIndex m n =>
    ofPowerSeries_coefficients (Q.coeff v.val) (P.coeff v.val) (by
      simpa only [coeff_homogeneousComponent, v.property, ite_true] using hQ v.val)
  intro f hf
  rw [← range_eval_coord_eq_coefficientImage, ← ker_aeval_eq_vanishingIdeal_range] at hf
  change aeval Y f = 0 at hf
  have hzero : aeval (fun v => Q.coeff v.val) f = 0 := by
    simpa only [map_zero, comp_aeval_apply, hy] using congrArg (aeval x) hf
  have hp : eval₂Hom PowerSeries.C u f = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, map_eval₂Hom]
    have he : (HahnSeries.ofPowerSeries ℤ K).comp PowerSeries.C =
        algebraMap K (LaurentSeries K) := by
      apply RingHom.ext
      intro z
      exact (HahnSeries.ofPowerSeries_C z).trans (LaurentSeries.algebraMap_apply K z).symm
    simpa only [hu, he, ← aeval_eq_eval₂Hom] using hzero
  change eval (fun v : DegreeIndex m n => P.coeff v.val) f = 0
  have := congrArg PowerSeries.constantCoeff hp
  rw [map_zero, map_eval₂Hom] at this
  simpa only [hconst, PowerSeries.constantCoeff_comp_C, coe_eval₂Hom, eval₂_id] using this

end Cslib.Circuits.Arithmetic.ParseTable
