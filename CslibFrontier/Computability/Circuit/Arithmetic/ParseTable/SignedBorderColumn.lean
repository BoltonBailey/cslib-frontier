/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EffectiveColumn
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClosure
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Effective columns from signed border circuits

A Laurent-series witness for the degree-`n` component of the signed polynomial gives
a point in the closure of the parse-table coefficient image. Renumbering the word
variables preserves the node bound. In positive characteristic, extending scalars to
an algebraic closure lets the argument work even over a finite starting field.

This connects the border-closure step to the effective columns used in the proof of
[OpenAI2026HamiltonianPermanent, Sections 16–17] for #8623.

## Main results

* `effective_column_of_signed_border_charP` supplies a column at the given prime.
* `exists_effective_column_of_signed_border_charZero` supplies one at a bounded prime
  avoiding a prescribed positive integer.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16–17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Turing.MultiTapeTM.Universal.Signed

private theorem map_border {K L σ : Type*} [Field K] [Field L] (f : K →+* L)
    {P : MvPolynomial σ K} {n s : ℕ} (h : ApproximatedWithinDegree P n s) :
    ApproximatedWithinDegree (MvPolynomial.map f P) n s := by
  obtain ⟨Q, hc, hQ⟩ := h
  refine ⟨_, ?_, hQ.map (RingTheory.LaurentSeries.mapHom f)⟩
  intro d i hi
  have ha := hc d i hi
  by_cases hd : d.degree = n
  · simp only [coeff_homogeneousComponent, hd, ite_true] at ha
    simp only [coeff_homogeneousComponent, hd, ite_true, coeff_map]
    change f ((Q.coeff d).coeff i) = _
    rw [ha]
    split <;> simp
  · simp [coeff_homogeneousComponent, hd]

private theorem rename_border {K σ τ : Type*} [Field K] (e : σ ≃ τ)
    {P : MvPolynomial σ K} {n s : ℕ} (h : ApproximatedWithinDegree P n s) :
    ApproximatedWithinDegree (rename e P) n s := by
  obtain ⟨Q, hc, hQ⟩ := h
  refine ⟨_, ?_, hQ.rename e⟩
  intro d i hi
  obtain ⟨v, rfl⟩ := (Finsupp.equivCongrLeft (M := ℕ) e).surjective d
  simpa only [coeff_homogeneousComponent, Finsupp.equivCongrLeft_apply,
    Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain,
    coeff_rename_mapDomain _ e.injective] using hc v i hi

private theorem signed_coefficients_mem_closure {K : Type*} [Field K] [Infinite K] {n s : ℕ}
    (hn : 1 ≤ n)
    (hc : ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom K) (polynomial n)) n s) :
    (fun v : DegreeIndex (n * 2) n =>
      (((rename (wordVariable n) (polynomial n)).coeff v.val : ℤ) : K)) ∈
      zeroLocus K (vanishingIdeal K (coefficientImage K (n * 2) s n)) := by
  have h := coefficient_mem_closure_of_degree_border hn (rename_border (wordVariable n) hc)
  simpa only [← map_rename, coeff_map, Int.coe_castRingHom] using h

/-- A border circuit for the signed polynomial over a field of characteristic `p` yields a
bounded effective column at the same prime, including when the base field is finite. -/
theorem effective_column_of_signed_border_charP {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {Q : Type*} [Fintype Q] {n s h : ℕ} (hn : 1 ≤ n)
    (eParam : Param (n * 2) s n ≃ Fin h)
    (hc : ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom K) (polynomial n)) n s) :
    HasEffectiveGraphColumn Q eParam p := by
  let L := AlgebraicClosure K
  have hL := map_border (algebraMap K L) hc
  rw [map_map, Subsingleton.elim ((algebraMap K L).comp (Int.castRingHom K))
    (Int.castRingHom L)] at hL
  exact hasEffectiveGraphColumn_of_coefficientClosure hn eParam
    (signed_coefficients_mem_closure hn hL)

/-- In characteristic zero a signed border circuit gives a bounded prime outside the
prescribed exceptional factor and an effective column at that prime. -/
theorem exists_effective_column_of_signed_border_charZero
    {L₀ Q : Type*} [Field L₀] [CharZero L₀] [Fintype Q]
    {n s h : ℕ} (E : ℕ) (hE : 0 < E) (hn : 1 ≤ n)
    (eParam : Param (n * 2) s n ≃ Fin h)
    (hc : ApproximatedWithinDegree (MvPolynomial.map (Int.castRingHom L₀) (polynomial n)) n s) :
    let m := n * 2
    let h₀ := Fintype.card (Param m s n)
    let d := 2 * n - 1
    let B₀ := max 1 (max m (n * (s + 1) ^ 2))
    ∃ (p : ℕ) (hp : p.Prime),
      letI : Fact p.Prime := ⟨hp⟩
      p ≤ 2 ^ (2 * (Nat.clog 2 E + B₀ * d + (d + 1) * (h₀ + 1) * (h₀ + 1) * 3 + 8)) ∧
      ¬p ∣ E ∧ HasEffectiveGraphColumn Q eParam p := by
  exact exists_prime_hasEffectiveGraphColumn_of_coefficientClosure E hE hn eParam
    (signed_coefficients_mem_closure hn hc)

end Cslib.Circuits.Arithmetic.ParseTable
