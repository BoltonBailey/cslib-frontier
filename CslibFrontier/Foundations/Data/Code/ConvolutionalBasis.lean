/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ConvolutionalGenerator
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# A polynomial basis for a convolutional code

Roth [Roth2006] describes a convolutional code by a full-row-rank matrix of rational
power series. The code is its row span with power-series coefficients. To preserve delays
we must keep this span, since allowing Laurent coefficients would permit division by `X`.

## Main results

* `Cslib.Code.exists_nonCatastrophic_generator` constructs a polynomial generator for the
  same code such that every polynomial output comes from a polynomial input.

## Proof

We use a different argument from Roth's reduction of maximal minors. The polynomial words
in the code form a free module over the principal ideal domain `F[X]`. A basis stays linearly
independent over the power series. Clearing denominators by units shows that it spans the
original code. Uniqueness of coordinates then excludes catastrophic error propagation.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §14.5, p. 478, and §14.8,
  Proposition 14.6, pp. 499–500][Roth2006]
-/

public section

namespace Cslib.Code

open Polynomial Matrix Submodule Module

variable {F κ ι : Type*} [Field F] [Fintype κ] [Finite ι]

private theorem clear_denominators (v : ι → PowerSeries F)
    (hv : ∀ j, ∃ p q : F[X], IsUnit (q : PowerSeries F) ∧ (q : PowerSeries F) * v j = p) :
    ∃ d : PowerSeries F, IsUnit d ∧ ∃ w : ι → F[X], (fun j => (w j : PowerSeries F)) = d • v := by
  classical
  let := Fintype.ofFinite ι
  choose p q hq hp using hv
  refine ⟨∏ j, (q j : PowerSeries F), IsUnit.prod_univ_iff.mpr hq,
    fun j => (∏ i ∈ Finset.univ.erase j, q i) * p j, ?_⟩
  funext j
  rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc,
    hp, Polynomial.coe_mul]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  rfl

omit [Finite ι] in
private theorem basis_sum {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P : Submodule R (ι → R)} (b : Basis κ R P) (x : P) :
    ∑ i, algebraMap R S (b.repr x i) • (algebraMap R S ∘ (b i).val) =
      algebraMap R S ∘ x.val := by
  have h := congrArg ((Pi.algebraMap ι R S).comp P.subtype) (b.sum_repr x)
  simp only [map_sum, map_smul] at h
  simp only [algebraMap_smul]
  exact h

omit [Fintype κ] in
private theorem extend_basis [Finite κ] {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] [FaithfulSMul R S] (C : Submodule S (ι → S))
    (b : Basis κ R ((C.restrictScalars R).comap (Pi.algebraMap ι R S)))
    (hc : C ≤ span S {v | v ∈ C ∧ ∃ w : ι → R, algebraMap R S ∘ w = v}) :
    LinearIndependent S (fun i => algebraMap R S ∘ (b i).val) ∧
      span S (Set.range (fun i => algebraMap R S ∘ (b i).val)) = C := by
  let := Fintype.ofFinite κ
  constructor
  · apply linearIndependent_algebraMap_comp_iff.mpr
    exact b.linearIndependent.map' _ (ker_subtype _)
  · refine le_antisymm (span_le.mpr ?_) (le_trans hc (span_le.mpr ?_))
    · rintro _ ⟨i, rfl⟩
      exact (b i).property
    · rintro _ ⟨hx, w, rfl⟩
      exact (mem_span_range_iff_exists_fun S).mpr ⟨_, basis_sum b ⟨w, hx⟩⟩

/-- Roth [Roth2006], Proposition 14.6, in the equivalent generator-matrix formulation
of §14.5. Each entry is a rational series as in (14.23). We allow a denominator with
any nonzero constant term, since it can be scaled to constant term one. Full row rank
is linear independence over the power-series ring, equivalently over its fraction field.
The new matrix has the same dimensions and generates exactly the same series.
The proof works over any field and includes empty coordinate types. -/
theorem exists_nonCatastrophic_generator (G : Matrix κ ι (PowerSeries F))
    (hG : LinearIndependent (PowerSeries F) G.row)
    (hr : ∀ i j, ∃ p q : F[X], IsUnit (q : PowerSeries F) ∧ (q : PowerSeries F) * G i j = p) :
    ∃ H : Matrix κ ι F[X],
      LinearIndependent (PowerSeries F) (H.map Polynomial.coeToPowerSeries.ringHom).row ∧
      span (PowerSeries F) (Set.range (H.map Polynomial.coeToPowerSeries.ringHom).row) =
        span (PowerSeries F) (Set.range G.row) ∧
      NonCatastrophic (H.map Polynomial.coeToPowerSeries.ringHom) := by
  let := Fintype.ofFinite ι
  let : Algebra F[X] (PowerSeries F) := Polynomial.coeToPowerSeries.ringHom.toAlgebra
  have : FaithfulSMul F[X] (PowerSeries F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Polynomial.coe_injective F)
  let C := span (PowerSeries F) (Set.range G.row)
  let P := (C.restrictScalars F[X]).comap (Pi.algebraMap ι F[X] (PowerSeries F))
  have hc : C ≤ span (PowerSeries F) {v | v ∈ C ∧ ∃ w : ι → F[X],
      algebraMap F[X] (PowerSeries F) ∘ w = v} := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨d, hd, w, hw⟩ := clear_denominators (G.row i) (hr i)
    exact (smul_mem_iff_of_isUnit _ hd).mp (subset_span
      ⟨C.smul_mem d (subset_span (Set.mem_range_self i)), w, hw⟩)
  obtain ⟨m, b⟩ := P.basisOfPid (Pi.basisFun F[X] ι)
  obtain ⟨hli, hspan⟩ := extend_basis C b hc
  have hcard : Fintype.card (Fin m) = Fintype.card κ := by
    rw [← finrank_span_eq_card hli, hspan, ← finrank_span_eq_card hG]
  let B := b.reindex (Fintype.equivOfCardEq hcard)
  obtain ⟨hli', hspan'⟩ := extend_basis C B hc
  let H : Matrix κ ι F[X] := Matrix.of fun i => (B i).val
  refine ⟨H, hli', hspan', ?_⟩
  intro u hu
  choose p hp using hu
  let y := u ᵥ* H.map Polynomial.coeToPowerSeries.ringHom
  have hy : y ∈ C := by
    rw [← hspan']
    exact (mem_span_range_iff_exists_fun _).mpr ⟨u, (vecMul_eq_sum ..).symm⟩
  have he : algebraMap F[X] (PowerSeries F) ∘ p = y := funext hp
  let x : P := ⟨p, show algebraMap F[X] (PowerSeries F) ∘ p ∈ C from he.symm ▸ hy⟩
  have hu' : (fun i => algebraMap F[X] (PowerSeries F) (B.repr x i)) = u := by
    apply hli'.fintypeLinearCombination_injective
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    exact (basis_sum B x).trans (he.trans (vecMul_eq_sum ..))
  exact fun i => ⟨B.repr x i, congrFun hu' i⟩

end Cslib.Code
