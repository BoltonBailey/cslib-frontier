/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CurveCuts
public import CslibFrontier.Foundations.RingTheory.CutIntersection
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import CslibFrontier.Foundations.RingTheory.AffinePointHeight
import CslibFrontier.Foundations.RingTheory.DominantComponent
import CslibFrontier.Foundations.RingTheory.FiniteGeometricPoints
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A curve through a finite intersection of chart and coefficient equations

The encoded one-parameter combinations cut the graph to a finite intersection of
exactly as many equations as parameters. Every chosen point of the original fiber
lies on a dominant component after the linear-in-time deformation.

## Main definitions

* `chartPointForms`: the output and parameter coordinates minus their values at a rational
  point.

## Main results

* `exists_compressed_cut_curve_at_point`: at a rational point of a generated chart, the
  compressed coordinate cuts and their linear deformation give a dominant curve through the
  point.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Ideal Polynomial

variable {k K R : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
  [CommRing R] [IsDomain R] [Algebra k R] {m n b h : ℕ}
  [Fintype (DegreeIndex m n)]

/-- In a field larger than the cumulative root exclusions at each step, the compressed
chart cuts yield a dominant curve through a chosen point of the original finite fiber. -/
private theorem exists_compressed_cut_curve [Algebra.FiniteType k R] (z : Fin h → R)
    (hdim : Algebra.trdeg k R = h) (f : DegreeIndex m n ⊕ Fin b → R)
    (hfin : {x : R →ₐ[k] K | ∀ i, x (f i) = 0}.Finite) (M : Ideal R) [M.IsPrime]
    (hM : ∀ i, f i ∈ M) (v : Fin h → k)
    (hcard : ∀ j < h, ∀ a : Fin j → k,
      (((span (Set.range (weightedCut f cutExponent ∘ a))).minimalPrimes.ncard *
        ((n + 1) ^ m + b) : ℕ) : ℕ∞) < ENat.card k) :
    ∃ a : Fin h → k,
      let D := weightedCut f cutExponent ∘ a
      let g (i : Fin h) := C (D i) + X * C (z i - algebraMap k R (v i))
      Module.Finite k (R ⧸ span (Set.range D)) ∧ ∃ p ∈ (span (Set.range g)).minimalPrimes,
        p < M.comap constantCoeff ∧ Transcendental k (Ideal.Quotient.mk p X) ∧
          Algebra.trdeg k (Polynomial R ⧸ p) = 1 := by
  classical
  have := Algebra.FiniteType.isNoetherianRing k R
  have := (Module.finite_iff_krullDimLE_zero k _).mp
    (Cslib.ForMathlib.Ideal.finite_quotient_of_finite_geometric_fiber f hfin)
  have := Cslib.ForMathlib.Algebra.krullDimLE_of_trdeg_le hdim.le
  have := isMaximal_of_le_of_krullDimLE_zero (span_le.mpr (Set.range_subset_iff.mpr hM))
  obtain ⟨s, hs, -, hMs⟩ := Cslib.ForMathlib.Ideal.exists_trdeg_eq_height k M
  obtain rfl : h = s := by exact_mod_cast hdim.symm.trans hs
  obtain ⟨a, ha⟩ := exists_zero_dimensional_weightedCuts f cutExponent_injective
    cutExponent_le hcard
  have hD := (Module.finite_iff_krullDimLE_zero k _).mpr ha
  refine ⟨a, hD, ?_⟩
  let D := weightedCut f cutExponent ∘ a
  let g (i : Fin h) := C (D i) + X * C (z i - algebraMap k R (v i))
  have he (i : Fin h) : constantCoeff (g i) = D i := by simp [g]
  have : Module.Finite k (R ⧸ span (Set.range (fun i => constantCoeff (g i)))) := by
    rw [show (fun i => constantCoeff (g i)) = D from funext he]
    exact hD
  refine exists_dominant_component_of_finite_fiber k g M ?_ ?_
  · intro i
    rw [he]
    exact (span_le.mpr (Set.range_subset_iff.mpr hM)) (weightedCut_mem_span f cutExponent (a i))
  simp [hMs]

/-- Fixing the output and parameter coordinates to their values at a rational point. -/
@[expose] def chartPointForms (P : R →ₐ[k] k) (y : DegreeIndex m n → R)
    (z : Fin h → R) (i : DegreeIndex m n ⊕ Fin h) : R :=
  let w := Sum.elim y z i
  w - algebraMap k R (P w)

omit [IsDomain R] [Fintype (DegreeIndex m n)] in
/-- If the outputs and chart coordinates generate the coordinate ring, fixing their values
at one point isolates it after every field extension. -/
private theorem chartPointForms_fiber_subsingleton (P : R →ₐ[k] k)
    (y : DegreeIndex m n → R) (z : Fin h → R)
    (hgen : Algebra.adjoin k (Set.range (Sum.elim y z)) = ⊤) (L : Type*) [Field L] [Algebra k L] :
    {x : R →ₐ[k] L | ∀ i, x (chartPointForms P y z i) = 0}.Subsingleton := by
  intro x hx x' hx'
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨i, rfl⟩
  have he (a : R →ₐ[k] L) (ha : a (chartPointForms P y z i) = 0) :
      a (Sum.elim y z i) = algebraMap k L (P (Sum.elim y z i)) := by
    simpa only [chartPointForms, map_sub, AlgHom.commutes, sub_eq_zero] using ha
  exact (he x (hx i)).trans (he x' (hx' i)).symm

/-- At a rational point of the generated chart, take its coordinate hyperplanes for the
auxiliary cuts. Compression and deformation then produce a curve through the point. -/
theorem exists_compressed_cut_curve_at_point (P : R →ₐ[k] k) (y : DegreeIndex m n → R)
    (z : Fin h → R) (hdim : Algebra.trdeg k R = h)
    (hgen : Algebra.adjoin k (Set.range (Sum.elim y z)) = ⊤) (v : Fin h → k)
    (hcard : ∀ j < h, ∀ a : Fin j → k,
      let I := span (Set.range (weightedCut (chartPointForms P y z) cutExponent ∘ a))
      ((I.minimalPrimes.ncard * ((n + 1) ^ m + h) : ℕ) : ℕ∞) < ENat.card k) :
    ∃ a : Fin h → k,
      let D := weightedCut (chartPointForms P y z) cutExponent ∘ a
      let g (i : Fin h) := C (D i) + X * C (z i - algebraMap k R (v i))
      Module.Finite k (R ⧸ span (Set.range D)) ∧ ∃ p ∈ (span (Set.range g)).minimalPrimes,
        p < (RingHom.ker P.toRingHom).comap constantCoeff ∧
          Transcendental k (Ideal.Quotient.mk p X) ∧ Algebra.trdeg k (Polynomial R ⧸ p) = 1 := by
  have : Algebra.FiniteType k R := ⟨Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, hgen⟩⟩
  have := RingHom.ker_isPrime P.toRingHom
  apply exists_compressed_cut_curve (K := AlgebraicClosure k) z hdim _
    (chartPointForms_fiber_subsingleton P y z hgen _).finite _ _ v hcard
  intro i
  change P (chartPointForms P y z i) = 0
  simp [chartPointForms]

end Cslib.Circuits.Arithmetic.ParseTable
