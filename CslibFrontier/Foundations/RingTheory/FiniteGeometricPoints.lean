/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Finite geometric fibers and finite coordinate algebras

A finite-type algebra over a field with finitely many points over an algebraically closed
extension is finite-dimensional, including when the algebra has nilpotents. Conversely a
finite-dimensional quotient has finitely many geometric points, and a proper quotient
of finite type has at least one.

## Main results

* `Cslib.ForMathlib.Ring.krullDimLE_zero_of_finite_maximalSpectrum`: a Jacobson ring with finitely
  many maximal ideals has Krull dimension zero.
* `Cslib.ForMathlib.Module.finite_of_finite_geometric_points`: a finite-type `k`-algebra with
  finitely many `k`-algebra maps to an algebraically closed extension is finite-dimensional over
  `k`.
* `Cslib.ForMathlib.Ideal.finite_geometric_fiber` and
  `Cslib.ForMathlib.Ideal.nonempty_geometric_fiber` give finiteness and existence of points of a
  quotient under separate hypotheses.
* `Cslib.ForMathlib.Ideal.finite_quotient_of_finite_geometric_fiber`: the quotient by functions
  with finitely many common zeros over such an extension is finite-dimensional.
* `Cslib.ForMathlib.MvPolynomial.finite_quotient_of_finite_zeroLocus`: the same for an ideal of
  polynomials in finitely many variables with a finite zero locus.

These are standard facts, not results of the paper. The proof of Proposition 17.2 of
[OpenAI2026HamiltonianPermanent] uses them when it passes from a finite set of common zeros to
a finite special fiber.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17.2, proof of Proposition 17.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib

open _root_.Ideal

/-- A Jacobson ring with finitely many maximal ideals is zero-dimensional. -/
theorem Ring.krullDimLE_zero_of_finite_maximalSpectrum (R : Type*) [CommRing R]
    [IsJacobsonRing R] [Finite (MaximalSpectrum R)] : Ring.KrullDimLE 0 R := by
  refine (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp <|
    PrimeSpectrum.discreteTopology_iff_finite_isMaximal_and_sInf_le_nilradical.mpr
      ⟨(MaximalSpectrum.equivSubtype R).finite_iff.mp ‹_›, ?_⟩).2
  rw [nilradical, radical_eq_jacobson, Ideal.jacobson]
  exact sInf_le_sInf fun _ h => h.2

/-- A maximal ideal with finite-type residue field is the kernel of a geometric point. -/
theorem Ideal.exists_algHom_ker_eq_of_isMaximal {k K R : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [CommRing R] [Algebra k R] (J : Ideal R)
    [J.IsMaximal] [Algebra.FiniteType k (R ⧸ J)] :
    ∃ f : R →ₐ[k] K, RingHom.ker f.toRingHom = J := by
  let := Ideal.Quotient.field J
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ J)
  exact ⟨(IsAlgClosed.lift : (R ⧸ J) →ₐ[k] K).comp (Quotient.mkₐ k _),
    (RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans mk_ker⟩

/-- A finite-type algebra has finite vector-space dimension when its geometric points over
an algebraically closed extension form a finite set. -/
theorem Module.finite_of_finite_geometric_points (k K R : Type*) [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Finite (R →ₐ[k] K)] : Module.Finite k R := by
  choose f hf using fun m : MaximalSpectrum R =>
    Ideal.exists_algHom_ker_eq_of_isMaximal (k := k) (K := K) m.asIdeal
  have : Finite (MaximalSpectrum R) :=
    .of_injective f fun m n e => MaximalSpectrum.ext <| by rw [← hf m, ← hf n, e]
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  exact (Module.finite_iff_krullDimLE_zero k R).mpr
    (Ring.krullDimLE_zero_of_finite_maximalSpectrum R)

/-- A module-finite quotient has only finitely many points valued in a domain. -/
theorem Ideal.finite_geometric_fiber {k K R : Type*} [CommSemiring k] [CommRing K]
    [IsDomain K] [Algebra k K] [CommRing R] [Algebra k R] (J : Ideal R)
    [Module.Finite k (R ⧸ J)] :
    {x : R →ₐ[k] K | J ≤ RingHom.ker x.toRingHom}.Finite := by
  let i := IsScalarTower.toAlgHom k K (FractionRing K)
  have : Finite ((R ⧸ J) →ₐ[k] K) :=
    Finite.of_injective (fun f => i.comp f) fun _ _ h =>
      AlgHom.ext fun a => IsFractionRing.injective K (FractionRing K) (DFunLike.congr_fun h a)
  let eval (f : (R ⧸ J) →ₐ[k] K) := f.comp (Quotient.mkₐ k J)
  exact (Set.finite_range eval).subset fun x hx =>
    ⟨Quotient.liftₐ J x hx, Quotient.liftₐ_comp J x hx⟩

/-- A proper quotient of finite type has a point over any algebraically closed extension. -/
theorem Ideal.nonempty_geometric_fiber {k K R : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [CommRing R] [Algebra k R] (J : Ideal R)
    [Algebra.FiniteType k (R ⧸ J)] (hp : J ≠ ⊤) :
    {x : R →ₐ[k] K | J ≤ RingHom.ker x.toRingHom}.Nonempty := by
  have : Nontrivial (R ⧸ J) := Quotient.nontrivial_iff.mpr hp
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (R ⧸ J)
  obtain ⟨f, -⟩ := Ideal.exists_algHom_ker_eq_of_isMaximal (k := k) (K := K) M
  refine ⟨f.comp (Quotient.mkₐ k J), fun a ha => ?_⟩
  change f (Ideal.Quotient.mk J a) = 0
  rw [Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- If functions on a finite-type algebra have finitely many common zeros over an algebraically
closed extension, the quotient by them is finite-dimensional over `k`. -/
theorem Ideal.finite_quotient_of_finite_geometric_fiber {k K R ι : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (f : ι → R) (h : {x : R →ₐ[k] K | ∀ i, x (f i) = 0}.Finite) :
    Module.Finite k (R ⧸ Ideal.span (Set.range f)) := by
  have := h.to_subtype
  have : Finite ((R ⧸ span (Set.range f)) →ₐ[k] K) :=
    .of_injective (β := {x : R →ₐ[k] K | ∀ i, x (f i) = 0})
      (fun x => ⟨x.comp (Quotient.mkₐ k _), fun i => by
        simp [Quotient.eq_zero_iff_mem.mpr (subset_span (Set.mem_range_self i))]⟩)
      fun _ _ he => Quotient.algHom_ext k (congrArg Subtype.val he)
  exact Module.finite_of_finite_geometric_points k K _

open _root_.MvPolynomial in
/-- A finite zero locus over an algebraically closed extension makes the affine polynomial
quotient finite-dimensional. -/
theorem MvPolynomial.finite_quotient_of_finite_zeroLocus {k K σ : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Finite σ] (I : Ideal (MvPolynomial σ k))
    (h : (MvPolynomial.zeroLocus K I).Finite) : Module.Finite k (MvPolynomial σ k ⧸ I) := by
  have := h.to_subtype
  have : Finite ((MvPolynomial σ k ⧸ I) →ₐ[k] K) :=
    .of_injective (β := zeroLocus K I)
      (fun x => ⟨x.comp (Quotient.mkₐ k I) ∘ X, fun p hp => by
        rw [← aeval_unique]; simp [Quotient.eq_zero_iff_mem.mpr hp]⟩)
      fun _ _ he => Quotient.algHom_ext k (algHom_ext (congrFun (congrArg Subtype.val he)))
  exact Module.finite_of_finite_geometric_points k K _

end Cslib.ForMathlib
