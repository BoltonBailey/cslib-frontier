/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution

/-!
# Independent parameters for a polynomial image

A subset of the input coordinates completes the original output algebra to one
over which all input polynomials are algebraic. Independence over the output
algebra ensures that a relation for the extended map can be specialized back to
the original outputs. Specializing the extra coordinates to constants preserves
the degree bound and the value at the prescribed point.

## Main results

* `Cslib.ForMathlib.MvPolynomial.exists_independent_image_parameters` completes the image with input
  coordinates.
* `Cslib.ForMathlib.MvPolynomial.exists_separator_of_independent_parameters` eliminates those extra
  parameters from a separating equation without increasing its degree.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Algebra Set

variable {K : Type*} [CommRing K] {σ ι τ : Type*}

/-- Adjoining a subset of the actual input variables makes the polynomial ring
algebraic over the augmented outputs. The new coordinates are independent over
the original output algebra. -/
theorem exists_independent_image_parameters [IsDomain K] (Y : ι → MvPolynomial σ K) :
    ∃ s : Set (MvPolynomial σ K), s ⊆ range X ∧
      AlgebraicIndependent (adjoin K (range Y)) ((↑) : s → MvPolynomial σ K) ∧
      Algebra.IsAlgebraic (adjoin K (range (Sum.elim ((↑) : s → MvPolynomial σ K) Y)))
        (MvPolynomial σ K) := by
  let S := adjoin K (range Y)
  have htop : adjoin S (range (X : σ → MvPolynomial σ K)) = ⊤ := by
    apply top_unique
    intro p _
    have h : adjoin K (range (X : σ → MvPolynomial σ K)) ≤
        (adjoin S (range X)).restrictScalars K :=
      adjoin_le fun _ hx => subset_adjoin hx
    apply h
    rw [adjoin_range_X]
    trivial
  have : Algebra.IsAlgebraic (adjoin S (range (X : σ → MvPolynomial σ K))) (MvPolynomial σ K) := by
    rw [htop]
    exact ⟨fun p => isAlgebraic_algebraMap (⟨p, trivial⟩ : (⊤ : Subalgebra S (MvPolynomial σ K)))⟩
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := S)
    (range (X : σ → MvPolynomial σ K))
  refine ⟨s, hs, hb.1, ?_⟩
  rw [Set.Sum.elim_range, Subtype.range_val, union_comm, adjoin_union_eq_adjoin_adjoin]
  have ht := hb.isAlgebraic
  rw [Subtype.range_val] at ht
  exact ht

/-- A relation involving auxiliary parameters independent over the output algebra
stays a relation under any substitution for them. -/
private theorem aeval_left_of_independent_parameters {A : Type*} [CommRing A]
    [Algebra K A] (Y : ι → A)
    (Z : τ → A) (hZ : AlgebraicIndependent (adjoin K (range Y)) Z)
    (P : MvPolynomial (τ ⊕ ι) K) (hp : aeval (Sum.elim Z Y) P = 0)
    (z : τ → A) : aeval (Sum.elim z Y) P = 0 := by
  let S := adjoin K (range Y)
  let y (i : ι) : S := ⟨Y i, subset_adjoin ⟨i, rfl⟩⟩
  let U : τ ⊕ ι → MvPolynomial τ S := Sum.elim X (fun i => C (y i))
  have he (z : τ → A) :
      aeval (R := S) z (aeval U P) = aeval (Sum.elim z Y) P := by
    change ((aeval (R := S) z).restrictScalars K) (aeval U P) = _
    rw [comp_aeval_apply]
    congr 2
    funext i
    cases i <;> simp [U, y]
  have hz : aeval U P = 0 := hZ.eq_zero_of_aeval_eq_zero _ ((he Z).trans hp)
  rw [← he, hz, map_zero]

private theorem aeval_specialize_left {A : Type*} [CommSemiring A] [Algebra K A]
    (z : τ → K) (a : ι → A) (P : MvPolynomial (τ ⊕ ι) K) :
    aeval a (aeval (Sum.elim (C ∘ z) X) P) =
      aeval (Sum.elim (algebraMap K A ∘ z) a) P := by
  rw [comp_aeval_apply]
  congr 2
  funext i
  cases i <;> simp

/-- A degree-bounded equation separating an augmented image at `(z, c)` descends
to an equation of no greater degree separating the original image at `c`. -/
theorem exists_separator_of_independent_parameters {A : Type*} [CommRing A]
    [Algebra K A] (Y : ι → A)
    (Z : τ → A) (hZ : AlgebraicIndependent (adjoin K (range Y)) Z)
    (z : τ → K) (c : ι → K) (P : MvPolynomial (τ ⊕ ι) K) (hp : aeval (Sum.elim Z Y) P = 0)
    (hc : eval (Sum.elim z c) P ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ P.totalDegree ∧ aeval Y Q = 0 ∧ eval c Q ≠ 0 := by
  have : Nontrivial K := ⟨_, _, hc⟩
  let L : τ ⊕ ι → MvPolynomial ι K := Sum.elim (C ∘ z) X
  refine ⟨aeval L P, Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun i => ?_) _,
    (aeval_specialize_left z Y P).trans (aeval_left_of_independent_parameters Y Z hZ P hp _), ?_⟩
  · cases i <;> simp [L]
  · change aeval c (aeval L P) ≠ 0
    rw [aeval_specialize_left]
    simpa using hc

end Cslib.ForMathlib.MvPolynomial
