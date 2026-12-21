/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/RingTheory/KrullDimension/Polynomial.lean`)

public import CslibFrontier.Init
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Heights of closed points of affine domains

Let `R` be a domain of finite type over a field `k`. Every maximal ideal of `R` has height equal
to the Krull dimension of `R` and to the transcendence degree of `R` over `k`, and these are
finite. The proof takes a Noether normalization `k[X₁, …, Xₛ] → R`: its maximal ideals have height
`s` (by induction on `s` through the Jacobson property), going down for the integrally closed base
gives the lower bound, and incomparability gives the upper bound.

## Main results

* `Cslib.ForMathlib.Ideal.exists_trdeg_eq_height`: the transcendence degree, the Krull dimension
  and the height of any maximal ideal of an affine domain are one natural number.
* `Cslib.ForMathlib.Algebra.krullDimLE_of_trdeg_le`: a bound on the transcendence degree bounds the
  Krull dimension.
* `Cslib.ForMathlib.Ideal.card_le_height_of_algebraicIndependent`: a finite algebraically
  independent family has at most as many members as the height of any maximal ideal.

## References

These are standard facts of dimension theory, not results of the paper below. Its Section 17 uses
them in the separator bound stated before the proof of Lemma 17.1 and in the proof of
Proposition 17.2.

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 17
  ][OpenAI2026HamiltonianPermanent]
-/

public section

variable {k : Type*} [Field k]

/-- Every maximal ideal of `k[X₁, …, Xₙ]` has height `n`. -/
private theorem MvPolynomial.height_of_isMaximal {n : ℕ} (m : Ideal (MvPolynomial (Fin n) k))
    [m.IsMaximal] : m.height = n := by
  classical
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toRingEquiv
    have h := e.height_map m
    simpa only [Ideal.eq_bot_of_prime (m.map (e : _ →+* k)), Ideal.height_bot,
      Nat.cast_zero] using h.symm
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).toRingEquiv
    let P := m.map (e : _ →+* Polynomial (MvPolynomial (Fin n) k))
    have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := P.under (MvPolynomial (Fin n) k)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    have h := Polynomial.height_eq_height_add_one p P
    rw [ih p] at h
    simpa only [P, e.height_map, Nat.cast_succ] using h

/-- A ring integral over `k[X₁, …, Xₛ]` has Krull dimension at most `s`. -/
private theorem ringKrullDim_le_of_isIntegral {R : Type*} [CommRing R] [Algebra k R] {s : ℕ}
    (g : MvPolynomial (Fin s) k →ₐ[k] R) (hi : g.IsIntegral) : ringKrullDim R ≤ s := by
  let B := MvPolynomial (Fin s) k
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral B R := ⟨hi⟩
  have hB : ringKrullDim B = s := by
    simp [B, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  refine le_of_le_of_eq ?_ hB
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap B R))
  intro x y hxy
  exact Ideal.IsIntegral.under_lt_under (R := B) (show x.asIdeal < y.asIdeal from hxy)

namespace Cslib.ForMathlib

variable (k) in
/-- A maximal ideal of a domain of finite type over a field has height equal to the
transcendence degree and to the Krull dimension of the domain, and these are finite. -/
theorem Ideal.exists_trdeg_eq_height {R : Type*} [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (m : Ideal R) [m.IsMaximal] :
    ∃ s : ℕ, Algebra.trdeg k R = s ∧ ringKrullDim R = s ∧ m.height = s := by
  classical
  obtain ⟨s, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k R
  let B := MvPolynomial (Fin s) k
  let := g.toRingHom.toAlgebra
  have : FaithfulSMul B R := (faithfulSMul_iff_algebraMap_injective B R).mpr hg
  have : Algebra.IsIntegral B R := ⟨hi⟩
  have : IsScalarTower k B R := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have hseq : Algebra.trdeg k R = s := by
    simpa [B, trdeg_eq_zero (R := B) (A := R)] using (lift_trdeg_add_eq k B R).symm
  let p := m.under B
  have : IsIntegrallyClosed B := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin s) k))
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m
  have hlow : (s : ℕ∞) ≤ m.height := calc
    (s : ℕ∞) = p.height := (MvPolynomial.height_of_isMaximal p).symm
    _ ≤ m.height := by rw [h]; exact le_self_add
  have hm := m.height_le_ringKrullDim_of_isPrime
  have hup := ringKrullDim_le_of_isIntegral g hi
  have hlow' : (s : WithBot ℕ∞) ≤ m.height := by exact_mod_cast hlow
  exact ⟨s, hseq, le_antisymm hup (hlow'.trans hm),
    le_antisymm (by exact_mod_cast hm.trans hup) hlow⟩

/-- An algebra of finite type over a field whose transcendence degree is at most `h` has Krull
dimension at most `h`. -/
theorem Algebra.krullDimLE_of_trdeg_le {R : Type*} [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] {h : ℕ} (hh : Algebra.trdeg k R ≤ h) :
    Ring.KrullDimLE h R := by
  rw [Ring.krullDimLE_iff]
  cases subsingleton_or_nontrivial R
  · simp [ringKrullDim_eq_bot_of_subsingleton]
  obtain ⟨s, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k R
  have hs : (s : Cardinal) ≤ Algebra.trdeg k R := by
    simpa using ((MvPolynomial.algebraicIndependent_X (Fin s) k).map' hg).lift_cardinalMk_le_trdeg
  have hsh : s ≤ h := by exact_mod_cast hs.trans hh
  exact (ringKrullDim_le_of_isIntegral g hi).trans (by exact_mod_cast hsh)

/-- In a domain of finite type over a field, a finite algebraically independent family has at
most as many members as the height of any maximal ideal. -/
theorem Ideal.card_le_height_of_algebraicIndependent {R ι : Type*} [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] [Fintype ι] {x : ι → R} (hx : AlgebraicIndependent k x)
    (m : Ideal R) [m.IsMaximal] : (Fintype.card ι : ℕ∞) ≤ m.height := by
  obtain ⟨s, he, -, hs⟩ := Ideal.exists_trdeg_eq_height k m
  have h : Fintype.card ι ≤ s := by
    simpa [he, Cardinal.mk_fintype] using hx.lift_cardinalMk_le_trdeg
  exact hs ▸ by exact_mod_cast h

end Cslib.ForMathlib
