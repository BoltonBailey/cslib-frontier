/-
Copyright (c) 2026 The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Prime Ideal Factorization Equivalence for Dedekind Domains

Bijection between nonzero ideals of a Dedekind domain `R` and multisets of height-one prime
ideals `IsDedekindDomain.HeightOneSpectrum R`.

Adapted from `LeanPool/lean-pool`
(`https://github.com/LeanPool/lean-pool`, commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`,
Apache 2.0, `LeanPool.Odlyzko.DedekindZeta.IdealPrimeFactorization`).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.idealPrimeFactors`: multiset of height-one prime
  factors of a nonzero ideal.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.idealOfPrimeFactors`: nonzero ideal obtained as
  the product of a multiset of height-one prime ideals.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.nonzeroIdealEquivPrimeFactors`: equivalence
  `{I : Ideal R // I ≠ ⊥} ≃ Multiset (IsDedekindDomain.HeightOneSpectrum R)`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.idealOfPrimeFactors_idealPrimeFactors`
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.idealPrimeFactors_idealOfPrimeFactors`
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

open Ideal IsDedekindDomain UniqueFactorizationMonoid

section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The multiset of height-one prime ideal factors of a nonzero ideal `I` in a Dedekind
domain. -/
noncomputable def idealPrimeFactors (I : {I : Ideal R // I ≠ ⊥}) :
    Multiset (HeightOneSpectrum R) :=
  Multiset.pmap
    (p := fun P : Ideal R ↦ Prime P)
    (fun _ hP ↦ HeightOneSpectrum.ofPrime hP)
    (normalizedFactors (I : Ideal R))
    prime_of_normalized_factor

/-- The nonzero ideal formed by multiplying a multiset of height-one prime ideals. -/
noncomputable def idealOfPrimeFactors (m : Multiset (HeightOneSpectrum R)) :
    {I : Ideal R // I ≠ ⊥} :=
  ⟨(m.map HeightOneSpectrum.asIdeal).prod,
    Multiset.prod_ne_zero fun h ↦ by
      obtain ⟨P, -, heq⟩ := Multiset.mem_map.mp h
      exact P.ne_bot heq⟩

@[simp]
theorem idealOfPrimeFactors_coe (m : Multiset (HeightOneSpectrum R)) :
    (idealOfPrimeFactors m : Ideal R) = (m.map HeightOneSpectrum.asIdeal).prod := by
  rfl

@[simp]
theorem idealOfPrimeFactors_idealPrimeFactors (I : {I : Ideal R // I ≠ ⊥}) :
    idealOfPrimeFactors (idealPrimeFactors I) = I := by
  apply Subtype.ext
  simp only [idealOfPrimeFactors_coe, idealPrimeFactors, Multiset.map_pmap]
  have hmap :
      Multiset.pmap (fun P (_ : Prime P) ↦ (HeightOneSpectrum.ofPrime ‹_›).asIdeal)
        (normalizedFactors (I : Ideal R)) prime_of_normalized_factor =
        normalizedFactors (I : Ideal R) := by
    calc
      _ = Multiset.pmap (fun P (_ : Prime P) ↦ P)
          (normalizedFactors (I : Ideal R)) prime_of_normalized_factor := by simp
      _ = Multiset.map id (normalizedFactors (I : Ideal R)) := Multiset.pmap_eq_map _ _ _ _
      _ = normalizedFactors (I : Ideal R) := Multiset.map_id _
  rw [hmap]
  exact prod_normalizedFactors_eq_self I.property

@[simp]
theorem idealPrimeFactors_idealOfPrimeFactors (m : Multiset (HeightOneSpectrum R)) :
    idealPrimeFactors (idealOfPrimeFactors m) = m := by
  rw [idealPrimeFactors]
  have hprime : ∀ P ∈ m.map HeightOneSpectrum.asIdeal, Prime P := by
    intro P hP
    obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.mp hP
    exact Q.prime
  have hnorm : normalizedFactors (idealOfPrimeFactors m : Ideal R) =
      m.map HeightOneSpectrum.asIdeal := by
    rw [idealOfPrimeFactors_coe]
    exact normalizedFactors_prod_of_prime hprime
  have hpmap : ∀ (l : Multiset (HeightOneSpectrum R))
      (hl : ∀ P ∈ l.map HeightOneSpectrum.asIdeal, Prime P),
      Multiset.pmap (fun _ hP ↦ HeightOneSpectrum.ofPrime hP)
        (l.map HeightOneSpectrum.asIdeal) hl = l := by
    intro l hl
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
        simp only [Multiset.map_cons, Multiset.pmap_cons]
        congr 1
        exact ih fun Q hQ ↦ hl Q (by simp [hQ])
  simp only [hnorm]
  exact hpmap m hprime

/-- Equivalence between nonzero ideals of a Dedekind domain `R` and multisets of height-one
prime ideals of `R`. -/
noncomputable def nonzeroIdealEquivPrimeFactors (R : Type*) [CommRing R] [IsDedekindDomain R] :
    {I : Ideal R // I ≠ ⊥} ≃ Multiset (HeightOneSpectrum R) where
  toFun := idealPrimeFactors
  invFun := idealOfPrimeFactors
  left_inv := idealOfPrimeFactors_idealPrimeFactors
  right_inv := idealPrimeFactors_idealOfPrimeFactors

@[simp]
theorem nonzeroIdealEquivPrimeFactors_apply (I : {I : Ideal R // I ≠ ⊥}) :
    nonzeroIdealEquivPrimeFactors R I = idealPrimeFactors I := by
  rfl

@[simp]
theorem nonzeroIdealEquivPrimeFactors_symm_apply (m : Multiset (HeightOneSpectrum R)) :
    (nonzeroIdealEquivPrimeFactors R).symm m = idealOfPrimeFactors m := by
  rfl

private example :
    let I : {I : Ideal ℤ // I ≠ ⊥} := ⟨Ideal.span {(6 : ℤ)}, by
      intro h
      have h6 : (6 : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span rfl
      norm_num at h6⟩
    idealOfPrimeFactors (nonzeroIdealEquivPrimeFactors ℤ I) = I := by
  intro I
  exact idealOfPrimeFactors_idealPrimeFactors I

end

end Cslib.ForMathlib.NumberTheory.DedekindZeta
