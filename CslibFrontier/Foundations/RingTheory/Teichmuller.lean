/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/RingTheory/Teichmuller.lean`)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Teichmuller

/-!
# The Teichmüller section in equal characteristic

Let `R` be an `I`-adically complete ring of prime characteristic `p`. Then `I` is proper, so
`R ⧸ I` also has characteristic `p`. Mathlib's `Perfection.quotientMulEquiv` identifies the
perfections of `R` and `R ⧸ I` as monoids. Since `R` has characteristic `p`, its forward map
`Perfection.map p (Ideal.Quotient.mk I)` is additive, so the identification is a ring
equivalence. When `R ⧸ I` is perfect, the inverse followed by the zeroth coefficient is a
ring-homomorphism section of `Ideal.Quotient.mk I`: the Teichmüller lift, which is additive in
equal characteristic.

## Main definitions

* `Cslib.ForMathlib.Perfection.quotientRingEquiv` : `Perfection.quotientMulEquiv` as a ring
  equivalence.
* `Cslib.ForMathlib.Perfection.residueSection` : a ring homomorphism `R ⧸ I →+* R` for perfect
  `R ⧸ I`.

## Main results

* `Cslib.ForMathlib.Perfection.mk_residueSection` : `residueSection` is a section of the quotient
  map.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 18.1][OpenAI2026HamiltonianPermanent]: the coefficient field of the completion at a
  place with finite residue field, obtained by lifting the roots of `T ^ q - T`.
-/

public section

namespace Cslib.ForMathlib.Perfection

open _root_.Perfection

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  (I : Ideal R) [IsAdicComplete I R]

/-- An `I`-adically complete ring of characteristic `p` has `I ≠ ⊤`, so `R ⧸ I` has
characteristic `p`. -/
private theorem charP_quotient : CharP (R ⧸ I) p :=
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h =>
    not_subsingleton R (IsHausdorff.subsingleton (h ▸ (inferInstance : IsHausdorff I R)))
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (Ideal.Quotient.mk I), CharP.cast_eq_zero, map_zero]

section

variable [CharP (R ⧸ I) p]

/-- In equal characteristic, `Perfection.quotientMulEquiv` is additive, hence a ring
equivalence. -/
noncomputable def quotientRingEquiv : Perfection R p ≃+* Perfection (R ⧸ I) p where
  __ := quotientMulEquiv p I
  map_add' := map_add (map p (Ideal.Quotient.mk I))

@[simp] theorem toMulEquiv_quotientRingEquiv :
    (quotientRingEquiv p I : Perfection R p ≃* Perfection (R ⧸ I) p) = quotientMulEquiv p I :=
  MulEquiv.ext fun _ => rfl

end

/-- For perfect `R ⧸ I`, the Teichmüller lift `R ⧸ I →+* R`, a ring-homomorphism section of the
quotient map. -/
noncomputable def residueSection [PerfectRing (R ⧸ I) p] : (R ⧸ I) →+* R :=
  haveI := charP_quotient p I
  (coeff R p 0).comp (((quotientRingEquiv p I).symm : _ →+* _).comp
    (lift p _ _ (RingHom.id (R ⧸ I))))

@[simp] theorem mk_residueSection [PerfectRing (R ⧸ I) p] (a : R ⧸ I) :
    Ideal.Quotient.mk I (residueSection p I a) = a :=
  haveI := charP_quotient p I
  congrArg (coeff (R ⧸ I) p 0) ((quotientRingEquiv p I).apply_symm_apply _)

end Cslib.ForMathlib.Perfection
