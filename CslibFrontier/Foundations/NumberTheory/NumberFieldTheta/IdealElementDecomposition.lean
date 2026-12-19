/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitFundamentalDomain

/-!
# Fundamental-cone decomposition of nonzero ideal elements

Bijection between `idealSet K J × ({w : InfinitePlace K // w ≠ w₀} → ℤ)` and nonzero elements of
an integral ideal `J : (Ideal (𝓞 K))⁰` ([Hecke1917Zeta, §3, pp. 84–87]), together with
countability of `idealSet K J` and `nonzeroIdealElement K J`. Note that `idealSet K J` is
`torsion K`-invariant, retaining the `|torsion K|` roots-of-unity multiplicity while
`unitShiftIndex K` indexes the torsion-free rank-`(r₁ + r₂ - 1)` quotient.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.idealSetIntNorm`: integer norm of an element
  of `idealSet K J`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.idealSetInteger` and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.idealSetElement`: preimage of `a : idealSet K J`
  in `𝓞 K` and `K`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitShiftIndex` and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.nonzeroIdealElement`: exponent index type and
  nonzero ideal elements.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.idealElementDecompositionMap`,
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.idealElementDecompositionEquiv`, and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.idealElementMulDecompositionEquiv`:
  decomposition map and equivalences `idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J`.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.absNorm_idealSetElement`: norm compatibility
  between `idealSetElement` and `idealSetIntNorm`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.injective_idealElementDecompositionMap` and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.surjective_idealElementDecompositionMap`:
  bijectivity of the decomposition map ([Hecke1917Zeta, §3, pp. 85–86]).
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.countable_idealSet` and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.countable_nonzeroIdealElement`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §3,
  pp. 84–87.
* Ported from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`IdealElementDecomposition.lean`, derived from
  `LeanPool/lean-pool` commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`, Apache-2.0).
-/

public section

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem mixedEmbedding mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

variable (K : Type*) [Field K] [NumberField K]

/-- Integer ideal norm of an element `a : idealSet K J`. -/
@[expose] def idealSetIntNorm (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : ℕ :=
  intNorm (idealSetEquiv K J a).val

/-- Preimage in `𝓞 K` of an element `a : idealSet K J`. -/
@[expose] def idealSetInteger (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : 𝓞 K :=
  preimageOfMemIntegerSet (idealSetEquiv K J a).val

/-- `idealSetInteger K J a` belongs to `J`. -/
theorem idealSetInteger_mem (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetInteger K J a ∈ (J : Ideal (𝓞 K)) :=
  (idealSetEquiv K J a).prop

/-- `idealSetInteger K J a` is nonzero. -/
theorem idealSetInteger_ne_zero (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetInteger K J a ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero.mp (preimageOfMemIntegerSet (idealSetEquiv K J a).val).property

private theorem mixedEmbedding_idealSetInteger (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    mixedEmbedding K ((idealSetInteger K J a : 𝓞 K) : K) = (a : mixedSpace K) := by
  rw [idealSetInteger, mixedEmbedding_preimageOfMemIntegerSet, idealSetEquiv_apply]

/-- Preimage in `K` of an element `a : idealSet K J`. -/
@[expose] def idealSetElement (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) : K :=
  (idealSetInteger K J a : K)

/-- `idealSetElement K J a` is nonzero. -/
theorem idealSetElement_ne_zero (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetElement K J a ≠ 0 :=
  RingOfIntegers.coe_ne_zero_iff.mpr (idealSetInteger_ne_zero K J a)

/-- Absolute field norm of `idealSetElement K J a` equals `idealSetIntNorm K J a`. -/
theorem absNorm_idealSetElement (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    (((|Algebra.norm ℚ (idealSetElement K J a)| : ℚ) : ℝ)) = idealSetIntNorm K J a := by
  calc
    (((|Algebra.norm ℚ (idealSetElement K J a)| : ℚ) : ℝ)) =
        mixedEmbedding.norm (mixedEmbedding K (idealSetElement K J a)) := by simp
    _ = mixedEmbedding.norm (a : mixedSpace K) := by
      rw [idealSetElement, mixedEmbedding_idealSetInteger]
    _ = idealSetIntNorm K J a := by
      rw [idealSetIntNorm, intNorm_idealSetEquiv_apply]

/-- `idealSetElement K J` is injective. -/
theorem idealSetElement_injective (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealSetElement K J) := by
  intro a b hab
  apply Subtype.ext
  calc
    (a : mixedSpace K) = mixedEmbedding K (idealSetElement K J a) := by
      rw [idealSetElement, mixedEmbedding_idealSetInteger]
    _ = mixedEmbedding K (idealSetElement K J b) := congrArg _ hab
    _ = (b : mixedSpace K) := by
      rw [idealSetElement, mixedEmbedding_idealSetInteger]

/-- Exponent tuples indexing the torsion-free unit lattice `{w : InfinitePlace K // w ≠ w₀} → ℤ`.
-/
abbrev unitShiftIndex := {w : InfinitePlace K // w ≠ w₀} → ℤ

/-- Nonzero elements of an integral ideal `J : (Ideal (𝓞 K))⁰`. -/
abbrev nonzeroIdealElement (J : (Ideal (𝓞 K))⁰) :=
  {x : 𝓞 K // (x : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ∧ x ≠ 0}

/-- `idealSetInteger K J` is injective. -/
theorem idealSetInteger_injective (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealSetInteger K J) := fun _ _ hab ↦
  idealSetElement_injective K J (congrArg (fun x : 𝓞 K ↦ (x : K)) hab)

private theorem idealSetInteger_eq_of_mixedEmbedding_eq {J : (Ideal (𝓞 K))⁰}
    {c : idealSet K J} {y : 𝓞 K} (hy : mixedEmbedding K (y : K) = (c : mixedSpace K)) :
    idealSetInteger K J c = y :=
  RingOfIntegers.coe_injective <| mixedEmbedding_injective K <| by
    rw [mixedEmbedding_idealSetInteger, hy]

/-- Decomposition map sending `(a, z)` to `(fundamentalUnitForShift z)⁻¹ * idealSetInteger a` in
`nonzeroIdealElement K J`. -/
@[expose] def idealElementDecompositionMap (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K → nonzeroIdealElement K J :=
  fun p ↦
    ⟨((fundamentalUnitForShift p.2)⁻¹ : (𝓞 K)ˣ) * idealSetInteger K J p.1,
      (J : Ideal (𝓞 K)).mul_mem_left _ (idealSetInteger_mem K J p.1),
      mul_ne_zero (Units.ne_zero _) (idealSetInteger_ne_zero K J p.1)⟩

/-- Coercion of `idealElementDecompositionMap K J p` to `K`. -/
@[simp]
theorem idealElementDecompositionMap_coe (J : (Ideal (𝓞 K))⁰)
    (p : idealSet K J × unitShiftIndex K) :
    ((idealElementDecompositionMap K J p : 𝓞 K) : K) =
      (((fundamentalUnitForShift p.2)⁻¹ : (𝓞 K)ˣ) : K) * idealSetElement K J p.1 :=
  rfl

/-- `idealElementDecompositionMap K J` is injective. -/
theorem injective_idealElementDecompositionMap (J : (Ideal (𝓞 K))⁰) :
    Function.Injective (idealElementDecompositionMap K J) := by
  classical
  rintro ⟨a, z⟩ ⟨a', z'⟩ h
  have hval := congrArg (fun t : nonzeroIdealElement K J ↦ (t : 𝓞 K)) h
  change ((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) * idealSetInteger K J a =
    ((fundamentalUnitForShift z')⁻¹ : (𝓞 K)ˣ) * idealSetInteger K J a' at hval
  let v : (𝓞 K)ˣ := fundamentalUnitForShift z' * (fundamentalUnitForShift z)⁻¹
  have haeq : (v : 𝓞 K) * idealSetInteger K J a = idealSetInteger K J a' := by
    calc
      (v : 𝓞 K) * idealSetInteger K J a =
          (fundamentalUnitForShift z' : 𝓞 K) *
            (((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) * idealSetInteger K J a) := by
        simp only [v, Units.val_mul]
        ring
      _ = (fundamentalUnitForShift z' : 𝓞 K) *
            (((fundamentalUnitForShift z')⁻¹ : (𝓞 K)ˣ) * idealSetInteger K J a') :=
        congrArg _ hval
      _ = idealSetInteger K J a' := by simp
  have haembed : mixedEmbedding K ((idealSetInteger K J a : 𝓞 K) : K) = (a : mixedSpace K) :=
    mixedEmbedding_idealSetInteger K J a
  have haembed' : mixedEmbedding K ((idealSetInteger K J a' : 𝓞 K) : K) =
      (a' : mixedSpace K) :=
    mixedEmbedding_idealSetInteger K J a'
  have hsmul : v • (a : mixedSpace K) = (a' : mixedSpace K) := by
    rw [unitSMul_smul]
    grind
  have hv : v ∈ torsion K := (unit_smul_mem_iff_mem_torsion a.prop.1 v).mp (hsmul ▸ a'.prop.1)
  have hvshift : v = fundamentalUnitForShift (z' + -z) := by
    rw [fundamentalUnitForShift_add, fundamentalUnitForShift_neg]
  have hp : ((⟨v, hv⟩ : torsion K), (0 : unitShiftIndex K)) = (1, z' + -z) := by
    apply (unitDecompositionEquiv K).injective
    simp_all
  have : z' = z := by grind
  subst z'
  exact Prod.ext (idealSetInteger_injective K J (mul_left_cancel₀ (Units.ne_zero _) hval)) rfl

/-- `idealElementDecompositionMap K J` is surjective ([Hecke1917Zeta, §3, pp. 85–86]). -/
theorem surjective_idealElementDecompositionMap (J : (Ideal (𝓞 K))⁰) :
    Function.Surjective (idealElementDecompositionMap K J) := by
  classical
  intro x
  have hxemb : mixedEmbedding K ((x : 𝓞 K) : K) ≠ 0 :=
    (map_ne_zero_iff (mixedEmbedding K) (mixedEmbedding_injective K)).mpr
      (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
  have hxnorm : mixedEmbedding.norm (mixedEmbedding K ((x : 𝓞 K) : K)) ≠ 0 :=
    (norm_eq_zero_iff' (Set.mem_range_self ((x : 𝓞 K) : K))).not.mpr hxemb
  obtain ⟨u, hu⟩ := exists_unit_smul_mem hxnorm
  let a : idealSet K J :=
    ⟨u • mixedEmbedding K ((x : 𝓞 K) : K),
      mem_idealSet.mpr ⟨hu, ⟨(u : 𝓞 K) * x, (J : Ideal (𝓞 K)).mul_mem_left _ x.prop.1, by simp⟩⟩⟩
  have haInteger : idealSetInteger K J a = (u : 𝓞 K) * x :=
    idealSetInteger_eq_of_mixedEmbedding_eq K (by
      change mixedEmbedding K (((u : 𝓞 K) * x : 𝓞 K) : K) = u • mixedEmbedding K ((x : 𝓞 K) : K)
      simp)
  let p := (unitDecompositionEquiv K).symm u
  let ζ : torsion K := p.1
  let z : unitShiftIndex K := p.2
  have huDecomp : (ζ : (𝓞 K)ˣ) * fundamentalUnitForShift z = u := by
    have hp := (unitDecompositionEquiv K).apply_symm_apply u
    change unitDecompositionEquiv K (ζ, z) = u at hp
    simp_all
  have hζinv : ((ζ : (𝓞 K)ˣ)⁻¹) ∈ torsion K := (torsion K).inv_mem ζ.prop
  let b : idealSet K J :=
    ⟨((ζ : (𝓞 K)ˣ)⁻¹) • (a : mixedSpace K),
      mem_idealSet.mpr ⟨torsion_smul_mem_of_mem a.prop.1 hζinv,
        ⟨(↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) * idealSetInteger K J a,
          (J : Ideal (𝓞 K)).mul_mem_left _ (idealSetInteger_mem K J a), by
            rw [unitSMul_smul]
            push_cast
            rw [map_mul, mixedEmbedding_idealSetInteger]⟩⟩⟩
  have hbInteger : idealSetInteger K J b = (↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) * idealSetInteger K J a :=
    idealSetInteger_eq_of_mixedEmbedding_eq K (by
      change mixedEmbedding K ((((↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) * idealSetInteger K J a : 𝓞 K) : K)) =
        ((ζ : (𝓞 K)ˣ)⁻¹) • (a : mixedSpace K)
      rw [unitSMul_smul]
      push_cast
      rw [map_mul, mixedEmbedding_idealSetInteger])
  refine ⟨(b, z), Subtype.ext ?_⟩
  change ((fundamentalUnitForShift z)⁻¹ : (𝓞 K)ˣ) * idealSetInteger K J b = x
  rw [hbInteger, haInteger, ← huDecomp]
  calc
    (↑((fundamentalUnitForShift z)⁻¹) : 𝓞 K) *
        ((↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
          (((ζ : (𝓞 K)ˣ) : 𝓞 K) * (fundamentalUnitForShift z : 𝓞 K) * x)) =
      ((↑((fundamentalUnitForShift z)⁻¹) : 𝓞 K) * (↑((ζ : (𝓞 K)ˣ)⁻¹) : 𝓞 K) *
        ((ζ : (𝓞 K)ˣ) : 𝓞 K) * (fundamentalUnitForShift z : 𝓞 K)) * x := by ring
    _ = x := by simp

/-- Equivalence `idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J` via
`idealElementDecompositionMap`. -/
@[expose] def idealElementDecompositionEquiv (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J :=
  Equiv.ofBijective (idealElementDecompositionMap K J)
    ⟨injective_idealElementDecompositionMap K J, surjective_idealElementDecompositionMap K J⟩

/-- Evaluation of `idealElementDecompositionEquiv`. -/
@[simp]
theorem idealElementDecompositionEquiv_apply (J : (Ideal (𝓞 K))⁰)
    (p : idealSet K J × unitShiftIndex K) :
    idealElementDecompositionEquiv K J p = idealElementDecompositionMap K J p :=
  rfl

/-- Multiplicative variant of `idealElementDecompositionEquiv` sending `(a, z)` to
`fundamentalUnitForShift z * idealSetInteger a`. -/
@[expose] def idealElementMulDecompositionEquiv (J : (Ideal (𝓞 K))⁰) :
    idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.neg (unitShiftIndex K))).trans
    (idealElementDecompositionEquiv K J)

/-- Coercion of `idealElementMulDecompositionEquiv K J p` to `K`. -/
@[simp]
theorem idealElementMulDecompositionEquiv_coe (J : (Ideal (𝓞 K))⁰)
    (p : idealSet K J × unitShiftIndex K) :
    (((idealElementMulDecompositionEquiv K J p : nonzeroIdealElement K J) : 𝓞 K) : K) =
      ((fundamentalUnitForShift p.2 : (𝓞 K)ˣ) : K) * idealSetElement K J p.1 := by
  change (((idealElementDecompositionEquiv K J (p.1, -p.2) :
      nonzeroIdealElement K J) : 𝓞 K) : K) = _
  simp

/-- `idealSet K J` is countable. -/
theorem countable_idealSet (J : (Ideal (𝓞 K))⁰) : Countable (idealSet K J) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  exact (idealSetInteger_injective K J).countable

/-- `nonzeroIdealElement K J` is countable. -/
theorem countable_nonzeroIdealElement (J : (Ideal (𝓞 K))⁰) :
    Countable (nonzeroIdealElement K J) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  infer_instance

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
