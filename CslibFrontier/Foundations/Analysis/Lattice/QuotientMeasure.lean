/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, normalized lattice quotient measures)

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
import CslibFrontier.Foundations.MeasureTheory.Group.QuotientDensity

/-!
# Normalization of lattice quotient measures

The reference measure is the canonical quotient pushforward of Haar measure restricted to
an actual fundamental domain, divided by the positive covolume. No new measure is defined;
these are consequences of Mathlib's fundamental-domain and quotient Haar measure APIs.
Fundamental domains are taken for the opposite subgroup action, following Mathlib's canonical
quotient conventions; `Cslib.ForMathlib.MeasureTheory.isAddFundamentalDomain_op_iff` converts them
to fundamental domains for the lattice itself, as the covolume API expects.

## Main results

* `ZLattice.measure_eq_ofReal_covolume_of_op`: a fundamental domain for the opposite subgroup
  action has ambient measure `ENNReal.ofReal (covolume L μ)`.
* `ZLattice.isProbabilityMeasure_normalized_quotient`: the normalized measure is a probability.
* `ZLattice.normalized_quotient_eq`: the measure does not depend on the fundamental domain
  (covolume-scaled restatement of `MeasureTheory.IsAddFundamentalDomain.addQuotientMeasure_eq`).
* `ZLattice.isAddLeftInvariant_normalized_quotient`: the normalized measure is
  translation invariant.
* `ZLattice.measurableSet_quotient_image`: the projection of a measurable set `S ⊆ E` to `E ⧸ L`
  is measurable.
* `ZLattice.normalized_quotient_image_le`: the projection of a measurable set `S ⊆ E` has
  normalized quotient measure at most `(ENNReal.ofReal (covolume L μ))⁻¹ * μ S`.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal Pointwise

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

local instance : Countable L.toAddSubgroup := inferInstanceAs (Countable L)

/-- A fundamental domain has finite ambient measure equal to the positive real covolume. -/
theorem measure_eq_ofReal_covolume_of_op {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F μ) :
    μ F = ENNReal.ofReal (covolume L μ) := by
  have h : IsAddFundamentalDomain L F μ :=
    Cslib.ForMathlib.MeasureTheory.isAddFundamentalDomain_op_iff.mp hF
  have : VAddInvariantMeasure L E μ :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  have hfin : μ F ≠ ∞ := by
    rw [← h.covolume_eq_volume μ,
      (isAddFundamentalDomain (Free.chooseBasis ℤ L) μ).covolume_eq_volume μ]
    exact (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  rw [covolume_eq_measure_fundamentalDomain L μ h, measureReal_def, ENNReal.ofReal_toReal hfin]

/-- Dividing the actual quotient measure by the lattice covolume gives a probability measure. -/
theorem isProbabilityMeasure_normalized_quotient {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F μ) :
    IsProbabilityMeasure ((ENNReal.ofReal (covolume L μ))⁻¹ •
      Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (μ.restrict F)) := by
  constructor
  rw [smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
  rw [measure_eq_ofReal_covolume_of_op L μ hF,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (covolume_pos L μ)).ne' ENNReal.ofReal_ne_top]

/-- The normalized quotient measure is independent of the chosen fundamental domain. This is a
covolume-scaled restatement of `MeasureTheory.IsAddFundamentalDomain.addQuotientMeasure_eq` using
the countability of `L.toAddSubgroup`. -/
theorem normalized_quotient_eq {F G : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F μ)
    (hG : IsAddFundamentalDomain L.toAddSubgroup.op G μ) :
    (ENNReal.ofReal (covolume L μ))⁻¹ •
      Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (μ.restrict F) =
    (ENNReal.ofReal (covolume L μ))⁻¹ •
      Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (μ.restrict G) :=
  congrArg _ (hF.addQuotientMeasure_eq μ hG)

/-- The probability reference measure on the quotient is translation invariant. -/
theorem isAddLeftInvariant_normalized_quotient {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F μ) :
    Measure.IsAddLeftInvariant ((ENNReal.ofReal (covolume L μ))⁻¹ •
      Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (μ.restrict F)) := by
  let ν := Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (μ.restrict F)
  have : HasAddFundamentalDomain L.toAddSubgroup.op E μ := ⟨F, hF⟩
  have : AddQuotientMeasureEqMeasurePreimage μ ν :=
    hF.addQuotientMeasureEqMeasurePreimage_addQuotientMeasure
  have : ν.IsAddLeftInvariant :=
    AddQuotientMeasureEqMeasurePreimage.addInvariantMeasure_quotient μ
  infer_instance

private theorem preimage_quotient_image {E : Type*} [AddCommGroup E] (L : Submodule ℤ E)
    (S : Set E) :
    (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) ⁻¹'
      ((QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) '' S) = ⋃ v : L, v +ᵥ S := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_vadd_set,
    QuotientAddGroup.eq, Submodule.vadd_def, vadd_eq_add]
  exact ⟨fun ⟨a, ha, hqa⟩ ↦ ⟨⟨-a + x, hqa⟩, a, ha, neg_add_cancel_comm a x⟩,
    fun ⟨v, a, ha, hv⟩ ↦ ⟨a, ha, by rw [← hv]; simp⟩⟩

/-- The projection of a measurable set `S ⊆ E` to `E ⧸ L` is measurable. -/
theorem measurableSet_quotient_image {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (L : Submodule ℤ E) [Countable L] {S : Set E} (hS : MeasurableSet S) :
    MeasurableSet ((QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) '' S) :=
  measurableSet_quotient.mpr <| by
    change MeasurableSet ((QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) ⁻¹'
      ((QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) '' S))
    exact preimage_quotient_image L S ▸ MeasurableSet.iUnion fun v ↦ hS.const_vadd (v : E)

/-- The projection of a measurable set `S ⊆ E` to `E ⧸ L` has normalized quotient Haar
probability at most `(ENNReal.ofReal (covolume L μ))⁻¹ * μ S`. -/
theorem normalized_quotient_image_le {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F μ) {S : Set E} (hS : MeasurableSet S) :
    ((ENNReal.ofReal (covolume L μ))⁻¹ •
      Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (μ.restrict F))
      ((QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) '' S) ≤
      (ENNReal.ofReal (covolume L μ))⁻¹ * μ S := by
  let q : E → E ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  have hB : MeasurableSet (q '' S) := measurableSet_quotient_image L hS
  have hF' : IsAddFundamentalDomain L F μ :=
    Cslib.ForMathlib.MeasureTheory.isAddFundamentalDomain_op_iff.mp hF
  have : VAddInvariantMeasure L E μ :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  rw [smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) hB,
    Measure.restrict_apply ((by fun_prop : Measurable q) hB), preimage_quotient_image L S,
    Set.iUnion_inter, hF'.measure_eq_tsum S]
  gcongr
  exact measure_iUnion_le _

end ZLattice
