/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Subgroup.MulOpposite
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Folding densities, opposite fundamental domains, and convolution with a density

The quotient carries its canonical quotient measurable space. Countable sums of measurable
translates give measurable automorphized densities, including densities with infinite values.
This module also relates fundamental domains of a subgroup and its opposite in commutative groups,
and gives the density of convolving an arbitrary s-finite measure with a measure having a density.

## Main results

* `Cslib.ForMathlib.QuotientAddGroup.measurable_automorphize`: measurability of an ENNReal-valued
  orbit sum.
* `Cslib.ForMathlib.QuotientAddGroup.map_withDensity_eq_withDensity_automorphize`: folding a
  density onto the quotient using an actual fundamental domain.
* `Cslib.ForMathlib.MeasureTheory.isFundamentalDomain_op_iff`,
  `Cslib.ForMathlib.MeasureTheory.isAddFundamentalDomain_op_iff`:
  equivalence of fundamental domains for a subgroup and its opposite in a commutative group.
* `MeasureTheory.mconv_withDensity_eq_withDensity_lintegral`,
  `MeasureTheory.conv_withDensity_eq_withDensity_lintegral`: left convolution with a density
  integrates the translated density against the first measure.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.ForMathlib.QuotientAddGroup

open _root_.QuotientAddGroup

variable {G : Type*} [AddGroup G] [MeasurableSpace G] {Γ : AddSubgroup G}
  [Countable Γ] [MeasurableConstVAdd Γ.op G]

/-- A measurable nonnegative density has a measurable orbit sum on the canonical measurable
quotient. No convergence or finiteness assumption is needed. -/
theorem measurable_automorphize {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (automorphize (Γ := Γ) f) := by
  apply _root_.QuotientAddGroup.measurable_from_quotient.mpr
  exact Measurable.tsum fun γ : Γ.op => hf.comp (measurable_const_vadd γ)

/-- Pushing a density onto the quotient folds its translates into the existing automorphized
density. The reference measure is the image of the ambient measure restricted to a fundamental
domain. The ambient measure need only be invariant under right translations by the subgroup;
the density may have infinite mass or infinite values. -/
theorem map_withDensity_eq_withDensity_automorphize {μ : Measure G}
    [VAddInvariantMeasure Γ.op G μ] {F : Set G}
    (hF : IsAddFundamentalDomain Γ.op F μ) {f : G → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map (mk : G → G ⧸ Γ) =
      ((μ.restrict F).map (mk : G → G ⧸ Γ)).withDensity (automorphize f) := by
  ext s hs
  have hq : Measurable (mk : G → G ⧸ Γ) := measurable_coe
  have hpre := hs.preimage hq
  rw [Measure.map_apply hq hs, withDensity_apply _ hpre,
    withDensity_apply _ hs,
    setLIntegral_map hs (measurable_automorphize hf) hq,
    ← lintegral_indicator hpre, ← lintegral_indicator hpre,
    hF.lintegral_eq_tsum'']
  trans ∫⁻ x in F, ∑' γ : Γ.op, (mk ⁻¹' s).indicator f (γ +ᵥ x) ∂μ
  · exact (lintegral_tsum fun γ : Γ.op =>
      ((hf.indicator hpre).comp (measurable_const_vadd γ)).aemeasurable).symm
  apply lintegral_congr
  intro x
  have hcoset (γ : Γ.op) : (mk (γ +ᵥ x) : G ⧸ Γ) = mk x :=
    mk_add_of_mem x γ.property
  by_cases hx : x ∈ (mk : G → G ⧸ Γ) ⁻¹' s
  · rw [Set.indicator_of_mem hx]
    change ∑' γ : Γ.op, _ = ∑' γ : Γ.op, f (γ +ᵥ x)
    apply tsum_congr
    intro γ
    exact Set.indicator_of_mem (by simpa only [Set.mem_preimage, hcoset] using hx) _
  · rw [Set.indicator_of_notMem hx]
    calc
      ∑' γ : Γ.op, (mk ⁻¹' s).indicator f (γ +ᵥ x) = ∑' _ : Γ.op, (0 : ℝ≥0∞) :=
        tsum_congr fun γ => Set.indicator_of_notMem
          (by simpa only [Set.mem_preimage, hcoset] using hx) _
      _ = 0 := tsum_zero

end Cslib.ForMathlib.QuotientAddGroup

namespace Cslib.ForMathlib.MeasureTheory

section OppositeFundamentalDomain

variable {G : Type*} [CommGroup G] [MeasurableSpace G] {Γ : Subgroup G} {s : Set G}
  {μ : Measure G}

/-- In a commutative group, a subgroup and its opposite act by the same multiplications, so they
have the same fundamental domains. -/
@[to_additive isAddFundamentalDomain_op_iff /-- In a commutative additive group, a subgroup and its
opposite act by the same translations, so they have the same fundamental domains. -/]
theorem isFundamentalDomain_op_iff :
    IsFundamentalDomain Γ.op s μ ↔ IsFundamentalDomain Γ s μ :=
  ⟨fun h => h.preimage_of_equiv (.id μ) (Subgroup.equivOp Γ).symm.bijective fun _ _ => mul_comm _ _,
    fun h => h.preimage_of_equiv (.id μ) (Subgroup.equivOp Γ).bijective fun _ _ => mul_comm _ _⟩

end OppositeFundamentalDomain

end Cslib.ForMathlib.MeasureTheory

namespace MeasureTheory

section ConvolutionDensity

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
variable {σ μ : Measure G} [SFinite σ] [SFinite μ] [μ.IsMulLeftInvariant]

/-- Convolving an arbitrary s-finite measure with a density integrates its left translates.
The first measure need not have a density, and the density may be infinite. -/
@[to_additive /-- Convolving an arbitrary s-finite measure with a density integrates its translates.
The first measure need not have a density, and the density may be infinite. -/]
theorem mconv_withDensity_eq_withDensity_lintegral {f : G → ℝ≥0∞} (hf : Measurable f) :
    σ ∗ₘ μ.withDensity f = μ.withDensity (fun x ↦ ∫⁻ y, f (y⁻¹ * x) ∂σ) := by
  have hd : Measurable (fun x ↦ ∫⁻ y, f (y⁻¹ * x) ∂σ) :=
    (hf.comp (measurable_fst.inv.mul measurable_snd)).lintegral_prod_left'
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_mconv_eq_lintegral_prod hφ, prod_withDensity_right hf,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_prod _ (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hd hφ]
  calc
    _ = ∫⁻ y, ∫⁻ x, f (y⁻¹ * x) * φ x ∂μ ∂σ := by
      apply lintegral_congr
      intro y
      rw [← lintegral_mul_left_eq_self (fun x ↦ f (y⁻¹ * x) * φ x) y]
      simp only [Pi.mul_apply, inv_mul_cancel_left]
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      apply lintegral_congr
      intro x
      exact lintegral_mul_const'' _ (by fun_prop)

end ConvolutionDensity

end MeasureTheory
