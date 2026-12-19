/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted All-Field Polymatroid Subspace Agreement

This module proves the weighted all-field polymatroid subspace-agreement theorem and constructs
exact tightness witnesses for every dimension `d ≥ 1`, point-set size `L ≥ 1`, and capacity `M ≥ 0`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.polymatroid_subspace_agreement`: weighted all-field polymatroid
  subspace-agreement bound `∑ α ∈ D, c α * posSub (C α).card 1 ≤ (P.card - 1) * M`.
* `Cslib.Code.FoldedRSProximityGaps.polymatroid_subspace_agreement_tight`: exact tightness witness
  attaining equality for every `d ≥ 1`, `L ≥ 1`, `M ≥ 0` over any field of size at least `L`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators
open Finset

/-- Fiberwise identity for `posSub (·) 1` under any map `π : V → W`. -/
private lemma posSub_one_fiber_decomp {V W : Type*} [DecidableEq W]
    (π : V → W) (C : Finset V) (P' : Finset W) (hCP' : C.image π ⊆ P') :
    posSub C.card 1 =
      posSub (C.image π).card 1 +
      ∑ y ∈ P', posSub (C.filter (fun v => π v = y)).card 1 := by
  by_cases hC : C.Nonempty
  · have himg : (C.image π).Nonempty := hC.image π
    rw [posSub_eq_sub_of_ge hC.card_pos, posSub_eq_sub_of_ge himg.card_pos, Nat.cast_one]
    have hsplit : ∑ y ∈ P', posSub (C.filter (fun v => π v = y)).card 1 =
        ∑ y ∈ C.image π, (((C.filter (fun v => π v = y)).card : ℝ) - 1) := by
      rw [← Finset.sum_subset hCP']
      · apply Finset.sum_congr rfl
        intro y hy
        obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hy
        have hpos : 1 ≤ (C.filter (fun w => π w = π v)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvC, rfl⟩⟩
        simpa only [Nat.cast_one] using posSub_eq_sub_of_ge hpos
      · intro y _ hy
        have hempty : C.filter (fun v => π v = y) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v hv hEq
          exact hy (Finset.mem_image.mpr ⟨v, hv, hEq⟩)
        rw [hempty, Finset.card_empty, posSub_eq_zero_of_le (by omega)]
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ∑ y ∈ C.image π, (C.filter (fun v => π v = y)).card = C.card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := π) (s := C) (t := C.image π)
        (fun x hx => Finset.mem_image_of_mem π hx)).symm
    have hcardR : (∑ y ∈ C.image π, ((C.filter (fun v => π v = y)).card : ℝ)) = (C.card : ℝ) := by
      exact_mod_cast hcard
    rw [hcardR]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hC
    subst hC
    simp [posSub_eq_zero_of_le]

/-- Rank-nullity identity for quotienting `K ⊓ W` by `Ustar ≤ W`. -/
private lemma finrank_map_mkQ_inf_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Ustar K W : Submodule F V) (hUW : Ustar ≤ W) :
    Module.finrank F ((K.map Ustar.mkQ ⊓ W.map Ustar.mkQ : Submodule F (V ⧸ Ustar))) +
      Module.finrank F (K ⊓ Ustar : Submodule F V) =
      Module.finrank F (K ⊓ W : Submodule F V) := by
  let φ : (K ⊓ W : Submodule F V) →ₗ[F] (V ⧸ Ustar) := Ustar.mkQ.comp (K ⊓ W).subtype
  have hrange : LinearMap.range φ = K.map Ustar.mkQ ⊓ W.map Ustar.mkQ := by
    ext z
    simp only [LinearMap.mem_range, φ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mem_inf, Submodule.mem_map]
    constructor
    · rintro ⟨⟨v, hvK, hvW⟩, rfl⟩
      exact ⟨⟨v, hvK, rfl⟩, ⟨v, hvW, rfl⟩⟩
    · rintro ⟨⟨v, hvK, rfl⟩, ⟨w, hwW, hwv⟩⟩
      have hsub : v - w ∈ Ustar := by
        rw [← Submodule.Quotient.eq]
        exact hwv.symm
      have hvW : v ∈ W := by
        have h1 := W.add_mem (hUW hsub) hwW
        simpa using h1
      exact ⟨⟨v, hvK, hvW⟩, rfl⟩
  have hker_eq : (LinearMap.ker φ).map (K ⊓ W).subtype = K ⊓ Ustar := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, φ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_inf]
    constructor
    · rintro ⟨⟨x, hxK, _⟩, hxU, rfl⟩
      exact ⟨hxK, hxU⟩
    · rintro ⟨hvK, hvU⟩
      exact ⟨⟨v, hvK, hUW hvU⟩, hvU, rfl⟩
  have hker_dim :
      Module.finrank F (LinearMap.ker φ) = Module.finrank F (K ⊓ Ustar : Submodule F V) := by
    rw [← Submodule.finrank_map_subtype_eq (K ⊓ W) (LinearMap.ker φ), hker_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, hker_dim] at hrn
  exact hrn

/-- Induction for Theorem 6 (`polymatroid_subspace_agreement`).

Induct first on the ambient dimension. After discarding zero kernels, a nonzero proper
tight subspace lets us apply the smaller-dimensional bound twice, once on each occupied
fiber and once on the quotient. The contributions add up by `posSub_one_fiber_decomp`.

In the absence of a tight subspace, induct on the number of positive weights. For two or
more such weights, perturb a pair while preserving the full-space constraint and without
decreasing the objective. At the first boundary either one weight vanishes, reducing the
support, or a proper nonzero subspace becomes tight, reducing the dimension as above. -/
private lemma polymatroid_subspace_agreement_aux {F ι : Type*} [Field F] :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = d →
      ∀ (D : Finset ι) (K : ι → Submodule F V) (c : ι → ℝ) (M : ℝ),
        IsHereditarilyBounded D K c M →
        ∀ (P : Finset V), P.Nonempty →
        ∀ (C : ι → Finset V), (∀ α ∈ D, C α ⊆ P) →
        (∀ α ∈ D, ∃ x : V, ∀ y ∈ C α, y - x ∈ K α) →
        ∑ α ∈ D, c α * posSub (C α).card 1 ≤ ((P.card : ℝ) - 1) * M := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hdim D K c M hb P hP C hCP hcos
    obtain ⟨hc_nn, hM_nn, hbound⟩ := hb
    have hP1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hP.card_pos
    have hbot_zero : ∀ α ∈ D, K α = ⊥ → posSub (C α).card 1 = 0 := by
      intro α hα hK
      apply posSub_eq_zero_of_le
      obtain ⟨x, hx⟩ := hcos α hα
      have hsub : C α ⊆ {x} := by
        intro y hy
        rw [Finset.mem_singleton]
        have hmem := hx y hy
        rw [hK, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp hmem
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
    -- Base case `d = 0`
    by_cases hd0 : d = 0
    · have hVbot : ∀ U : Submodule F V, U = ⊥ := fun U =>
        Submodule.finrank_eq_zero.mp
          (Nat.eq_zero_of_le_zero (by have := Submodule.finrank_le U; omega))
      have hsum0 : ∑ α ∈ D, c α * posSub (C α).card 1 = 0 :=
        Finset.sum_eq_zero fun α hα => by rw [hbot_zero α hα (hVbot (K α)), mul_zero]
      rw [hsum0]; nlinarith
    -- Restrict to indices with nontrivial kernel `K α ≠ ⊥`
    let D' := D.filter (fun α => K α ≠ ⊥)
    have hD'_sub : D' ⊆ D := Finset.filter_subset _ _
    have hD'_Kpos : ∀ α ∈ D', 1 ≤ Module.finrank F (K α) := by
      intro α hα
      have hne : K α ≠ ⊥ := (Finset.mem_filter.mp hα).right
      by_contra h0
      push Not at h0
      exact hne (Submodule.finrank_eq_zero.mp (by omega))
    have hsum_eq_D' : ∑ α ∈ D, c α * posSub (C α).card 1 =
        ∑ α ∈ D', c α * posSub (C α).card 1 := by
      symm
      apply Finset.sum_subset hD'_sub
      intro α hα hnot
      have hK : K α = ⊥ := by
        simp only [D', Finset.mem_filter, hα, true_and, not_not] at hnot
        exact hnot
      rw [hbot_zero α hα hK, mul_zero]
    rw [hsum_eq_D']
    -- Base case `d = 1`
    by_cases hd1 : d = 1
    · have hKtop : ∀ α ∈ D', K α = ⊤ := fun α hα =>
        Submodule.eq_top_of_finrank_eq
          (by have := hD'_Kpos α hα; have := Submodule.finrank_le (K α); omega)
      have hsum_c : ∑ α ∈ D', c α ≤ M := by
        have htop := hbound ⊤
        rw [finrank_top, hdim, hd1, Nat.cast_one, mul_one] at htop
        have htop' : ∑ α ∈ D, c α * (Module.finrank F (K α) : ℝ) ≤ M := by
          convert htop using 2 with α _
          rw [inf_top_eq]
        calc ∑ α ∈ D', c α
            = ∑ α ∈ D', c α * (Module.finrank F (K α) : ℝ) := by
              apply Finset.sum_congr rfl
              intro α hα
              rw [hKtop α hα, finrank_top, hdim, hd1, Nat.cast_one, mul_one]
          _ ≤ ∑ α ∈ D, c α * (Module.finrank F (K α) : ℝ) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hD'_sub
              intro α hα _
              exact mul_nonneg (hc_nn α hα) (Nat.cast_nonneg _)
          _ ≤ M := htop'
      calc ∑ α ∈ D', c α * posSub (C α).card 1
          ≤ ∑ α ∈ D', c α * ((P.card : ℝ) - 1) := by
            apply Finset.sum_le_sum
            intro α hα
            have hαD : α ∈ D := hD'_sub hα
            apply mul_le_mul_of_nonneg_left _ (hc_nn α hαD)
            have h1 := posSub_eq_sub_of_ge hP.card_pos
            simp only [Nat.cast_one] at h1
            rw [← h1]
            exact posSub_le_posSub (Finset.card_le_card (hCP α hαD))
        _ = (∑ α ∈ D', c α) * ((P.card : ℝ) - 1) := by rw [← Finset.sum_mul]
        _ ≤ M * ((P.card : ℝ) - 1) := by nlinarith
        _ = ((P.card : ℝ) - 1) * M := mul_comm _ _
    -- Inductive step: `d ≥ 2`
    have hb_D' : IsHereditarilyBounded D' K c M := by
      refine ⟨fun α hα => hc_nn α (hD'_sub hα), hM_nn, fun U => ?_⟩
      calc ∑ α ∈ D', c α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ)
          ≤ ∑ α ∈ D, c α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hD'_sub
            intro α hα _
            exact mul_nonneg (hc_nn α hα) (Nat.cast_nonneg _)
        _ ≤ M * (Module.finrank F U : ℝ) := hbound U
    -- Allow arbitrary weights here so the argument also applies after the perturbation.
    have bound_of_tight_subspace : ∀ (c' : ι → ℝ), IsHereditarilyBounded D' K c' M →
        (∃ Ustar : Submodule F V, 1 ≤ Module.finrank F Ustar ∧ Module.finrank F Ustar < d ∧
          ∑ α ∈ D', c' α * (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) =
            M * (Module.finrank F Ustar : ℝ)) →
        ∑ α ∈ D', c' α * posSub (C α).card 1 ≤ ((P.card : ℝ) - 1) * M := by
      intro c' hb' ⟨Ustar, hU1, hUd, hUtight⟩
      obtain ⟨hc'_nn, _, hbound'⟩ := hb'
      let π := Ustar.mkQ
      let P' : Finset (V ⧸ Ustar) := P.image π
      have hP'_ne : P'.Nonempty := hP.image π
      have hfiber : ∀ y ∈ P',
          ∑ α ∈ D', c' α * posSub ((C α).filter (fun v => π v = y)).card 1 ≤
            (((P.filter (fun v => π v = y)).card : ℝ) - 1) * M := by
        intro y hy
        have hPy_ne : (P.filter (fun v => π v = y)).Nonempty := by
          obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨p, Finset.mem_filter.mpr ⟨hpP, rfl⟩⟩
        obtain ⟨py, hpy⟩ := hPy_ne
        have hpy_eq : π py = y := (Finset.mem_filter.mp hpy).right
        let shift : V → Ustar := fun v =>
          if h : v - py ∈ Ustar then ⟨v - py, h⟩ else 0
        have hshift_inj : ∀ v1 ∈ P.filter (fun v => π v = y),
            ∀ v2 ∈ P.filter (fun v => π v = y), shift v1 = shift v2 → v1 = v2 := by
          intro v1 hv1 v2 hv2 heq
          have h1 : v1 - py ∈ Ustar := by
            rw [← Submodule.Quotient.eq]
            exact (Finset.mem_filter.mp hv1).right.trans hpy_eq.symm
          have h2 : v2 - py ∈ Ustar := by
            rw [← Submodule.Quotient.eq]
            exact (Finset.mem_filter.mp hv2).right.trans hpy_eq.symm
          simp only [shift, h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
          exact sub_left_inj.mp heq
        let Py_U : Finset Ustar := (P.filter (fun v => π v = y)).image shift
        have hPy_U_card : Py_U.card = (P.filter (fun v => π v = y)).card :=
          Finset.card_image_of_injOn (fun v1 hv1 v2 hv2 h => hshift_inj v1 hv1 v2 hv2 h)
        have hPy_U_ne : Py_U.Nonempty := ⟨shift py, Finset.mem_image_of_mem shift hpy⟩
        let KU : ι → Submodule F Ustar := fun α => (K α).comap Ustar.subtype
        let CU : ι → Finset Ustar := fun α => ((C α).filter (fun v => π v = y)).image shift
        have hCU_card : ∀ α ∈ D', (CU α).card = ((C α).filter (fun v => π v = y)).card := by
          intro α hα
          apply Finset.card_image_of_injOn
          intro v1 hv1 v2 hv2 heq
          have hsub : (C α).filter (fun v => π v = y) ⊆ P.filter (fun v => π v = y) :=
            Finset.filter_subset_filter _ (hCP α (hD'_sub hα))
          exact hshift_inj v1 (hsub hv1) v2 (hsub hv2) heq
        have hhbU : IsHereditarilyBounded D' KU c' M := by
          refine ⟨hc'_nn, hM_nn, fun W => ?_⟩
          have hdimW : Module.finrank F W = Module.finrank F (W.map Ustar.subtype) :=
            (Submodule.finrank_map_subtype_eq Ustar W).symm
          have hdim_inf : ∀ α, Module.finrank F (KU α ⊓ W : Submodule F Ustar) =
              Module.finrank F (K α ⊓ W.map Ustar.subtype : Submodule F V) := by
            intro α
            rw [← Submodule.finrank_map_subtype_eq Ustar (KU α ⊓ W)]
            have hsub_eq : (KU α ⊓ W).map Ustar.subtype = K α ⊓ W.map Ustar.subtype := by
              ext v
              simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap,
                Submodule.coe_subtype, KU]
              constructor
              · rintro ⟨⟨x, hxU⟩, ⟨hxK, hxW⟩, rfl⟩
                exact ⟨hxK, ⟨⟨x, hxU⟩, hxW, rfl⟩⟩
              · rintro ⟨hvK, ⟨x, hxW, rfl⟩⟩
                exact ⟨x, ⟨hvK, hxW⟩, rfl⟩
            rw [hsub_eq]
          simp_rw [hdim_inf, hdimW]
          exact hbound' (W.map Ustar.subtype)
        have hcosU : ∀ α ∈ D', ∃ x : Ustar, ∀ z ∈ CU α, z - x ∈ KU α := by
          intro α hα
          by_cases hne : ((C α).filter (fun v => π v = y)).Nonempty
          · obtain ⟨q, hq⟩ := hne
            refine ⟨shift q, ?_⟩
            intro z hz
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
            have hq_mem : q - py ∈ Ustar := by
              rw [← Submodule.Quotient.eq]
              exact (Finset.mem_filter.mp hq).right.trans hpy_eq.symm
            have hv_mem : v - py ∈ Ustar := by
              rw [← Submodule.Quotient.eq]
              exact (Finset.mem_filter.mp hv).right.trans hpy_eq.symm
            simp only [shift, hq_mem, hv_mem, ↓reduceDIte, KU,
              Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
            obtain ⟨x0, hx0⟩ := hcos α (hD'_sub hα)
            have hvK := hx0 v (Finset.mem_filter.mp hv).left
            have hqK := hx0 q (Finset.mem_filter.mp hq).left
            have hsubK := (K α).sub_mem hvK hqK
            convert hsubK using 1
            abel
          · refine ⟨0, ?_⟩
            intro z hz
            obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hz
            exact absurd ⟨v, hv⟩ hne
        have hres := ih (Module.finrank F Ustar) hUd (V := Ustar) rfl D' KU c' M hhbU
          Py_U hPy_U_ne CU (fun α hα => Finset.image_subset_image
            (Finset.filter_subset_filter _ (hCP α (hD'_sub hα)))) hcosU
        rw [hPy_U_card] at hres
        convert hres using 1
        apply Finset.sum_congr rfl
        intro α hα
        rw [hCU_card α hα]
      have hquot : ∑ α ∈ D', c' α * posSub ((C α).image π).card 1 ≤
          ((P'.card : ℝ) - 1) * M := by
        let Kbar : ι → Submodule F (V ⧸ Ustar) := fun α => (K α).map π
        have hdimQ : Module.finrank F (V ⧸ Ustar) < d := by
          have hrn := Submodule.finrank_quotient_add_finrank Ustar
          omega
        have hhbQ : IsHereditarilyBounded D' Kbar c' M := by
          refine ⟨hc'_nn, hM_nn, fun Wbar => ?_⟩
          let W := Wbar.comap π
          have hUW : Ustar ≤ W := by
            intro x hx
            simp only [W, Submodule.mem_comap, π, Submodule.mkQ_apply,
              (Submodule.Quotient.mk_eq_zero Ustar).mpr hx, Submodule.zero_mem]
          have hWmap : W.map π = Wbar :=
            Submodule.map_comap_eq_of_surjective Ustar.mkQ_surjective Wbar
          have hdimWbar : (Module.finrank F Wbar : ℝ) =
              (Module.finrank F W : ℝ) - (Module.finrank F Ustar : ℝ) := by
            have h1 := finrank_map_mkQ_inf_eq Ustar ⊤ W hUW
            have htopQ : (⊤ : Submodule F V).map Ustar.mkQ = ⊤ := by
              rw [← LinearMap.range_eq_map]
              exact LinearMap.range_eq_top.mpr Ustar.mkQ_surjective
            rw [htopQ, hWmap, top_inf_eq, top_inf_eq, top_inf_eq] at h1
            have h1R : (Module.finrank F Wbar : ℝ) + (Module.finrank F Ustar : ℝ) =
                (Module.finrank F W : ℝ) := by exact_mod_cast h1
            linarith
          have hdim_inf : ∀ α,
              (Module.finrank F (Kbar α ⊓ Wbar : Submodule F (V ⧸ Ustar)) : ℝ) =
              (Module.finrank F (K α ⊓ W : Submodule F V) : ℝ) -
              (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) := by
            intro α
            have h1 := finrank_map_mkQ_inf_eq Ustar (K α) W hUW
            rw [hWmap] at h1
            have h1R : (Module.finrank F (Kbar α ⊓ Wbar : Submodule F (V ⧸ Ustar)) : ℝ) +
                (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) =
                (Module.finrank F (K α ⊓ W : Submodule F V) : ℝ) := by exact_mod_cast h1
            linarith
          simp_rw [hdim_inf, mul_sub, Finset.sum_sub_distrib, hUtight, hdimWbar]
          have hW := hbound' W
          linarith
        have hcosQ : ∀ α ∈ D', ∃ x : V ⧸ Ustar, ∀ z ∈ (C α).image π, z - x ∈ Kbar α := by
          intro α hα
          obtain ⟨x0, hx0⟩ := hcos α (hD'_sub hα)
          refine ⟨π x0, ?_⟩
          intro z hz
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
          rw [← map_sub]
          exact Submodule.mem_map_of_mem (hx0 v hv)
        exact ih (Module.finrank F (V ⧸ Ustar)) hdimQ (V := V ⧸ Ustar) rfl
          D' Kbar c' M hhbQ P' hP'_ne (fun α => (C α).image π)
          (fun α hα => Finset.image_subset_image (hCP α (hD'_sub hα))) hcosQ
      have hdecomp : ∑ α ∈ D', c' α * posSub (C α).card 1 =
          (∑ α ∈ D', c' α * posSub ((C α).image π).card 1) +
          ∑ y ∈ P', ∑ α ∈ D', c' α * posSub ((C α).filter (fun v => π v = y)).card 1 := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro α hα
        rw [← Finset.mul_sum, ← mul_add]
        congr 1
        exact posSub_one_fiber_decomp π (C α) P'
          (Finset.image_subset_image (hCP α (hD'_sub hα)))
      rw [hdecomp]
      have hsum_fib := Finset.sum_le_sum hfiber
      have hP_card : ∑ y ∈ P', ((P.filter (fun v => π v = y)).card : ℝ) = (P.card : ℝ) := by
        have hnat : ∑ y ∈ P', (P.filter (fun v => π v = y)).card = P.card := by
          simpa [P'] using (Finset.card_eq_sum_card_fiberwise (f := π) (s := P) (t := P')
            (fun x hx => Finset.mem_image_of_mem π hx)).symm
        exact_mod_cast hnat
      have hrhs_eq : (((P'.card : ℝ) - 1) * M) +
          ∑ y ∈ P', (((P.filter (fun v => π v = y)).card : ℝ) - 1) * M =
          ((P.card : ℝ) - 1) * M := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hP_card, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        ring
      linarith
    -- Inner induction on `s = |supp(c)|` over `D'`
    suffices ∀ (s : ℕ) (c' : ι → ℝ), IsHereditarilyBounded D' K c' M →
        (D'.filter (fun α => 0 < c' α)).card ≤ s →
        ∑ α ∈ D', c' α * posSub (C α).card 1 ≤ ((P.card : ℝ) - 1) * M by
      exact this D'.card c hb_D' (Finset.card_le_card (Finset.filter_subset _ _))
    intro s
    induction s with
    | zero =>
      intro c' hb' hsupp
      have h0 : ∀ α ∈ D', c' α = 0 := by
        intro α hα
        have hnn := hb'.left α hα
        by_contra hne
        have hpos : 0 < c' α := lt_of_le_of_ne hnn (Ne.symm hne)
        have hmem : α ∈ D'.filter (fun α => 0 < c' α) := Finset.mem_filter.mpr ⟨hα, hpos⟩
        have hcard := Finset.card_pos.mpr ⟨α, hmem⟩
        omega
      have hsum0 : ∑ α ∈ D', c' α * posSub (C α).card 1 = 0 :=
        Finset.sum_eq_zero (fun α hα => by rw [h0 α hα, zero_mul])
      rw [hsum0]; nlinarith
    | succ s ih_s =>
      intro c' hb' hsupp
      by_cases htight : ∃ Ustar : Submodule F V, 1 ≤ Module.finrank F Ustar ∧
          Module.finrank F Ustar < d ∧
          ∑ α ∈ D', c' α * (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) =
            M * (Module.finrank F Ustar : ℝ)
      · exact bound_of_tight_subspace c' hb' htight
      let supp := D'.filter (fun α => 0 < c' α)
      by_cases hs1 : supp.card ≤ 1
      · by_cases hs0 : supp.card = 0
        · exact ih_s c' hb' (by change supp.card ≤ s; omega)
        · have hcard1 : supp.card = 1 := by omega
          obtain ⟨α0, hα0_eq⟩ := Finset.card_eq_one.mp hcard1
          have hα0_mem : α0 ∈ supp := by rw [hα0_eq]; exact Finset.mem_singleton_self α0
          have hα0_D' : α0 ∈ D' := (Finset.mem_filter.mp hα0_mem).left
          have hc'0 : ∀ α ∈ D', α ≠ α0 → c' α = 0 := by
            intro α hα hne
            have hnot : α ∉ supp := by rw [hα0_eq]; exact Finset.notMem_singleton.mpr hne
            simp only [supp, Finset.mem_filter, hα, true_and, not_lt] at hnot
            exact le_antisymm hnot (hb'.left α hα)
          have hU := hb'.right.right (K α0)
          rw [Finset.sum_eq_single α0] at hU
          · rw [inf_idem] at hU
            have hKpos : (0 : ℝ) < (Module.finrank F (K α0) : ℝ) := by
              have h1 := hD'_Kpos α0 hα0_D'
              exact_mod_cast (show 0 < Module.finrank F (K α0) by omega)
            have hc_le_M : c' α0 ≤ M := by nlinarith
            rw [Finset.sum_eq_single α0]
            · have hpos_le : posSub (C α0).card 1 ≤ (P.card : ℝ) - 1 := by
                have h1 := posSub_eq_sub_of_ge hP.card_pos
                simp only [Nat.cast_one] at h1
                rw [← h1]
                exact posSub_le_posSub (Finset.card_le_card (hCP α0 (hD'_sub hα0_D')))
              have hnn := posSub_nonneg (C α0).card 1
              nlinarith [hb'.left α0 hα0_D']
            · intro α hα hne; rw [hc'0 α hα hne, zero_mul]
            · intro h; exact absurd hα0_D' h
          · intro α hα hne; rw [hc'0 α hα hne, zero_mul]
          · intro h; exact absurd hα0_D' h
      · have hsupp2 : 1 < supp.card := by omega
        obtain ⟨α1, hα1, α2, hα2, hne12⟩ := Finset.one_lt_card.mp hsupp2
        have hα1_D' : α1 ∈ D' := (Finset.mem_filter.mp hα1).left
        have hα2_D' : α2 ∈ D' := (Finset.mem_filter.mp hα2).left
        have hc1_pos : 0 < c' α1 := (Finset.mem_filter.mp hα1).right
        have hc2_pos : 0 < c' α2 := (Finset.mem_filter.mp hα2).right
        let d1 : ℝ := (Module.finrank F (K α1) : ℝ)
        let d2 : ℝ := (Module.finrank F (K α2) : ℝ)
        have hd1_pos : 0 < d1 :=
          Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hD'_Kpos α1 hα1_D'))
        have hd2_pos : 0 < d2 :=
          Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hD'_Kpos α2 hα2_D'))
        let f : ι → ℝ := fun α => posSub (C α).card 1
        let sgn : ℝ := if 0 ≤ d2 * f α1 - d1 * f α2 then 1 else -1
        let δ : ι → ℝ := fun α =>
          if α = α1 then sgn * d2
          else if α = α2 then -(sgn * d1)
          else 0
        have hδ1 : δ α1 = sgn * d2 := by simp [δ]
        have hδ2 : δ α2 = -(sgn * d1) := by simp [δ, hne12.symm]
        have hδ_sum : ∀ g : ι → ℝ, ∑ α ∈ D', δ α * g α = δ α1 * g α1 + δ α2 * g α2 := by
          intro g
          rw [← Finset.sum_subset (s₁ := {α1, α2})
            (by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)]
          · exact Finset.sum_pair hne12
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [δ, hx.left, hx.right]
        have hδ_top : δ α1 * d1 + δ α2 * d2 = 0 := by rw [hδ1, hδ2]; ring
        have hδ_obj : 0 ≤ ∑ α ∈ D', δ α * f α := by
          rw [hδ_sum f, hδ1, hδ2]
          unfold sgn
          split_ifs with h <;> linarith
        let αneg : ι := if 0 ≤ d2 * f α1 - d1 * f α2 then α2 else α1
        have hαneg_D' : αneg ∈ D' := by unfold αneg; split_ifs <;> assumption
        have hcneg_pos : 0 < c' αneg := by unfold αneg; split_ifs <;> assumption
        have hδneg_lt : δ αneg < 0 := by
          by_cases hcond : 0 ≤ d2 * f α1 - d1 * f α2
          · simp only [αneg, δ, sgn, hcond, ↓reduceIte, hne12.symm]
            linarith
          · simp only [αneg, δ, sgn, hcond, ↓reduceIte]
            linarith
        have hδ_other_nn : ∀ α ∈ D', α ≠ αneg → 0 ≤ δ α := by
          intro α _ hne
          by_cases hcond : 0 ≤ d2 * f α1 - d1 * f α2
          · simp only [αneg, hcond, ↓reduceIte] at hne
            simp only [δ, sgn, hcond, ↓reduceIte, hne]
            split_ifs <;> linarith
          · simp only [αneg, hcond, ↓reduceIte] at hne
            simp only [δ, sgn, hcond, ↓reduceIte, hne]
            split_ifs <;> linarith
        -- Even over an infinite field, only finitely many dimension profiles can occur.
        -- Only constraints whose left side increases can stop the perturbation.
        let Profile := (D' → Fin (d + 1)) × Fin d
        let slope : Profile → ℝ := fun τ => ∑ α : D', δ α.val * ((τ.fst α : ℕ) : ℝ)
        let slack : Profile → ℝ := fun τ =>
          M * ((τ.snd : ℕ) : ℝ) - ∑ α : D', c' α.val * ((τ.fst α : ℕ) : ℝ)
        let Tset : Finset Profile := Finset.univ.filter (fun τ =>
          1 ≤ (τ.snd : ℕ) ∧
          (∃ U : Submodule F V, Module.finrank F U = (τ.snd : ℕ) ∧
            ∀ α : D', Module.finrank F (K α.val ⊓ U : Submodule F V) = (τ.fst α : ℕ)) ∧
          0 < slope τ)
        have hT_slack_pos : ∀ τ ∈ Tset, 0 < slack τ := by
          intro τ hτ
          obtain ⟨hτ1, ⟨U, hUdim, hUinf⟩, _⟩ := (Finset.mem_filter.mp hτ).right
          have hle := hb'.right.right U
          have hne_eq : ∑ α ∈ D', c' α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ) ≠
              M * (Module.finrank F U : ℝ) := by
            intro heq
            exact htight ⟨U, by omega, by omega, heq⟩
          have hsum_eq : ∑ α : D', c' α.val * ((τ.fst α : ℕ) : ℝ) =
              ∑ α ∈ D', c' α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ) := by
            rw [← Finset.sum_attach D']
            apply Finset.sum_congr rfl
            intro α _
            rw [hUinf α]
          unfold slack
          rw [hsum_eq, ← hUdim]
          exact sub_pos.mpr (lt_of_le_of_ne hle hne_eq)
        -- Stop at the earlier of a zero weight and a tight subspace constraint.
        let t0 : ℝ := c' αneg / (- δ αneg)
        have ht0_pos : 0 < t0 := div_pos hcneg_pos (neg_pos.mpr hδneg_lt)
        let Svals : Finset ℝ := insert t0 (Tset.image (fun τ => slack τ / slope τ))
        have hSvals_ne : Svals.Nonempty := Finset.insert_nonempty _ _
        let tstar := Svals.min' hSvals_ne
        have htstar_pos : 0 < tstar := by
          have hmem := Finset.min'_mem Svals hSvals_ne
          simp only [Svals, Finset.mem_insert, Finset.mem_image] at hmem
          rcases hmem with ht0_eq | ⟨τ, hτ, heq⟩
          · change 0 < Svals.min' hSvals_ne; rw [ht0_eq]; exact ht0_pos
          · change 0 < Svals.min' hSvals_ne; rw [← heq]
            exact div_pos (hT_slack_pos τ hτ) (Finset.mem_filter.mp hτ).right.right.right
        have htstar_le_t0 : tstar ≤ t0 :=
          Finset.min'_le Svals t0 (Finset.mem_insert_self _ _)
        have htstar_le_T : ∀ τ ∈ Tset, tstar ≤ slack τ / slope τ := fun τ hτ =>
          Finset.min'_le Svals _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hτ))
        let c'' : ι → ℝ := fun α => c' α + tstar * δ α
        have hc''_sum : ∀ g : ι → ℝ,
            ∑ α ∈ D', c'' α * g α = (∑ α ∈ D', c' α * g α) + tstar * ∑ α ∈ D', δ α * g α := by
          intro g
          simp only [c'', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        have hc''_nn : ∀ α ∈ D', 0 ≤ c'' α := by
          intro α hα
          by_cases hαeq : α = αneg
          · rw [hαeq]
            have h1 : tstar * (- δ αneg) ≤ c' αneg :=
              (le_div_iff₀ (neg_pos.mpr hδneg_lt)).mp htstar_le_t0
            simp only [c'']; linarith
          · have h1 := hδ_other_nn α hα hαeq
            have h2 := hb'.left α hα
            simp only [c'']; nlinarith
        have hhb'' : IsHereditarilyBounded D' K c'' M := by
          refine ⟨hc''_nn, hM_nn, fun U => ?_⟩
          rw [hc''_sum (fun α => (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ))]
          by_cases hU0 : Module.finrank F U = 0
          · have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hU0
            subst hbot
            have hinf0 : ∀ α, Module.finrank F (K α ⊓ ⊥ : Submodule F V) = 0 := fun α => by
              rw [inf_bot_eq, finrank_bot]
            simp [hinf0]
          · by_cases hUd : Module.finrank F U = d
            · have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hdim, hUd])
              subst htop
              have hδsum0 :
                  ∑ α ∈ D', δ α * (Module.finrank F (K α ⊓ ⊤ : Submodule F V) : ℝ) = 0 := by
                rw [hδ_sum]
                have h1 : (K α1 ⊓ ⊤ : Submodule F V) = K α1 := inf_top_eq _
                have h2 : (K α2 ⊓ ⊤ : Submodule F V) = K α2 := inf_top_eq _
                rw [h1, h2]
                exact hδ_top
              rw [hδsum0, mul_zero, add_zero]
              exact hb'.right.right ⊤
            · have hU_lt : Module.finrank F U < d := by
                have hle := Submodule.finrank_le U; omega
              by_cases hsl :
                  ∑ α ∈ D', δ α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ) ≤ 0
              · have h1 := hb'.right.right U
                nlinarith
              · push Not at hsl
                let τU : Profile :=
                  (fun α : D' => ⟨Module.finrank F (K α.val ⊓ U : Submodule F V), by
                    have := Submodule.finrank_le (K α.val ⊓ U); omega⟩,
                   ⟨Module.finrank F U, hU_lt⟩)
                have hτU_slope : slope τU =
                    ∑ α ∈ D', δ α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ) := by
                  change ∑ α : D', δ α.val * (Module.finrank F (K α.val ⊓ U : Submodule F V) : ℝ) =
                    _
                  exact Finset.sum_attach D'
                    (fun α => δ α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ))
                have hτU_slack : slack τU =
                    M * (Module.finrank F U : ℝ) -
                    ∑ α ∈ D', c' α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ) := by
                  change M * (Module.finrank F U : ℝ) -
                    ∑ α : D', c' α.val * (Module.finrank F (K α.val ⊓ U : Submodule F V) : ℝ) = _
                  congr 1
                  exact Finset.sum_attach D'
                    (fun α => c' α * (Module.finrank F (K α ⊓ U : Submodule F V) : ℝ))
                have hτU_mem : τU ∈ Tset := by
                  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
                  refine ⟨by change 1 ≤ Module.finrank F U; omega, ⟨U, rfl, fun _ => rfl⟩, ?_⟩
                  rw [hτU_slope]; exact hsl
                have hle := htstar_le_T τU hτU_mem
                have hmul := (le_div_iff₀ (by rw [hτU_slope]; exact hsl)).mp hle
                rw [hτU_slope, hτU_slack] at hmul
                linarith
        have hobj_le : ∑ α ∈ D', c' α * f α ≤ ∑ α ∈ D', c'' α * f α := by rw [hc''_sum f]; nlinarith
        have hbound_c'' : ∑ α ∈ D', c'' α * f α ≤ ((P.card : ℝ) - 1) * M := by
          have hmem := Finset.min'_mem Svals hSvals_ne
          simp only [Svals, Finset.mem_insert, Finset.mem_image] at hmem
          rcases hmem with ht0_eq | ⟨τ, hτ, hτ_eq⟩
          · have hc''_neg0 : c'' αneg = 0 := by
              have htstar_eq : tstar = t0 := ht0_eq
              have hne : δ αneg ≠ 0 := ne_of_lt hδneg_lt
              simp only [c'', htstar_eq, t0]; field_simp [hne]; ring
            have hsub_supp : D'.filter (fun α => 0 < c'' α) ⊆ supp.erase αneg := by
              intro α hα
              simp only [Finset.mem_filter] at hα
              rw [Finset.mem_erase]
              refine ⟨fun heq => by subst heq; linarith, ?_⟩
              simp only [supp, Finset.mem_filter]
              refine ⟨hα.left, ?_⟩
              by_contra hle0
              push Not at hle0
              have hc'0 : c' α = 0 := le_antisymm hle0 (hb'.left α hα.left)
              have hδ0 : δ α = 0 := by
                have hne1 : α ≠ α1 := by intro h; subst h; linarith
                have hne2 : α ≠ α2 := by intro h; subst h; linarith
                simp [δ, hne1, hne2]
              simp only [c'', hc'0, hδ0, mul_zero, add_zero] at hα
              linarith
            have hcard_le : (D'.filter (fun α => 0 < c'' α)).card ≤ s := by
              have h1 := Finset.card_le_card hsub_supp
              have hmem_neg : αneg ∈ supp := by unfold αneg; split_ifs <;> assumption
              have h2 := Finset.card_erase_of_mem hmem_neg
              have hsupp_le : supp.card ≤ s + 1 := hsupp
              omega
            exact ih_s c'' hhb'' hcard_le
          · obtain ⟨hτ1, ⟨Ustar, hUdim, hUinf⟩, hτ_sl⟩ := (Finset.mem_filter.mp hτ).right
            apply bound_of_tight_subspace c'' hhb''
            refine ⟨Ustar, by omega, by omega, ?_⟩
            have htstar_eq : tstar = slack τ / slope τ := hτ_eq.symm
            rw [hc''_sum (fun α => (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ)), htstar_eq]
            have hsum_sl :
                ∑ α ∈ D', δ α * (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) = slope τ := by
              rw [← Finset.sum_attach D']; simp [slope, hUinf]
            have hsum_c' : ∑ α ∈ D', c' α * (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) =
                M * (Module.finrank F Ustar : ℝ) - slack τ := by
              have : slack τ = M * (Module.finrank F Ustar : ℝ) -
                  ∑ α ∈ D', c' α * (Module.finrank F (K α ⊓ Ustar : Submodule F V) : ℝ) := by
                unfold slack; rw [← hUdim, ← Finset.sum_attach D']; simp [hUinf]
              linarith
            rw [hsum_sl, hsum_c', div_mul_cancel₀ _ (ne_of_gt hτ_sl)]; ring
        exact hobj_le.trans hbound_c''

/-- Theorem 6: Weighted all-field polymatroid subspace-agreement theorem. -/
theorem polymatroid_subspace_agreement {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    (D : Finset ι) (K : ι → Submodule F V) (c : ι → ℝ) (M : ℝ)
    (hb : IsHereditarilyBounded D K c M) (P : Finset V) (hP : P.Nonempty)
    (C : ι → Finset V) (hCP : ∀ α ∈ D, C α ⊆ P)
    (hcos : ∀ α ∈ D, ∃ x : V, ∀ y ∈ C α, y - x ∈ K α) :
    ∑ α ∈ D, c α * posSub (C α).card 1 ≤ ((P.card : ℝ) - 1) * M :=
  polymatroid_subspace_agreement_aux (Module.finrank F V) rfl D K c M hb P hP C hCP hcos

/-- Theorem 7: Exact tightness witness for Theorem 6 for every `d ≥ 1`, `L ≥ 1`, `M ≥ 0`. -/
theorem polymatroid_subspace_agreement_tight {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V]
    (hdim : 1 ≤ Module.finrank F V) {L : ℕ} (hL : 1 ≤ L)
    (hF : Infinite F ∨ L ≤ Nat.card F) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (P : Finset V) (K : Unit → Submodule F V) (c : Unit → ℝ) (C : Unit → Finset V),
      P.card = L ∧ IsHereditarilyBounded Finset.univ K c M ∧ C () ⊆ P ∧
      (∃ x : V, ∀ y ∈ C (), y - x ∈ K ()) ∧
      c () * posSub (C ()).card 1 = ((L : ℝ) - 1) * M := by
  classical
  obtain ⟨S, hS_card⟩ : ∃ S : Finset F, S.card = L := by
    rcases hF with hinf | hle
    · exact Infinite.exists_subset_card_eq F L
    · have : Finite F := Nat.finite_of_card_ne_zero (by omega)
      let := Fintype.ofFinite F
      have hcard : L ≤ (Finset.univ : Finset F).card := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact hle
      obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨S, hSc⟩
  obtain ⟨v0, hv0_ne⟩ : ∃ v0 : V, v0 ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : (⊤ : Submodule F V) = ⊥ := (Submodule.eq_bot_iff ⊤).mpr (fun x _ => h x)
    have h0 : Module.finrank F V = 0 := by
      rw [← finrank_top (R := F) (M := V), hbot, finrank_bot]
    omega
  let P : Finset V := S.image (fun a : F => a • v0)
  have hP_card : P.card = L := by
    rw [Finset.card_image_of_injective S (fun a b h => smul_left_injective F hv0_ne h), hS_card]
  refine ⟨P, fun _ => ⊤, fun _ => M, fun _ => P, hP_card, ?_, Finset.Subset.rfl,
    ⟨0, fun _ _ => trivial⟩, ?_⟩
  · refine ⟨fun _ _ => hM, hM, fun U => ?_⟩
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    rw [top_inf_eq]
  · rw [hP_card, posSub_eq_sub_of_ge hL]; simp [mul_comm]

end Cslib.Code.FoldedRSProximityGaps
