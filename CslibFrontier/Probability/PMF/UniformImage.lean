/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform

/-!
# Images of finite uniform distributions

Pushforwards of finite uniform laws: injective images of `PMF.uniformOfFinset` remain uniform on
the image (`map_uniformOfFinset_of_injOn`), and a deterministic map pushing
`PMF.uniformOfFintype α` to `PMF.uniformOfFintype β` exists if and only if
`Fintype.card β ∣ Fintype.card α` (`exists_map_uniformOfFintype_eq_iff`).

## Main results

* `Cslib.Probability.PMF.map_uniformOfFinset_of_injOn`: injective pushforwards preserve flat
  `uniformOfFinset` laws.
* `Cslib.Probability.PMF.exists_map_uniformOfFintype_eq_iff`: exact divisibility criterion for
  pushing one finite uniform distribution to another.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

section

variable {α β : Type*}

/-- The image of a flat law is flat when the map is injective on its support. -/
theorem map_uniformOfFinset_of_injOn [DecidableEq β] (s : Finset α) (hs : s.Nonempty)
    {f : α → β} (hf : Set.InjOn f (s : Set α)) :
    (PMF.uniformOfFinset s hs).map f = PMF.uniformOfFinset (s.image f) (hs.image f) := by
  ext b
  rw [PMF.uniformOfFinset_apply, Finset.card_image_of_injOn hf]
  by_cases hb : b ∈ s.image f
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    rw [ite_eq_left hb, map_apply_eq_of_unique _ rfl, PMF.uniformOfFinset_apply, ite_eq_left ha]
    exact fun a' ha' h => hf ((PMF.mem_support_uniformOfFinset_iff _ _).mp ha') ha h
  · rw [ite_eq_right hb]
    exact map_apply_eq_zero_of_forall_ne _ fun a ha h =>
      hb (Finset.mem_image.mpr ⟨a, (PMF.mem_support_uniformOfFinset_iff _ _).mp ha, h⟩)

end

/-- A deterministic map `f : α → β` pushing `PMF.uniformOfFintype α` to
`PMF.uniformOfFintype β` exists if and only if `Fintype.card β ∣ Fintype.card α`. -/
theorem exists_map_uniformOfFintype_eq_iff (α β : Type*) [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (∃ f : α → β, (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β) ↔
      Fintype.card β ∣ Fintype.card α := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨y⟩ := ‹Nonempty β›
    have hy := congrArg (fun p : PMF β => p y) hf
    rw [uniformOfFintype_map_apply, PMF.uniformOfFintype_apply] at hy
    have hαne : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hαtop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hβne : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hβtop : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul : (Nat.card {a : α // f a = y} : ℝ≥0∞) * Fintype.card β = Fintype.card α := by
      calc (Nat.card {a : α // f a = y} : ℝ≥0∞) * Fintype.card β
          = ((Nat.card {a : α // f a = y} : ℝ≥0∞) / Fintype.card α) *
              Fintype.card α * Fintype.card β := by rw [ENNReal.div_mul_cancel hαne hαtop]
        _ = (Fintype.card β : ℝ≥0∞)⁻¹ * Fintype.card α * Fintype.card β := by rw [hy]
        _ = ((Fintype.card β : ℝ≥0∞)⁻¹ * Fintype.card β) * Fintype.card α := by
              rw [mul_right_comm]
        _ = Fintype.card α := by rw [ENNReal.inv_mul_cancel hβne hβtop, one_mul]
    exact ⟨Nat.card {a : α // f a = y}, by
      have hnat : Nat.card {a : α // f a = y} * Fintype.card β = Fintype.card α := by
        exact_mod_cast hmul
      exact hnat.symm.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨q, hq⟩
    have hqpos : 0 < q := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hq
      exact Fintype.card_ne_zero hq
    have : Nonempty (Fin q) := ⟨⟨0, hqpos⟩⟩
    let e : α ≃ β × Fin q := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, hq])
    refine ⟨Prod.fst ∘ e, ?_⟩
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv e, uniformOfFintype_prod_map_fst]

end Cslib.Probability.PMF
