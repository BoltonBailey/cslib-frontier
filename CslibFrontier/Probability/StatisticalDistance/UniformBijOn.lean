/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Uniform

/-!
# Statistical closeness under pushforwards agreeing on a good-event injection

If `f, g : T → γ` satisfy `g (φ t) = f t` on a good event `Good₁` where `φ` is injective on
`{t | Good₁ t}`, then the pushforwards of `PMF.uniformOfFintype T` along `f` and `g` are within
statistical distance (`CloseTo`) equal to the uniform probability of `¬ Good₁`.

## Main results

* `Cslib.Probability.closeTo_map_uniform_of_bijOn_good`: `CloseTo` bound for mapped uniform
  distributions agreeing via a partial injection on a good subset.
-/

public section

namespace Cslib.Probability

open scoped ENNReal

/-- Two pushforwards `(PMF.uniformOfFintype T).map f` and `(PMF.uniformOfFintype T).map g` are
within statistical distance `μ.toOuterMeasure {t | ¬ Good₁ t}` whenever `φ : T → T` is injective
on `{t | Good₁ t}` and `g (φ t) = f t` on `Good₁`. -/
theorem closeTo_map_uniform_of_bijOn_good {T γ : Type} [Fintype T] [Nonempty T]
    (Good₁ : T → Prop) (φ : T → T) (f g : T → γ)
    (hφ : Set.InjOn φ {t | Good₁ t}) (hfg : ∀ t, Good₁ t → g (φ t) = f t) :
    CloseTo ((PMF.uniformOfFintype T).map f) ((PMF.uniformOfFintype T).map g)
      ((PMF.uniformOfFintype T).toOuterMeasure {t | ¬ Good₁ t}) := fun E => by
  classical
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine (MeasureTheory.measure_mono
    (t := (f ⁻¹' E ∩ {t | Good₁ t}) ∪ {t | ¬ Good₁ t})
    fun t ht => (em (Good₁ t)).imp (fun hg => ⟨ht, hg⟩) id).trans
    ((MeasureTheory.measure_union_le _ _).trans ?_)
  refine add_le_add ?_ le_rfl
  rw [PMF.toOuterMeasure_uniformOfFintype, PMF.toOuterMeasure_uniformOfFintype]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le
  exact Finset.card_le_card_of_injOn φ
    (fun t ht => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq] at ht ⊢
      rw [hfg t ht.2]
      exact ht.1)
    (hφ.mono fun t ht => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_inter_iff] at ht
      exact ht.2)

end Cslib.Probability
