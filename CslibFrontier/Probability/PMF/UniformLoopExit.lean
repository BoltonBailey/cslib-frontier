/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.LoopExit
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformSubset

/-!
# Uniform Rejection-Sampling Loop Exit Law

This module proves `Cslib.Probability.PMF.loopExit_map_eq_uniformOfFinset`: when a loop over an
arbitrary state type `β` with guard `cond : β → Prop` repeatedly resamples a projection `f : β → α`
uniformly over a finite type `α` and exits iff `f y ∈ E` for a nonempty target subset
`E : Finset α`, the exit state distribution `Cslib.Probability.PMF.loopExit cond μ_body x` mapped
under `f` is the exact conditional uniform distribution `PMF.uniformOfFinset E`.

## Main results

* `Cslib.Probability.PMF.loopExit_map_eq_uniformOfFinset`: exact conditional-uniform exit law
  under `f` for a uniform rejection-sampling loop.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- If each active iteration of a loop with guard `cond : β → Prop` samples `f y` uniformly from a
finite type `α` and exits iff `f y ∈ E` for a nonempty target subset `E : Finset α`, then the loop
exit distribution `Cslib.Probability.PMF.loopExit cond μ_body x` mapped under `f` equals
`PMF.uniformOfFinset E hE`. -/
theorem loopExit_map_eq_uniformOfFinset {β α : Type*} [Fintype α]
    [Nonempty α] {cond : β → Prop} {I Q : β → Prop} {μ_body : β → PMF β}
    {f : β → α} {E : Finset α} (hE : E.Nonempty)
    (hinv : ∀ z, I z → cond z →
      ∀ y ∈ (μ_body z).support, LoopStateInv cond I Q y ∧ (¬cond y ↔ f y ∈ E))
    (hlaw : ∀ z, I z → cond z → (μ_body z).map f = PMF.uniformOfFintype α)
    {x : β} (hIx : I x) (hcx : cond x) :
    (loopExit cond μ_body x).map f = PMF.uniformOfFinset E hE := by
  classical
  set q := PMF.uniformOfFinset E hE
  have ⟨e, he⟩ := hE
  have hp_pos : (0 : ℝ≥0∞) < (Fintype.card α : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hp_exit : ∀ z, I z → cond z →
      (Fintype.card α : ℝ≥0∞)⁻¹ ≤ (μ_body z).toOuterMeasure {y | ¬cond y} := fun z hIz hcz => by
    simpa only [hlaw z hIz hcz, PMF.uniformOfFintype_apply] using
      map_apply_le_toOuterMeasure (μ_body z) f e fun y hy hfe =>
        (hinv z hIz hcz y hy).2.mpr (hfe ▸ he)
  refine eq_of_le fun θ => ?_
  let H_loop (y : β) : ℝ≥0∞ := if cond y then q θ else PMF.pure (f y) θ
  have hstep (z : β) (hIz : I z) (hcz : cond z) : (∑' y, μ_body z y * H_loop y) ≤ H_loop z := by
    have hcongr : (∑' y, μ_body z y * H_loop y) =
        ((μ_body z).bind ((fun a => if a ∈ E then PMF.pure a else q) ∘ f)) θ := by
      rw [PMF.bind_apply]
      refine tsum_mul_congr_support (μ_body z) fun y hy => ?_
      have hiff := (hinv z hIz hcz y hy).2
      by_cases hcy : cond y <;> simp [H_loop, hcy, ← hiff]
    have hrehash := congrArg (fun ν : PMF α => ν θ)
      (unifOn_rehash_eq (Finset.subset_univ E) Finset.univ_nonempty hE)
    rw [hcongr, ← PMF.bind_map (f := f), hlaw z hIz hcz]
    simpa only [H_loop, hcz, ↓reduceIte, PMF.uniformOfFintype] using hrehash.le
  simpa only [H_loop, hcx, ↓reduceIte, PMF.map_apply, PMF.pure_apply, mul_ite, mul_one,
    mul_zero] using tsum_loopExit_mul_le (cond := cond) (H_loop := H_loop)
      (H_exit := fun y => PMF.pure (f y) θ) hp_pos (fun z hIz hcz y hy => (hinv z hIz hcz y hy).1)
      hp_exit hstep (fun z hcz _ => by simp [H_loop, hcz]) (Or.inl ⟨hcx, hIx⟩)

end Cslib.Probability.PMF
