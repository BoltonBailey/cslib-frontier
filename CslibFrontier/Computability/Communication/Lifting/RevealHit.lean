/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.TagEnergy
public import CslibFrontier.Computability.Communication.Lifting.TagStep
import CslibFrontier.Computability.Communication.Lifting.TagProduct
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# From a conditional fourth moment to a hitting lemma

A reveal and auxiliary randomness generate a uniform row. If resampling one reveal
averages its entire block, the fourth moment estimate can be applied to the block's
centered part. The product inequality then gives a row and a compatible probe.
-/

public section

namespace Cslib.Communication.Lifting

open Finset BitString
open scoped BigOperators

/-- A conditional sampler whose fourth moment is controlled by discounted Fourier
energy hits the supports of both tests whenever the squared influences are small. -/
theorem exists_reveal_hit {α ι Ω : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] [Fintype Ω] [Nonempty Ω] (π : α → ι) (θ : ℝ)
    (fill : (ι → Reveal) → Ω → α → Bool)
    (f : (α → Bool) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hg : ∀ y, g y ∈ Set.Icc 0 1)
    (hmean : (𝔼 u, 𝔼 w, f (fill u w)) = 𝔼 x, f x)
    (hupdate : ∀ u i, (𝔼 r, 𝔼 w, f (fill (Function.update u i r) w)) =
      𝔼 w, 𝔼 z, f (({p | π p ≠ i} : Finset α).piecewise (fill u w) z))
    (hfourth : ∀ F : (α → Bool) → ℝ, (𝔼 u, (𝔼 w, F (fill u w)) ^ 4) ≤
      (∑ S, θ ^ S.card * fourierCoeff F S ^ 2) ^ 2)
    (h : (2 : ℝ) ^ 256 * ∑ i, blockInf π θ f i ^ 2 < (𝔼 x, f x) ^ 4 * (𝔼 y, g y) ^ 4) :
    ∃ (u : ι → Reveal) (b : ι → Bool) (w : Ω),
      0 < f (fill u w) ∧ 0 < g (fun i => ⟨b i, u i (b i)⟩) := by
  let m (u : ι → Reveal) := 𝔼 w, f (fill u w)
  have hm (u) : m u ∈ Set.Icc 0 1 := ForMathlib.Fintype.expect_mem_Icc fun w => hf (fill u w)
  have hc (i : ι) : (𝔼 u, (m u - 𝔼 r, m (Function.update u i r)) ^ 4) ≤
      blockInf π θ f i ^ 2 := by
    simp only [m, hupdate, ← expect_sub_distrib]
    rw [blockInf_eq_centered_energy]
    exact hfourth (fun x => f x - 𝔼 z, f (({p | π p ≠ i} : Finset α).piecewise x z))
  have hm' : (𝔼 u, m u) = 𝔼 x, f x := hmean
  obtain ⟨u, b, hu, hb⟩ := exists_tag_product_pos m g hm hg hc (by rwa [hm'])
  unfold m at hu
  obtain ⟨w, _, hw⟩ := exists_lt_of_lt_expect univ_nonempty hu
  exact ⟨u, b, w, hw, hb⟩

end Cslib.Communication.Lifting
