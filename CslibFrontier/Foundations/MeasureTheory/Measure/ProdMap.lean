/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Measure/Prod.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Pushforward and Giry-bind identities for product measures

## Main results

* `MeasureTheory.Measure.map_map_prod_left` and `MeasureTheory.Measure.map_map_prod_right`:
  absorb a pushforward on either factor of a product measure into a post-composition.
* `MeasureTheory.Measure.map_prod_eq_bind`: rewrite `(μ.prod ν).map f` as a Giry bind over `μ`.
* `Cslib.ForMathlib.MeasureTheory.prod_bind_map`: commute `Measure.map F` into a Giry bind over a
  right factor `ν.bind κ`.
* `MeasureTheory.Measure.map_prod_eq_of_ae`: a pushforward of `μ.prod ν` equals `τ` whenever
  almost every fiber pushforward along `ν` equals `τ`.
* `Cslib.ForMathlib.MeasureTheory.map_proj_injective_pi`: projecting a product probability measure
  along an injective index map `idx : Fin n → Fin m₀` recovers the `Fin n`-indexed product.
-/

public section

namespace MeasureTheory.Measure

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ]

/-- Absorb a pushforward on the left factor of a product measure into the outer map. -/
theorem map_map_prod_left (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α → γ} (hf : Measurable f) {g : γ × β → δ} (hg : Measurable g) :
    ((μ.map f).prod ν).map g = (μ.prod ν).map fun x => g (f x.1, x.2) := by
  have h : (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
    rw [← Measure.map_prod_map μ ν hf measurable_id, Measure.map_id]
  rw [h, Measure.map_map hg (hf.prodMap measurable_id)]
  rfl

/-- Absorb a pushforward on the right factor of a product measure into the outer map. -/
theorem map_map_prod_right (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : β → γ} (hf : Measurable f) {g : α × γ → δ} (hg : Measurable g) :
    (μ.prod (ν.map f)).map g = (μ.prod ν).map fun x => g (x.1, f x.2) := by
  have h : μ.prod (ν.map f) = (μ.prod ν).map (Prod.map id f) := by
    rw [← Measure.map_prod_map μ ν measurable_id hf, Measure.map_id]
  rw [h, Measure.map_map hg (measurable_id.prodMap hf)]
  rfl

/-- Express a pushforward of a product measure as a Giry bind over the first factor. -/
theorem map_prod_eq_bind (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α × β → γ} (hf : Measurable f) :
    (μ.prod ν).map f = μ.bind fun a => ν.map fun b => f (a, b) := by
  rw [Measure.prod_eq_of_sfinite μ ν,
    Measure.map_bind Measurable.map_prodMk_left.aemeasurable hf.aemeasurable]
  exact Measure.bind_congr_right (.of_forall fun a => Measure.map_map hf measurable_prodMk_left)

/-- If pushing `μ` forward along almost every section `f (·, y)` gives `τ`, then pushing `μ.prod ν`
forward along `f` gives `τ`. -/
theorem map_prod_eq_of_ae (μ : Measure α) [SFinite μ] (ν : Measure β) [IsProbabilityMeasure ν]
    {f : α × β → γ} (hf : Measurable f) {τ : Measure γ}
    (h : ∀ᵐ y ∂ν, μ.map (fun x => f (x, y)) = τ) : (μ.prod ν).map f = τ := by
  rw [← Measure.prod_swap, Measure.map_map hf measurable_swap,
    Measure.map_prod_eq_bind ν μ (hf.comp measurable_swap)]
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [Measure.bind_congr_right h, Measure.bind_const, measure_univ, one_smul]

end MeasureTheory.Measure

open MeasureTheory ProbabilityTheory

namespace Cslib.ForMathlib.MeasureTheory

/-- Commutes `Measure.map F` into a `bind` over a Markov kernel on the right factor. -/
theorem prod_bind_map {α β δ γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β)
    [SFinite ν] (κ : β → Measure δ) (hmκ : Measurable κ)
    [∀ x, IsProbabilityMeasure (κ x)] (F : α × δ → γ) (hmF : Measurable F) :
    (μ.prod (ν.bind κ)).map F = (μ.prod ν).bind fun p => (κ p.2).map fun y => F (p.1, y) := by
  let κ0 : Kernel β δ := ⟨κ, hmκ⟩
  have _ : IsMarkovKernel κ0 := ⟨fun _ => inferInstance⟩
  have _ : SFinite (ν.bind κ) := inferInstanceAs (SFinite (κ0 ∘ₘ ν))
  let κ' : Kernel (α × β) δ := ⟨fun p => κ p.2, hmκ.comp measurable_snd⟩
  have hm_bind : Measurable fun p : α × β => (κ p.2).map fun y => F (p.1, y) := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have hpre : MeasurableSet {q : (α × β) × δ | F (q.1.1, q.2) ∈ S} :=
      (hmF.comp (measurable_fst.fst.prodMk measurable_snd)) hS
    have heq : (fun p : α × β => ((κ p.2).map fun y => F (p.1, y)) S) =
        fun p => κ' p (Prod.mk p ⁻¹' {q | F (q.1.1, q.2) ∈ S}) := funext fun _ =>
      Measure.map_apply (hmF.comp (measurable_const.prodMk measurable_id)) hS
    rw [heq]
    exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ') hpre fun _ => inferInstance
  ext S hS
  rw [Measure.map_apply hmF hS, Measure.prod_apply (hmF hS),
    Measure.bind_apply hS hm_bind.aemeasurable,
    lintegral_prod (fun p : α × β => ((κ p.2).map fun y => F (p.1, y)) S)
      ((Measure.measurable_coe hS).comp hm_bind).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [Measure.bind_apply ((hmF hS).preimage measurable_prodMk_left) hmκ.aemeasurable]
  exact lintegral_congr fun _ =>
    (Measure.map_apply (hmF.comp (measurable_const.prodMk measurable_id)) hS).symm

/-- Projecting an `m₀`-fold product probability measure along an injective index map
`idx : Fin n → Fin m₀` produces the `n`-fold product measure. -/
theorem map_proj_injective_pi {m₀ n : ℕ} {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν]
    {idx : Fin n → Fin m₀} (hidx : Function.Injective idx) :
    (Measure.pi fun _ : Fin m₀ ↦ ν).map (fun f : Fin m₀ → β ↦ fun i : Fin n ↦ f (idx i)) =
      Measure.pi fun _ : Fin n ↦ ν := by
  classical
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (idx i))
    (MeasurableSet.univ_pi hs)]
  let t : Fin m₀ → Set β := Function.extend idx s fun _ ↦ Set.univ
  have hpre : (fun f : Fin m₀ → β ↦ fun i : Fin n ↦ f (idx i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    refine ⟨fun hf k ↦ ?_, fun hf i ↦ by simpa [hidx.extend_apply] using hf (idx i)⟩
    by_cases hk : ∃ i, idx i = k
    · obtain ⟨i, rfl⟩ := hk
      simpa [hidx.extend_apply] using hf i
    · simp [Function.extend_apply' _ _ _ hk]
  rw [hpre, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image idx)) fun k _ hk ↦ ?_,
    Finset.prod_image fun _ _ _ _ h ↦ hidx h]
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [t, hidx.extend_apply]
  · have hnot : ¬ ∃ i, idx i = k := fun ⟨i, hi⟩ ↦
      hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    simp [t, Function.extend_apply' _ _ _ hnot]

end Cslib.ForMathlib.MeasureTheory
