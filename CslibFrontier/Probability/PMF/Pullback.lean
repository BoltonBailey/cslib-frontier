/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Conditioning.Observation
import CslibFrontier.Tactic.SuppCases

/-!
# Discrete PMF fiber-product pullback

Constructs the conditional-product coupling `Cslib.Probability.PMF.pmfPullback μ₁ μ₂ f g` of two
discrete probability mass functions `μ₁ : PMF α` and `μ₂ : PMF γ` along maps `f : α → β` and
`g : γ → β` by delegating fiber conditioning to `Cslib.Probability.PMF.conditionalSnd`. Whenever
the pushforwards `μ₂.map g` and `μ₁.map f` agree, the coupling recovers `μ₁` and `μ₂` as its
marginals and is supported exclusively on matching fibers `f p.1 = g p.2`.

## Main definitions

* `Cslib.Probability.PMF.pmfPullback`: discrete fiber-product coupling obtained by sampling `c`
  from `μ₂` and drawing `a` from `μ₁` conditioned on `f a = g c`.

## Main results

* `Cslib.Probability.PMF.pmfPullback_map_fst`: first marginal equals `μ₁` when
  `μ₂.map g = μ₁.map f`.
* `Cslib.Probability.PMF.pmfPullback_map_snd`: second marginal equals `μ₂`.
* `Cslib.Probability.PMF.pmfPullback_support`: every supported pair lies in
  `μ₁.support × μ₂.support` with `f p.1 = g p.2`.
* `Cslib.Probability.PMF.glue_couplings`: glues two couplings `μ₁₂` and `μ₂₃` with matching middle
  marginal into a coupling of their outer marginals.
-/

public section

namespace Cslib.Probability.PMF

universe u v z

/-- Couple discrete distributions `μ₁ : PMF α` and `μ₂ : PMF γ` by sampling `c ← μ₂` and then
drawing `a` from `μ₁` conditioned on the fiber `f a = g c` via `conditionalSnd` (defaulting to `μ₁`
on zero-mass fibers). -/
noncomputable def pmfPullback {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) : PMF (α × γ) :=
  μ₂.bind fun c => (conditionalSnd (μ₁.map fun a => (f a, a)) (g c)).map (·, c)

/-- The first marginal of `pmfPullback` is `μ₁` whenever `μ₂.map g = μ₁.map f`. -/
theorem pmfPullback_map_fst {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) (h : μ₂.map g = μ₁.map f) :
    (pmfPullback μ₁ μ₂ f g).map Prod.fst = μ₁ := by
  let joint := μ₁.map fun a => (f a, a)
  have hrec := congrArg (fun p => p.map Prod.snd) (bind_conditionalSnd joint)
  rw [map_fst_map_prodMk, ← h, PMF.bind_map, PMF.map_bind] at hrec
  simpa only [pmfPullback, joint, PMF.map_bind, PMF.map_comp, Function.comp_def,
    show (fun x : α => x) = id from rfl, PMF.map_id] using hrec

/-- The second marginal of `pmfPullback` is `μ₂`. -/
theorem pmfPullback_map_snd {α : Type u} {β : Type v} {γ : Type z} (μ₁ : PMF α) (μ₂ : PMF γ)
    (f : α → β) (g : γ → β) :
    (pmfPullback μ₁ μ₂ f g).map Prod.snd = μ₂ := by
  simp only [pmfPullback, PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact (congrArg (μ₂.bind ·) (funext fun c => PMF.map_const _ c)).trans (PMF.bind_pure μ₂)

/-- Every pair in the support of `pmfPullback` lies in `μ₁.support × μ₂.support` with
`f p.1 = g p.2` whenever `μ₂.map g = μ₁.map f`. -/
theorem pmfPullback_support {α : Type u} {β : Type v} {γ : Type z} {μ₁ : PMF α} {μ₂ : PMF γ}
    {f : α → β} {g : γ → β} (h : μ₂.map g = μ₁.map f) {p : α × γ}
    (hp : p ∈ (pmfPullback μ₁ μ₂ f g).support) :
    p.1 ∈ μ₁.support ∧ p.2 ∈ μ₂.support ∧ f p.1 = g p.2 := by
  supp_cases hp [pmfPullback] with ⟨c, hc, a, ha, rfl⟩
  have hgc : (μ₁.map f) (g c) ≠ 0 :=
    h ▸ (PMF.mem_support_iff ..).mp ((PMF.mem_support_map_iff ..).mpr ⟨c, hc, rfl⟩)
  obtain ⟨ha₁, hfg⟩ := (mem_support_conditionalSnd_map_iff μ₁ f hgc a).mp ha
  exact ⟨ha₁, hc, hfg⟩

/-- Glue two discrete couplings `μ₁₂` and `μ₂₃` with a matching middle marginal along
`pmfPullback`. -/
theorem glue_couplings {α : Type u} {β : Type v} {γ : Type z}
    (μ₁₂ : PMF (α × β)) (μ₂₃ : PMF (β × γ))
    (hmid : μ₂₃.map Prod.fst = μ₁₂.map Prod.snd) :
    ∃ μ₁₃ : PMF (α × γ),
      (∀ p ∈ μ₁₃.support, ∃ b, (p.1, b) ∈ μ₁₂.support ∧ (b, p.2) ∈ μ₂₃.support) ∧
      μ₁₃.map Prod.fst = μ₁₂.map Prod.fst ∧
      μ₁₃.map Prod.snd = μ₂₃.map Prod.snd := by
  let μ₁₃ := (pmfPullback μ₁₂ μ₂₃ Prod.snd Prod.fst).map fun ((a, _), (_, c)) => (a, c)
  refine ⟨μ₁₃, fun p hp => ?_, ?_, ?_⟩
  · supp_cases hp [μ₁₃] with ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, hab, rfl⟩
    obtain ⟨ha, hb, heq⟩ := pmfPullback_support hmid hab
    dsimp only at heq
    subst heq
    exact ⟨a₂, ha, hb⟩
  · have hf := congrArg (PMF.map Prod.fst) (pmfPullback_map_fst μ₁₂ μ₂₃ Prod.snd Prod.fst hmid)
    simpa only [μ₁₃, PMF.map_comp, Function.comp_def] using hf
  · have hs := congrArg (PMF.map Prod.snd) (pmfPullback_map_snd μ₁₂ μ₂₃ Prod.snd Prod.fst)
    simpa only [μ₁₃, PMF.map_comp, Function.comp_def] using hs

end Cslib.Probability.PMF
