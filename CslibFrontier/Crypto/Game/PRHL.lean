/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.PMF.ExactCoupling
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Probabilistic Relational Hoare Logic (pRHL) for `PMF` games

Exact and approximate probabilistic relational couplings on discrete distributions (`PMF`),
following the Strassen relational lifting semantics of EasyCrypt (Barthe, Grégoire, and
Zanella-Béguelin, POPL 2009) and integrating directly with `Cslib.Probability.PMF.IsCoupling`,
`Cslib.Probability.CloseTo`, and `Cslib.Crypto.Game`.

Two distributions `μ₁ : PMF α` and `μ₂ : PMF β` satisfy `Coupled μ₁ μ₂ R` when they admit a joint
coupling `ω : PMF (α × β)` (`IsCoupling ω μ₁ μ₂`) whose support is contained in `R : α → β → Prop`.
More generally, `ApproxCoupled μ₁ μ₂ R ε` relaxes the support condition to allow `R` to fail on a
set of probability at most `ε : ℝ≥0∞`. At `ε = 0`, `ApproxCoupled` coincides with `Coupled`; at
`R = Eq`, it coincides with `Cslib.Probability.CloseTo` and bounds `Cslib.Crypto.Game.advantage`.

## Main definitions

* `Cslib.Crypto.Game.PRHL.Coupled`: exact probabilistic relational coupling between `PMF α` and
  `PMF β` with respect to `R : α → β → Prop`.
* `Cslib.Crypto.Game.PRHL.ApproxCoupled`: approximate probabilistic relational coupling allowing
  the postcondition `R` to fail with probability at most `ε : ℝ≥0∞`.

## Main results

* `Cslib.Crypto.Game.PRHL.rhl_pure`, `Cslib.Crypto.Game.PRHL.rhl_refl`,
  `Cslib.Crypto.Game.PRHL.rhl_rnd_eq`, `Cslib.Crypto.Game.PRHL.rhl_rnd`,
  `Cslib.Crypto.Game.PRHL.rhl_bind`, `Cslib.Crypto.Game.PRHL.rhl_bind_same`,
  `Cslib.Crypto.Game.PRHL.rhl_rnd_bind`, `Cslib.Crypto.Game.PRHL.rhl_bind_left`,
  `Cslib.Crypto.Game.PRHL.rhl_bind_right`,
  `Cslib.Crypto.Game.PRHL.rhl_cond`, `Cslib.Crypto.Game.PRHL.rhl_cond_same`,
  `Cslib.Crypto.Game.PRHL.rhl_conseq`, `Cslib.Crypto.Game.PRHL.rhl_symm`: compositional pRHL
  inference rules, including bijective coupling on `PMF.uniformOfFintype`.
* `Cslib.Crypto.Game.PRHL.coupled_eq_iff`: `Coupled μ₁ μ₂ Eq ↔ μ₁ = μ₂`.
* `Cslib.Crypto.Game.PRHL.rhl_prob_le`, `Cslib.Crypto.Game.PRHL.rhl_prob_eq`,
  `Cslib.Crypto.Game.PRHL.rhl_prob_toReal_le`, `Cslib.Crypto.Game.PRHL.rhl_prob_toReal_eq`,
  `Cslib.Crypto.Game.PRHL.rhl_succProbability_le`,
  `Cslib.Crypto.Game.PRHL.rhl_pr_le`, `Cslib.Crypto.Game.PRHL.rhl_succProbability_eq`,
  `Cslib.Crypto.Game.PRHL.advantage_eq_zero_of_coupled`: probability and `Game.advantage`
  extraction from exact couplings.
* `Cslib.Crypto.Game.PRHL.approxCoupled_zero_iff`,
  `Cslib.Crypto.Game.PRHL.approxCoupled_eq_iff_closeTo`,
  `Cslib.Crypto.Game.PRHL.approx_bind`, `Cslib.Crypto.Game.PRHL.approx_trans`,
  `Cslib.Crypto.Game.PRHL.approx_prob_le`, `Cslib.Crypto.Game.PRHL.approx_prob_toReal_le`,
  `Cslib.Crypto.Game.PRHL.approxCoupled_bind_up_to_bad`,
  `Cslib.Crypto.Game.PRHL.approxCoupled_map_of_up_to_bad`,
  `Cslib.Crypto.Game.PRHL.advantage_le_of_approxCoupled`,
  `Cslib.Crypto.Game.PRHL.coe_advantage_le_of_approxCoupled`,
  `Cslib.Crypto.Game.PRHL.coe_advantage_le_of_up_to_bad_coupled`: approximate pRHL composition,
  bridge to `CloseTo`, and the fundamental up-to-bad game-hopping bounds on `Game.advantage`.
-/

public section

namespace Cslib.Crypto.Game.PRHL

open Cslib.Probability
open scoped ENNReal NNReal

universe u v w u₁ u₂ v₁ v₂

/-! ### Core definitions -/

/-- Exact probabilistic relational lifting (Strassen/pRHL coupling): `μ₁ : PMF α` and `μ₂ : PMF β`
are coupled by `R : α → β → Prop` if there exists a joint distribution `ω : PMF (α × β)` with
marginals `μ₁` and `μ₂` whose support lies inside `R`. -/
@[expose] def Coupled {α : Type u} {β : Type v} (μ₁ : PMF α) (μ₂ : PMF β)
    (R : α → β → Prop) : Prop :=
  ∃ ω : PMF (α × β), Probability.PMF.IsCoupling ω μ₁ μ₂ ∧ ∀ p ∈ ω.support, R p.1 p.2

/-- Approximate probabilistic relational coupling: `μ₁ : PMF α` and `μ₂ : PMF β` are coupled by
`R : α → β → Prop` up to failure probability `ε : ℝ≥0∞` if there exists a joint distribution
`ω : PMF (α × β)` with marginals `μ₁` and `μ₂` whose failure event `{p | ¬ R p.1 p.2}` has
probability at most `ε`. -/
@[expose] def ApproxCoupled {α : Type u} {β : Type v} (μ₁ : PMF α) (μ₂ : PMF β)
    (R : α → β → Prop) (ε : ℝ≥0∞) : Prop :=
  ∃ ω : PMF (α × β), Probability.PMF.IsCoupling ω μ₁ μ₂ ∧
    ω.toOuterMeasure {p : α × β | ¬ R p.1 p.2} ≤ ε

/-! ### Exact and approximate equivalence bridges -/

/-- Approximate coupling at tolerance `0` is exact coupling. -/
@[simp] theorem approxCoupled_zero_iff {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β}
    {R : α → β → Prop} :
    ApproxCoupled μ₁ μ₂ R 0 ↔ Coupled μ₁ μ₂ R := by
  refine exists_congr fun ω => and_congr_right fun _ => ?_
  rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  exact ⟨fun h p hp => of_not_not (h hp), fun h p hp hnr => hnr (h p hp)⟩

/-- Approximate coupling for `Eq` is equivalent to all-events statistical closeness `CloseTo`. -/
theorem approxCoupled_eq_iff_closeTo {α : Type u} {μ₁ μ₂ : PMF α} {ε : ℝ≥0∞} :
    ApproxCoupled μ₁ μ₂ Eq ε ↔ CloseTo μ₁ μ₂ ε := by
  rw [← Probability.PMF.coupledWithin_iff_closeTo]
  exact exists_congr fun ω => by
    simp only [Probability.PMF.IsCoupling, and_assoc, ne_eq]

/-! ### Exact pRHL inference rules -/

/-- Deterministic coupling rule (`pure`): `PMF.pure a` and `PMF.pure b` are coupled by `R`
whenever `R a b` holds. -/
theorem rhl_pure {α : Type u} {β : Type v} {a : α} {b : β} {R : α → β → Prop} (h : R a b) :
    Coupled (PMF.pure a) (PMF.pure b) R := by
  refine ⟨PMF.pure (a, b), ⟨by simp only [PMF.pure_map], by simp only [PMF.pure_map]⟩, ?_⟩
  intro p hp
  rw [PMF.mem_support_pure_iff] at hp
  exact hp ▸ h

/-- Reflexive coupling rule: any distribution `μ` is coupled with itself for any relation `R`
holding on the diagonal of `μ.support`. -/
theorem rhl_refl {α : Type u} (μ : PMF α) {R : α → α → Prop} (hR : ∀ a ∈ μ.support, R a a) :
    Coupled μ μ R := by
  refine ⟨μ.map fun a => (a, a), Probability.PMF.IsCoupling.refl μ, ?_⟩
  intro p hp
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  exact hR a ha

/-- Identical-draw coupling rule: any distribution `μ` is coupled with itself by `Eq`. -/
theorem rhl_rnd_eq {α : Type u} (μ : PMF α) : Coupled μ μ Eq :=
  rhl_refl μ fun _ _ => rfl

/-- Bijective uniform-sampling rule: uniform draws on nonempty finite types `α` and `β` are
coupled along any equivalence `e : α ≃ β` by `b = e a`. -/
theorem rhl_rnd {α : Type u} {β : Type v} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) :
    Coupled (Probability.PMF.uniformOfFintype α) (Probability.PMF.uniformOfFintype β)
      (fun a b => b = e a) := by
  refine ⟨(Probability.PMF.uniformOfFintype α).map fun a => (a, e a), ⟨?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp]
    exact PMF.map_id _
  · rw [PMF.map_comp]
    exact Probability.PMF.uniformOfFintype_map_equiv e
  · intro p hp
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    rfl

/-- Postcondition weakening (rule of consequence) for exact couplings. -/
theorem rhl_conseq {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β} {R S : α → β → Prop}
    (h : Coupled μ₁ μ₂ R) (hRS : ∀ a b, R a b → S a b) :
    Coupled μ₁ μ₂ S :=
  let ⟨ω, hc, hsupp⟩ := h
  ⟨ω, hc, fun p hp => hRS p.1 p.2 (hsupp p hp)⟩

/-- Private helper: restricting an exact coupling to the supports of its marginals. -/
private theorem rhl_support {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β} {R : α → β → Prop}
    (h : Coupled μ₁ μ₂ R) :
    Coupled μ₁ μ₂ (fun a b => a ∈ μ₁.support ∧ b ∈ μ₂.support ∧ R a b) := by
  obtain ⟨ω, hc, hsupp⟩ := h
  refine ⟨ω, hc, fun p hp => ⟨?_, ?_, hsupp p hp⟩⟩
  · rw [← hc.1, PMF.mem_support_map_iff]
    exact ⟨p, hp, rfl⟩
  · rw [← hc.2, PMF.mem_support_map_iff]
    exact ⟨p, hp, rfl⟩

/-- Symmetry of exact couplings. -/
theorem rhl_symm {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β} {R : α → β → Prop}
    (h : Coupled μ₁ μ₂ R) :
    Coupled μ₂ μ₁ (fun b a => R a b) := by
  obtain ⟨ω, hc, hsupp⟩ := h
  refine ⟨ω.map Prod.swap, hc.symm, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  exact hsupp q hq

/-- Equality characterization: two distributions are coupled by `Eq` if and only if they are
equal. -/
theorem coupled_eq_iff {α : Type u} {μ₁ μ₂ : PMF α} :
    Coupled μ₁ μ₂ Eq ↔ μ₁ = μ₂ := by
  refine ⟨?_, fun h => h ▸ rhl_rnd_eq μ₁⟩
  rintro ⟨ω, ⟨rfl, rfl⟩, hsupp⟩
  exact Probability.PMF.map_congr_on_support ω Prod.fst Prod.snd hsupp

/-- Private helper: build a product-kernel coupling from a joint base law `ω` and a family of
coupled continuations, using `indepCoupling` off-relation. -/
private noncomputable def bindKernel {α₁ : Type u₁} {α₂ : Type u₂} {β₁ : Type v₁} {β₂ : Type v₂}
    (f₁ : α₁ → PMF β₁) (f₂ : α₂ → PMF β₂) {R : α₁ → α₂ → Prop} {P : α₁ → α₂ → PMF (β₁ × β₂) → Prop}
    (h : ∀ a₁ a₂, R a₁ a₂ → ∃ ω', Probability.PMF.IsCoupling ω' (f₁ a₁) (f₂ a₂) ∧ P a₁ a₂ ω') :
    α₁ × α₂ → PMF (β₁ × β₂) :=
  fun p =>
    open Classical in
    if hr : R p.1 p.2 then (h p.1 p.2 hr).choose
    else Probability.PMF.indepCoupling (f₁ p.1) (f₂ p.2)

private theorem isCoupling_bind_bindKernel {α₁ : Type u₁} {α₂ : Type u₂} {β₁ : Type v₁}
    {β₂ : Type v₂} {ω : PMF (α₁ × α₂)} {μ₁ : PMF α₁} {μ₂ : PMF α₂}
    (hc : Probability.PMF.IsCoupling ω μ₁ μ₂)
    (f₁ : α₁ → PMF β₁) (f₂ : α₂ → PMF β₂) {R : α₁ → α₂ → Prop}
    {P : α₁ → α₂ → PMF (β₁ × β₂) → Prop}
    (h : ∀ a₁ a₂, R a₁ a₂ → ∃ ω', Probability.PMF.IsCoupling ω' (f₁ a₁) (f₂ a₂) ∧ P a₁ a₂ ω') :
    Probability.PMF.IsCoupling (ω.bind (bindKernel f₁ f₂ h)) (μ₁.bind f₁) (μ₂.bind f₂) := by
  classical
  have hfst (p : α₁ × α₂) : (bindKernel f₁ f₂ h p).map Prod.fst = f₁ p.1 := by
    simp only [bindKernel]
    split_ifs with hr
    · exact (h p.1 p.2 hr).choose_spec.1.1
    · exact (Probability.PMF.isCoupling_indepCoupling (f₁ p.1) (f₂ p.2)).1
  have hsnd (p : α₁ × α₂) : (bindKernel f₁ f₂ h p).map Prod.snd = f₂ p.2 := by
    simp only [bindKernel]
    split_ifs with hr
    · exact (h p.1 p.2 hr).choose_spec.1.2
    · exact (Probability.PMF.isCoupling_indepCoupling (f₁ p.1) (f₂ p.2)).2
  constructor
  · rw [PMF.map_bind, ← hc.1, PMF.bind_map]
    exact congrArg (ω.bind) (funext hfst)
  · rw [PMF.map_bind, ← hc.2, PMF.bind_map]
    exact congrArg (ω.bind) (funext hsnd)

/-- Sequential composition (`bind` / lockstep coupling) for exact pRHL. -/
theorem rhl_bind {α₁ : Type u₁} {α₂ : Type u₂} {β₁ : Type v₁} {β₂ : Type v₂}
    {μ₁ : PMF α₁} {μ₂ : PMF α₂} {f₁ : α₁ → PMF β₁} {f₂ : α₂ → PMF β₂}
    {R : α₁ → α₂ → Prop} {S : β₁ → β₂ → Prop}
    (hμ : Coupled μ₁ μ₂ R)
    (hf : ∀ a₁ a₂, R a₁ a₂ → Coupled (f₁ a₁) (f₂ a₂) S) :
    Coupled (μ₁.bind f₁) (μ₂.bind f₂) S := by
  classical
  obtain ⟨ω, hc, hsupp⟩ := hμ
  refine ⟨ω.bind (bindKernel f₁ f₂ hf), isCoupling_bind_bindKernel hc f₁ f₂ hf, fun q hq => ?_⟩
  obtain ⟨p, hp, hqp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
  have hr : R p.1 p.2 := hsupp p hp
  simp only [bindKernel, dite_eq_left hr] at hqp
  exact (hf p.1 p.2 hr).choose_spec.2 q hqp

/-- Identical-first-stage sequential composition (`bind`) carrying support membership. -/
theorem rhl_bind_same {α : Type u} {β₁ : Type v₁} {β₂ : Type v₂}
    (μ : PMF α) {f₁ : α → PMF β₁} {f₂ : α → PMF β₂} {S : β₁ → β₂ → Prop}
    (hf : ∀ a ∈ μ.support, Coupled (f₁ a) (f₂ a) S) :
    Coupled (μ.bind f₁) (μ.bind f₂) S :=
  rhl_bind (rhl_support (rhl_rnd_eq μ)) fun a _ ⟨ha, _, heq⟩ => heq ▸ hf a ha

/-- Bijective uniform-sampling composition: couples `(uniformOfFintype α).bind f₁` with
`(uniformOfFintype β).bind f₂` along an equivalence `e : α ≃ β`. -/
theorem rhl_rnd_bind {α : Type u} {β : Type v} {γ₁ : Type v₁} {γ₂ : Type v₂}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) {f₁ : α → PMF γ₁} {f₂ : β → PMF γ₂} {S : γ₁ → γ₂ → Prop}
    (hf : ∀ a, Coupled (f₁ a) (f₂ (e a)) S) :
    Coupled ((Probability.PMF.uniformOfFintype α).bind f₁)
      ((Probability.PMF.uniformOfFintype β).bind f₂) S :=
  rhl_bind (rhl_rnd e) fun a _ hb => hb ▸ hf a

/-- Private helper: couple `μ₁` with `PMF.pure ()` preserving `μ₁.support`. -/
private theorem coupled_unit_support {α : Type u} (μ : PMF α) :
    Coupled μ (PMF.pure ()) (fun a _ => a ∈ μ.support) := by
  refine ⟨μ.map fun a => (a, ()), ⟨?_, ?_⟩, ?_⟩
  · rw [PMF.map_comp]; exact PMF.map_id μ
  · rw [PMF.map_comp]; exact PMF.map_const μ ()
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact ha

/-- One-sided left sampling rule for exact pRHL. -/
theorem rhl_bind_left {α₁ : Type u₁} {β₁ : Type v₁} {β₂ : Type v₂}
    (μ₁ : PMF α₁) (f₁ : α₁ → PMF β₁) (μ₂ : PMF β₂) {R : β₁ → β₂ → Prop}
    (h : ∀ a₁ ∈ μ₁.support, Coupled (f₁ a₁) μ₂ R) :
    Coupled (μ₁.bind f₁) μ₂ R := by
  simpa only [PMF.pure_bind] using
    rhl_bind (f₂ := fun _ : Unit => μ₂) (coupled_unit_support μ₁) fun a₁ _ ha₁ => h a₁ ha₁

/-- One-sided right sampling rule for exact pRHL. -/
theorem rhl_bind_right {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    (μ₁ : PMF β₁) (μ₂ : PMF α₂) (f₂ : α₂ → PMF β₂) {R : β₁ → β₂ → Prop}
    (h : ∀ a₂ ∈ μ₂.support, Coupled μ₁ (f₂ a₂) R) :
    Coupled μ₁ (μ₂.bind f₂) R :=
  rhl_symm (rhl_bind_left μ₂ f₂ μ₁ fun a₂ ha₂ => rhl_symm (h a₂ ha₂))

/-- Lockstep conditional rule (`if`/`else`) for exact pRHL with relationally equivalent guards. -/
theorem rhl_cond {α : Type u} {β : Type v} {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂]
    {t₁ e₁ : PMF α} {t₂ e₂ : PMF β} {R : α → β → Prop}
    (hiff : p₁ ↔ p₂)
    (ht : p₁ → p₂ → Coupled t₁ t₂ R)
    (he : ¬p₁ → ¬p₂ → Coupled e₁ e₂ R) :
    Coupled (if p₁ then t₁ else e₁) (if p₂ then t₂ else e₂) R := by
  by_cases h₁ : p₁
  · have h₂ : p₂ := hiff.mp h₁
    simp only [h₁, h₂, ↓reduceIte]
    exact ht h₁ h₂
  · have h₂ : ¬p₂ := mt hiff.mpr h₁
    simp only [h₁, h₂, ↓reduceIte]
    exact he h₁ h₂

/-- Lockstep conditional rule (`if`/`else`) for exact pRHL with a shared guard. -/
theorem rhl_cond_same {α : Type u} {β : Type v} {p : Prop} [Decidable p]
    {t₁ e₁ : PMF α} {t₂ e₂ : PMF β} {R : α → β → Prop}
    (ht : p → Coupled t₁ t₂ R)
    (he : ¬p → Coupled e₁ e₂ R) :
    Coupled (if p then t₁ else e₁) (if p then t₂ else e₂) R :=
  rhl_cond Iff.rfl (fun h _ => ht h) (fun h _ => he h)

/-! ### Probability and game-advantage extraction from exact couplings -/

/-- Event-probability monotonicity from an exact coupling. -/
theorem rhl_prob_le {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β} {R : α → β → Prop}
    {P : α → Prop} {Q : β → Prop}
    (h : Coupled μ₁ μ₂ R) (hPQ : ∀ a b, R a b → P a → Q b) :
    μ₁.toOuterMeasure {a | P a} ≤ μ₂.toOuterMeasure {b | Q b} := by
  obtain ⟨ω, ⟨rfl, rfl⟩, hsupp⟩ := h
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact ω.toOuterMeasure_mono fun p ⟨hp, hmem⟩ => hPQ p.1 p.2 (hsupp p hmem) hp

/-- Event-probability equality from an exact coupling when the two events agree on `R`. -/
theorem rhl_prob_eq {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β} {R : α → β → Prop}
    {P : α → Prop} {Q : β → Prop}
    (h : Coupled μ₁ μ₂ R) (hPQ : ∀ a b, R a b → (P a ↔ Q b)) :
    μ₁.toOuterMeasure {a | P a} = μ₂.toOuterMeasure {b | Q b} :=
  le_antisymm
    (rhl_prob_le h fun a b hr ha => (hPQ a b hr).mp ha)
    (rhl_prob_le (rhl_symm h) fun b a hr hb => (hPQ a b hr).mpr hb)

/-- Real-valued event-probability monotonicity from an exact coupling. -/
theorem rhl_prob_toReal_le {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β} {R : α → β → Prop}
    {P : α → Prop} {Q : β → Prop}
    (h : Coupled μ₁ μ₂ R) (hPQ : ∀ a b, R a b → P a → Q b) :
    (μ₁.toOuterMeasure {a | P a}).toReal ≤ (μ₂.toOuterMeasure {b | Q b}).toReal :=
  ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) (rhl_prob_le h hPQ)

/-- Real-valued event-probability equality (`Pr[μ₁, {a | P a}] = Pr[μ₂, {b | Q b}]`) from an exact
coupling when the two events agree on `R`. -/
theorem rhl_prob_toReal_eq {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β} {R : α → β → Prop}
    {P : α → Prop} {Q : β → Prop}
    (h : Coupled μ₁ μ₂ R) (hPQ : ∀ a b, R a b → (P a ↔ Q b)) :
    (μ₁.toOuterMeasure {a | P a}).toReal = (μ₂.toOuterMeasure {b | Q b}).toReal :=
  congrArg ENNReal.toReal (rhl_prob_eq h hPQ)

/-- `Game.succProbability` monotonicity from an exact coupling of Boolean experiments. -/
theorem rhl_succProbability_le {G₁ G₂ : Game} {R : Bool → Bool → Prop}
    (h : Coupled G₁ G₂ R) (hR : ∀ b₁ b₂, R b₁ b₂ → b₁ = true → b₂ = true) :
    Game.succProbability G₁ ≤ Game.succProbability G₂ := by
  have hle := rhl_prob_le h hR
  rw [show {a : Bool | a = true} = {true} from rfl, PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_apply_singleton] at hle
  exact ENNReal.toNNReal_mono (G₂.apply_ne_top true) hle

/-- Real-valued success-probability monotonicity (`Pr[G₁] ≤ Pr[G₂]`) from an exact coupling. -/
theorem rhl_pr_le {G₁ G₂ : Game} {R : Bool → Bool → Prop}
    (h : Coupled G₁ G₂ R) (hR : ∀ b₁ b₂, R b₁ b₂ → b₁ = true → b₂ = true) :
    (G₁ true).toReal ≤ (G₂ true).toReal :=
  NNReal.coe_le_coe.mpr (rhl_succProbability_le h hR)

/-- `Game.succProbability` equality from an exact coupling of Boolean experiments. -/
theorem rhl_succProbability_eq {G₁ G₂ : Game} {R : Bool → Bool → Prop}
    (h : Coupled G₁ G₂ R) (hR : ∀ b₁ b₂, R b₁ b₂ → (b₁ = true ↔ b₂ = true)) :
    Game.succProbability G₁ = Game.succProbability G₂ :=
  le_antisymm
    (rhl_succProbability_le h fun b₁ b₂ hr h1 => (hR b₁ b₂ hr).mp h1)
    (rhl_succProbability_le (rhl_symm h) fun b₂ b₁ hr h2 => (hR b₁ b₂ hr).mpr h2)

/-- Exact equality coupling between Boolean games implies zero distinguishing advantage. -/
theorem advantage_eq_zero_of_coupled {G₁ G₂ : Game} (h : Coupled G₁ G₂ Eq) :
    Game.advantage G₁ G₂ = 0 := by
  rw [coupled_eq_iff.mp h, Game.advantage_self]

/-! ### Approximate pRHL inference rules and gluing transitivity -/

/-- Enlarging the failure tolerance preserves `ApproxCoupled`. -/
theorem approx_mono {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β}
    {R : α → β → Prop} {ε₁ ε₂ : ℝ≥0∞}
    (h : ApproxCoupled μ₁ μ₂ R ε₁) (hε : ε₁ ≤ ε₂) :
    ApproxCoupled μ₁ μ₂ R ε₂ :=
  let ⟨ω, hc, hω⟩ := h
  ⟨ω, hc, hω.trans hε⟩

/-- Deterministic coupling rule (`pure`) for approximate pRHL at any tolerance `ε`. -/
theorem approx_pure {α : Type u} {β : Type v} {a : α} {b : β} {R : α → β → Prop} {ε : ℝ≥0∞}
    (h : R a b) :
    ApproxCoupled (PMF.pure a) (PMF.pure b) R ε :=
  approx_mono (approxCoupled_zero_iff.mpr (rhl_pure h)) zero_le

/-- Reflexive coupling rule for approximate pRHL at any tolerance `ε`. -/
theorem approx_refl {α : Type u} (μ : PMF α) {R : α → α → Prop} {ε : ℝ≥0∞}
    (hR : ∀ a ∈ μ.support, R a a) :
    ApproxCoupled μ μ R ε :=
  approx_mono (approxCoupled_zero_iff.mpr (rhl_refl μ hR)) zero_le

/-- Postcondition weakening for approximate couplings. -/
theorem approx_conseq {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β}
    {R S : α → β → Prop} {ε : ℝ≥0∞}
    (h : ApproxCoupled μ₁ μ₂ R ε) (hRS : ∀ a b, R a b → S a b) :
    ApproxCoupled μ₁ μ₂ S ε := by
  obtain ⟨ω, hc, hω⟩ := h
  have hsub : {p : α × β | ¬ S p.1 p.2} ⊆ {p : α × β | ¬ R p.1 p.2} :=
    fun p hns hr => hns (hRS p.1 p.2 hr)
  exact ⟨ω, hc, (MeasureTheory.measure_mono hsub).trans hω⟩

/-- Symmetry of approximate couplings. -/
theorem approx_symm {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β}
    {R : α → β → Prop} {ε : ℝ≥0∞} (h : ApproxCoupled μ₁ μ₂ R ε) :
    ApproxCoupled μ₂ μ₁ (fun b a => R a b) ε := by
  obtain ⟨ω, hc, hω⟩ := h
  refine ⟨ω.map Prod.swap, hc.symm, ?_⟩
  rw [PMF.toOuterMeasure_map_apply]
  exact hω

/-- Gluing transitivity for approximate couplings: tolerances add across relational composition. -/
theorem approx_trans {α : Type u} {β : Type v} {γ : Type w}
    {μ₁ : PMF α} {μ₂ : PMF β} {μ₃ : PMF γ}
    {R : α → β → Prop} {S : β → γ → Prop} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : ApproxCoupled μ₁ μ₂ R ε₁) (h₂ : ApproxCoupled μ₂ μ₃ S ε₂) :
    ApproxCoupled μ₁ μ₃ (fun a c => ∃ b, R a b ∧ S b c) (ε₁ + ε₂) := by
  classical
  obtain ⟨ω₁₂, hc₁₂, hω₁₂⟩ := h₁
  obtain ⟨ω₂₃, hc₂₃, hω₂₃⟩ := h₂
  let K : β → PMF γ := Probability.PMF.conditionalSnd ω₂₃
  have hglue23 : (ω₁₂.bind fun p => (K p.2).map (p.2, ·)) = ω₂₃ :=
    (PMF.bind_map ω₁₂ Prod.snd (fun b => (K b).map (b, ·))).symm.trans <| by
      rw [hc₁₂.2, ← hc₂₃.1]
      exact Probability.PMF.bind_conditionalSnd ω₂₃
  refine ⟨ω₁₂.bind fun p => (K p.2).map (p.1, ·), ⟨?_, ?_⟩, ?_⟩
  · rw [PMF.map_bind]
    simpa only [PMF.map_comp, Function.comp_def, hc₁₂.1] using
      Probability.PMF.bind_map_const ω₁₂ (fun p => K p.2) Prod.fst
  · calc
      (ω₁₂.bind fun p => (K p.2).map (p.1, ·)).map Prod.snd
          = ω₁₂.bind fun p => K p.2 := by
            rw [PMF.map_bind]
            exact congrArg ω₁₂.bind
              (funext fun p => Probability.PMF.map_map_eq_self _ fun _ => rfl)
      _ = (ω₂₃.map Prod.fst).bind K := by
            rw [hc₂₃.1, ← hc₁₂.2]
            exact (PMF.bind_map ω₁₂ Prod.snd K).symm
      _ = ((ω₂₃.map Prod.fst).bind fun b => (K b).map (b, ·)).map Prod.snd :=
            (Probability.PMF.map_snd_bind_pair _ _).symm
      _ = μ₃ := by rw [Probability.PMF.bind_conditionalSnd, hc₂₃.2]
  · rw [PMF.toOuterMeasure_bind_apply]
    calc
      ∑' p : α × β,
          ω₁₂ p * ((K p.2).map (p.1, ·)).toOuterMeasure {q | ¬ ∃ b, R q.1 b ∧ S b q.2}
          ≤ ∑' p : α × β, ({p : α × β | ¬ R p.1 p.2}.indicator ω₁₂ p +
              ω₁₂ p * ((K p.2).map (p.2, ·)).toOuterMeasure {q | ¬ S q.1 q.2}) := by
            refine tsum_le_tsum fun p => ?_
            by_cases hR : R p.1 p.2
            · refine le_add_of_le_right (mul_le_mul_of_nonneg_left ?_ zero_le)
              rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
              exact MeasureTheory.measure_mono fun c hc hS => hc ⟨p.2, hR, hS⟩
            · rw [Set.indicator_of_mem (s := {p : α × β | ¬ R p.1 p.2}) hR]
              exact le_add_of_le_left
                (mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one _ _))
      _ = ω₁₂.toOuterMeasure {p | ¬ R p.1 p.2} + ω₂₃.toOuterMeasure {q | ¬ S q.1 q.2} := by
            rw [tsum_add, ← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_bind_apply, hglue23]
      _ ≤ ε₁ + ε₂ := add_le_add hω₁₂ hω₂₃

/-- Sequential composition (`bind`) for approximate pRHL: failure probabilities add. -/
theorem approx_bind {α₁ : Type u₁} {α₂ : Type u₂} {β₁ : Type v₁} {β₂ : Type v₂}
    {μ₁ : PMF α₁} {μ₂ : PMF α₂} {f₁ : α₁ → PMF β₁} {f₂ : α₂ → PMF β₂}
    {R : α₁ → α₂ → Prop} {S : β₁ → β₂ → Prop} {ε₁ ε₂ : ℝ≥0∞}
    (hμ : ApproxCoupled μ₁ μ₂ R ε₁)
    (hf : ∀ a₁ a₂, R a₁ a₂ → ApproxCoupled (f₁ a₁) (f₂ a₂) S ε₂) :
    ApproxCoupled (μ₁.bind f₁) (μ₂.bind f₂) S (ε₁ + ε₂) := by
  classical
  obtain ⟨ω, hc, hω⟩ := hμ
  refine ⟨ω.bind (bindKernel f₁ f₂ hf), isCoupling_bind_bindKernel hc f₁ f₂ hf, ?_⟩
  rw [PMF.toOuterMeasure_bind_apply]
  calc
    ∑' p : α₁ × α₂, ω p * (bindKernel f₁ f₂ hf p).toOuterMeasure {q | ¬ S q.1 q.2}
        ≤ ∑' p : α₁ × α₂, ({p : α₁ × α₂ | ¬ R p.1 p.2}.indicator ω p + ω p * ε₂) := by
          refine tsum_le_tsum fun p => ?_
          by_cases hr : R p.1 p.2
          · simp only [bindKernel, dite_eq_left hr]
            exact le_add_of_le_right (mul_le_mul_of_nonneg_left (hf p.1 p.2 hr).choose_spec.2
              zero_le)
          · rw [Set.indicator_of_mem (s := {p : α₁ × α₂ | ¬ R p.1 p.2}) hr]
            exact le_add_of_le_left
              (mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one _ _))
    _ = ω.toOuterMeasure {p | ¬ R p.1 p.2} + ε₂ := by
          rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, ω.tsum_coe,
            one_mul]
    _ ≤ ε₁ + ε₂ := add_le_add hω le_rfl

/-- Identical-first-stage sequential composition for approximate pRHL. -/
theorem approx_bind_same {α : Type u} {β₁ : Type v₁} {β₂ : Type v₂}
    (μ : PMF α) {f₁ : α → PMF β₁} {f₂ : α → PMF β₂} {S : β₁ → β₂ → Prop} {ε : ℝ≥0∞}
    (hf : ∀ a ∈ μ.support, ApproxCoupled (f₁ a) (f₂ a) S ε) :
    ApproxCoupled (μ.bind f₁) (μ.bind f₂) S ε := by
  simpa only [zero_add] using
    approx_bind (approxCoupled_zero_iff.mpr (rhl_support (rhl_rnd_eq μ)))
      fun a _ ⟨ha, _, heq⟩ => heq ▸ hf a ha

/-- Bijective uniform-sampling composition for approximate pRHL. -/
theorem approx_rnd_bind {α : Type u} {β : Type v} {γ₁ : Type v₁} {γ₂ : Type v₂}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) {f₁ : α → PMF γ₁} {f₂ : β → PMF γ₂} {S : γ₁ → γ₂ → Prop} {ε : ℝ≥0∞}
    (hf : ∀ a, ApproxCoupled (f₁ a) (f₂ (e a)) S ε) :
    ApproxCoupled ((Probability.PMF.uniformOfFintype α).bind f₁)
      ((Probability.PMF.uniformOfFintype β).bind f₂) S ε := by
  simpa only [zero_add] using
    approx_bind (approxCoupled_zero_iff.mpr (rhl_rnd e)) fun a _ hb => hb ▸ hf a

/-- One-sided left sampling rule for approximate pRHL. -/
theorem approx_bind_left {α₁ : Type u₁} {β₁ : Type v₁} {β₂ : Type v₂}
    (μ₁ : PMF α₁) (f₁ : α₁ → PMF β₁) (μ₂ : PMF β₂) {R : β₁ → β₂ → Prop} {ε : ℝ≥0∞}
    (h : ∀ a₁ ∈ μ₁.support, ApproxCoupled (f₁ a₁) μ₂ R ε) :
    ApproxCoupled (μ₁.bind f₁) μ₂ R ε := by
  simpa only [PMF.pure_bind, zero_add] using
    approx_bind (f₂ := fun _ : Unit => μ₂) (approxCoupled_zero_iff.mpr (coupled_unit_support μ₁))
      fun a₁ _ ha₁ => h a₁ ha₁

/-- One-sided right sampling rule for approximate pRHL. -/
theorem approx_bind_right {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
    (μ₁ : PMF β₁) (μ₂ : PMF α₂) (f₂ : α₂ → PMF β₂) {R : β₁ → β₂ → Prop} {ε : ℝ≥0∞}
    (h : ∀ a₂ ∈ μ₂.support, ApproxCoupled μ₁ (f₂ a₂) R ε) :
    ApproxCoupled μ₁ (μ₂.bind f₂) R ε :=
  approx_symm (approx_bind_left μ₂ f₂ μ₁ fun a₂ ha₂ => approx_symm (h a₂ ha₂))

/-- Lockstep conditional rule (`if`/`else`) for approximate pRHL with relationally equivalent
guards. -/
theorem approx_cond {α : Type u} {β : Type v} {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂]
    {t₁ e₁ : PMF α} {t₂ e₂ : PMF β} {R : α → β → Prop} {ε : ℝ≥0∞}
    (hiff : p₁ ↔ p₂)
    (ht : p₁ → p₂ → ApproxCoupled t₁ t₂ R ε)
    (he : ¬p₁ → ¬p₂ → ApproxCoupled e₁ e₂ R ε) :
    ApproxCoupled (if p₁ then t₁ else e₁) (if p₂ then t₂ else e₂) R ε := by
  by_cases h₁ : p₁
  · have h₂ : p₂ := hiff.mp h₁
    simp only [h₁, h₂, ↓reduceIte]
    exact ht h₁ h₂
  · have h₂ : ¬p₂ := mt hiff.mpr h₁
    simp only [h₁, h₂, ↓reduceIte]
    exact he h₁ h₂

/-- Lockstep conditional rule (`if`/`else`) for approximate pRHL with a shared guard. -/
theorem approx_cond_same {α : Type u} {β : Type v} {p : Prop} [Decidable p]
    {t₁ e₁ : PMF α} {t₂ e₂ : PMF β} {R : α → β → Prop} {ε : ℝ≥0∞}
    (ht : p → ApproxCoupled t₁ t₂ R ε)
    (he : ¬p → ApproxCoupled e₁ e₂ R ε) :
    ApproxCoupled (if p then t₁ else e₁) (if p then t₂ else e₂) R ε :=
  approx_cond Iff.rfl (fun h _ => ht h) (fun h _ => he h)

/-- Event-probability bound from an approximate coupling. -/
theorem approx_prob_le {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β}
    {R : α → β → Prop} {ε : ℝ≥0∞} {P : α → Prop} {Q : β → Prop}
    (h : ApproxCoupled μ₁ μ₂ R ε) (hPQ : ∀ a b, R a b → P a → Q b) :
    μ₁.toOuterMeasure {a | P a} ≤ μ₂.toOuterMeasure {b | Q b} + ε := by
  obtain ⟨ω, ⟨rfl, rfl⟩, hω⟩ := h
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  have hsub : (Prod.fst ⁻¹' {a | P a} : Set (α × β)) ⊆
      Prod.snd ⁻¹' {b | Q b} ∪ {p | ¬ R p.1 p.2} := fun p hp =>
    (em (R p.1 p.2)).imp (fun hr => hPQ p.1 p.2 hr hp) id
  exact (MeasureTheory.measure_mono hsub).trans
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl hω))

/-- Real-valued event-probability bound (`Pr[μ₁, {a | P a}] ≤ Pr[μ₂, {b | Q b}] + ε.toReal`) from
an approximate coupling with finite tolerance `ε ≠ ⊤`. -/
theorem approx_prob_toReal_le {α : Type u} {β : Type v} {μ₁ : PMF α} {μ₂ : PMF β}
    {R : α → β → Prop} {ε : ℝ≥0∞} {P : α → Prop} {Q : β → Prop}
    (hε : ε ≠ ⊤) (h : ApproxCoupled μ₁ μ₂ R ε) (hPQ : ∀ a b, R a b → P a → Q b) :
    (μ₁.toOuterMeasure {a | P a}).toReal ≤ (μ₂.toOuterMeasure {b | Q b}).toReal + ε.toReal := by
  have hle := approx_prob_le h hPQ
  ennreal_to_real using hle

/-! ### Up-to-bad reasoning and `Game.advantage` bounds -/

/-- **Up-to-bad sequential composition**: if `μ₁` and `μ₂` are exactly coupled by `R` and the
continuations `f₁ a₁`, `f₂ a₂` are coupled by `S` whenever `R a₁ a₂` and `¬ bad a₁`, then
`μ₁.bind f₁` and `μ₂.bind f₂` are approximately coupled by `S` within
`μ₁.toOuterMeasure {a | bad a}`. -/
theorem approxCoupled_bind_up_to_bad {α₁ : Type u₁} {α₂ : Type u₂} {β₁ : Type v₁} {β₂ : Type v₂}
    {μ₁ : PMF α₁} {μ₂ : PMF α₂} {f₁ : α₁ → PMF β₁} {f₂ : α₂ → PMF β₂}
    {R : α₁ → α₂ → Prop} {S : β₁ → β₂ → Prop} (bad : α₁ → Prop)
    (hμ : Coupled μ₁ μ₂ R)
    (hf : ∀ a₁ a₂, R a₁ a₂ → ¬ bad a₁ → Coupled (f₁ a₁) (f₂ a₂) S) :
    ApproxCoupled (μ₁.bind f₁) (μ₂.bind f₂) S (μ₁.toOuterMeasure {a | bad a}) := by
  classical
  have hgood : ∀ a₁ a₂, (R a₁ a₂ ∧ ¬ bad a₁) →
      ∃ ω', Probability.PMF.IsCoupling ω' (f₁ a₁) (f₂ a₂) ∧ ∀ q ∈ ω'.support, S q.1 q.2 :=
    fun a₁ a₂ ⟨hr, hnb⟩ => hf a₁ a₂ hr hnb
  obtain ⟨ω, hc, hsupp⟩ := hμ
  refine ⟨ω.bind (bindKernel f₁ f₂ hgood), isCoupling_bind_bindKernel hc f₁ f₂ hgood, ?_⟩
  rw [PMF.toOuterMeasure_bind_apply, ← hc.1, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun p => ?_
  by_cases hmem : p ∈ ω.support
  · by_cases hbad : bad p.1
    · rw [Set.indicator_of_mem (s := Prod.fst ⁻¹' {a | bad a}) hbad]
      exact mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one _ _)
    · have hcond : R p.1 p.2 ∧ ¬ bad p.1 := ⟨hsupp p hmem, hbad⟩
      simp only [bindKernel, dite_eq_left hcond]
      have hzero :
          (hgood p.1 p.2 hcond).choose.toOuterMeasure {q | ¬ S q.1 q.2} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro q hq hns
        exact hns ((hgood p.1 p.2 hcond).choose_spec.2 q hq)
      simp only [hzero, mul_zero, zero_le]
  · rw [(PMF.apply_eq_zero_iff ω p).mpr hmem, zero_mul]
    exact zero_le

/-- **Fundamental lemma of game-playing (general output type)**: an exact coupling guaranteeing
`out₁ a = out₂ b` outside `bad a` yields an approximate equality coupling (and hence `CloseTo`)
between `μ₁.map out₁` and `μ₂.map out₂` within `μ₁.toOuterMeasure {a | bad a}`. -/
theorem approxCoupled_map_of_up_to_bad {α : Type u} {β : Type v} {γ : Type w}
    {μ₁ : PMF α} {μ₂ : PMF β} (out₁ : α → γ) (out₂ : β → γ) (bad : α → Prop)
    (h : Coupled μ₁ μ₂ (fun a b => ¬ bad a → out₁ a = out₂ b)) :
    ApproxCoupled (μ₁.map out₁) (μ₂.map out₂) Eq (μ₁.toOuterMeasure {a | bad a}) :=
  approxCoupled_bind_up_to_bad bad h fun _ _ hr hnb => rhl_pure (hr hnb)

/-- Approximate equality coupling on Boolean games bounds `Game.advantage` in `ℝ≥0`. -/
theorem advantage_le_of_approxCoupled {G₁ G₂ : Game} {ε : ℝ≥0}
    (h : ApproxCoupled G₁ G₂ Eq ε) :
    Game.advantage G₁ G₂ ≤ ε :=
  Game.closeTo_iff_advantage_le.mp (approxCoupled_eq_iff_closeTo.mp h)

/-- Approximate equality coupling on Boolean games bounds `(Game.advantage : ℝ)` by `ε.toReal`. -/
theorem coe_advantage_le_of_approxCoupled {G₁ G₂ : Game} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (h : ApproxCoupled G₁ G₂ Eq ε) :
    (Game.advantage G₁ G₂ : ℝ) ≤ ε.toReal := by
  have hle : (Game.advantage G₁ G₂ : ℝ≥0∞) ≤ ε :=
    Game.closeTo_iff_coe_advantage_le.mp (approxCoupled_eq_iff_closeTo.mp h)
  ennreal_to_real using hle

/-- **Up-to-bad game-hopping bound (`ℝ` / `Pr[bad]`)**: if `μ₁` and `μ₂` are coupled so that
Boolean outputs `out₁ a` and `out₂ b` agree whenever `¬ bad a`, then the distinguishing advantage
between `μ₁.map out₁` and `μ₂.map out₂` is at most `(μ₁.toOuterMeasure {a | bad a}).toReal`. -/
theorem coe_advantage_le_of_up_to_bad_coupled {α : Type u} {β : Type v}
    {μ₁ : PMF α} {μ₂ : PMF β} (out₁ : α → Bool) (out₂ : β → Bool) (bad : α → Prop)
    (h : Coupled μ₁ μ₂ (fun a b => ¬ bad a → out₁ a = out₂ b)) :
    (Game.advantage (μ₁.map out₁) (μ₂.map out₂) : ℝ) ≤
      (μ₁.toOuterMeasure {a | bad a}).toReal :=
  coe_advantage_le_of_approxCoupled (Probability.PMF.toOuterMeasure_ne_top _ _)
    (approxCoupled_map_of_up_to_bad out₁ out₂ bad h)

end Cslib.Crypto.Game.PRHL
