/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Comparing two-stage experiments

These lemmas compare the probabilities that two-stage experiments `μ.bind f` give one outcome `b`,
using facts about the continuations alone. Pointwise sum identities between continuations carry
over to the experiments: a constant offset with `bind_apply_add_of_forall`, and an exchange of two
pairs on the support with `bind_apply_add_eq_on_support`. Continuations that agree up to `ε` away
from one exceptional first-stage result differ by at most `ε` plus that result's probability
(`bind_apply_le_add_of_ne`). Stateful experiments whose first stages agree on good states, and
whose continuations agree on good states and keep bad states bad, give good outcomes equal
probability (`bind_apply_eq_of_good`). A sampler that keeps the first draw on an event and
otherwise resamples from its conditional law has that law (`bind_pure_or_resample_eq`).

The one-sided bounds, where the continuations need only be compared on the support, are in
`CslibFrontier.Probability.PMF.Bind`.

## Main results

* `Cslib.Probability.PMF.bind_congr_of_map_eq_map`: compare mixtures through a common
  representation with a left inverse.
* `Cslib.Probability.PMF.bind_apply_add_of_forall`,
  `Cslib.Probability.PMF.bind_apply_add_eq_on_support`: sum identities between continuations
  carry over to the experiments.
* `Cslib.Probability.PMF.bind_apply_le_add_of_ne`: continuations close away from one first-stage
  result.
* `Cslib.Probability.PMF.bind_apply_eq_of_good`: stateful experiments that agree until a bad
  state.
* `Cslib.Probability.PMF.bind_pure_or_resample_eq`: keep a successful draw or resample.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β : Type*} in
/-- Compare two mixtures when their sources agree after mapping into a common type. The second
representation has a left inverse, and the continuations need to agree only on represented
outcomes in the support of the first source. -/
theorem bind_congr_of_map_eq_map {γ δ : Type*} {p : PMF α} {q : PMF β}
    {f : α → γ} {g : β → γ} (h : p.map f = q.map g)
    (recover : γ → β) (hleft : Function.LeftInverse recover g)
    {k : α → PMF δ} {l : β → PMF δ}
    (step : ∀ a ∈ p.support, f a = g (recover (f a)) → k a = l (recover (f a))) :
    p.bind k = q.bind l := by
  rw [← map_map_eq_self q hleft, ← h, PMF.map_comp, PMF.bind_map]
  refine bind_congr_on_support _ _ _ fun a ha => step a ha ?_
  have ⟨b, _, hb⟩ : ∃ b ∈ q.support, g b = f a := by
    rw [← PMF.mem_support_map_iff, ← h, PMF.mem_support_map_iff]
    exact ⟨a, ha, rfl⟩
  rw [← hb, hleft]

-- Moved from `CslibFrontier/Crypto/Primitives/PRG/NextBit.lean`, where it was private.
/-- If every second stage satisfies `f x b + g x b = h x b + c`, so does the whole experiment. -/
theorem bind_apply_add_of_forall {α β : Type*} (μ : PMF α) {f g h : α → PMF β} {b : β}
    {c : ℝ≥0∞} (hfg : ∀ x, f x b + g x b = h x b + c) :
    μ.bind f b + μ.bind g b = μ.bind h b + c := by
  simp only [PMF.bind_apply, ← tsum_add, ← mul_add, hfg]
  simpa only [one_mul] using tsum_mul_affine μ (fun a => h a b) 1 c

-- Moved from `CslibFrontier/Crypto/Computational/Encryption/CCA.lean`, where it was
-- `Cslib.Crypto.Encryption.bind_apply_add_eq_of_support`.
/-- If two pairs of continuations satisfy `f₁ a b + g₂ a b = f₂ a b + g₁ a b` on the support of
`p`, then `(p.bind f₁) b + (p.bind g₂) b = (p.bind f₂) b + (p.bind g₁) b`. -/
theorem bind_apply_add_eq_on_support {α β : Type*} {p : PMF α}
    {f₁ f₂ g₁ g₂ : α → PMF β} {b : β}
    (h : ∀ a ∈ p.support, f₁ a b + g₂ a b = f₂ a b + g₁ a b) :
    p.bind f₁ b + p.bind g₂ b = p.bind f₂ b + p.bind g₁ b := by
  simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
  exact tsum_mul_congr_support p h

-- Moved from `CslibFrontier/Crypto/Computational/WeakPRF.lean` (Karn Seth), where it was private.
/-- Pointwise bounds away from one exceptional first-stage result bound a two-stage experiment,
up to the probability of that result. -/
theorem bind_apply_le_add_of_ne {T β : Type*} (μ : PMF T) (F G : T → PMF β) (b : β)
    (bad : T) {ε : ℝ≥0∞} (h : ∀ t, t ≠ bad → F t b ≤ G t b + ε) :
    μ.bind F b ≤ μ.bind G b + ε + μ bad := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using
    toOuterMeasure_bind_le_add_of_le μ F G {b} {b} {bad} ε fun t _ ht => by
      simpa only [PMF.toOuterMeasure_apply_singleton] using h t ht

-- Moved from `CslibFrontier/Crypto/Protocols/KEM/FujisakiOkamoto/NotBot/Challenge.lean`, where it
-- was private.
/-- Binds whose first stages agree on good states, and whose continuations agree on good inputs
and outputs and keep bad states bad, agree on good outputs. -/
theorem bind_apply_eq_of_good {α β σ : Type*} {bad : σ → Prop} {p₁ p₂ : PMF (α × σ)}
    {f₁ f₂ : α × σ → PMF (β × σ)} (hp : ∀ x, ¬bad x.2 → p₁ x = p₂ x)
    (hf : ∀ x, ¬bad x.2 → ∀ y, ¬bad y.2 → f₁ x y = f₂ x y)
    (h₁ : ∀ x, bad x.2 → ∀ y ∈ (f₁ x).support, bad y.2)
    (h₂ : ∀ x, bad x.2 → ∀ y ∈ (f₂ x).support, bad y.2) (y : β × σ) (hy : ¬bad y.2) :
    (p₁.bind f₁) y = (p₂.bind f₂) y := by
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : bad x.2
  · simp [(PMF.apply_eq_zero_iff ..).mpr fun hm => hy (h₁ x hx y hm),
      (PMF.apply_eq_zero_iff ..).mpr fun hm => hy (h₂ x hx y hm)]
  · rw [hp x hx, hf x hx y hy]

/-- If the masses of `p` on `s` are a common multiple of the masses of `q`, then drawing from
`p`, keeping a draw in `s`, and otherwise drawing from `q` gives exactly `q`. -/
theorem bind_pure_or_resample_eq {α : Type*} {p q : PMF α} (s : Set α) [DecidablePred (· ∈ s)]
    {c : ℝ≥0∞} (h : ∀ a, s.indicator p a = c * q a) :
    p.bind (fun a => if a ∈ s then PMF.pure a else q) = q := by
  classical
  have hmass : c + p.toOuterMeasure sᶜ = 1 := by
    rw [← toOuterMeasure_add_compl_ennreal p s]
    congr 1
    simp only [PMF.toOuterMeasure_apply, h, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
  ext b
  rw [PMF.bind_apply, ← one_mul (q b), ← hmass, add_mul, ← h b, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_mul_right, ← tsum_ite_eq' b (s.indicator p), ← tsum_add]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s <;> by_cases hba : b = a <;> simp [ha, hba, PMF.pure_apply]

end Cslib.Probability.PMF
