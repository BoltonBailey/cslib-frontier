/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-!
# Congruence and mapped-query helpers for `ProbOracleComp.simulate`

Convenience lemmas for comparing composed `ProbOracleComp.simulate` substitutions pointwise and
rewriting single postprocessed oracle queries without dependent-type rewriting.

## Main results

* `Cslib.ProbOracleComp.simulate_simulate_congr`: two composed substitutions agree whenever they
  agree on every query.
* `Cslib.ProbOracleComp.simulate_map_query`: substituting a single mapped query evaluates the
  handler and applies the map.
-/

public section

namespace Cslib.ProbOracleComp

universe u u' u'' u''' w

/-- Two composed oracle substitutions agree whenever they agree on every single query. -/
theorem simulate_simulate_congr
    {Q₀ : Type u} {Q₁ : Type u'} {Q₂ : Type u''} {Q₃ : Type u'''} {β : Type w}
    {S₀ : Q₀ → Type} {S₁ : Q₁ → Type} {S₂ : Q₂ → Type} {S₃ : Q₃ → Type}
    (τ₁ : (q : Q₁) → ProbOracleComp S₃ (S₁ q)) (σ₁ : (q : Q₀) → ProbOracleComp S₁ (S₀ q))
    (τ₂ : (q : Q₂) → ProbOracleComp S₃ (S₂ q)) (σ₂ : (q : Q₀) → ProbOracleComp S₂ (S₀ q))
    (p : ProbOracleComp S₀ β)
    (h : ∀ q, simulate τ₁ (σ₁ q) = simulate τ₂ (σ₂ q)) :
    simulate τ₁ (simulate σ₁ p) = simulate τ₂ (simulate σ₂ p) := by
  rw [simulate_simulate, simulate_simulate, funext h]

/-- Substituting a single postprocessed query evaluates the handler and applies the map. -/
theorem simulate_map_query {Q₁ : Type u} {Q₂ : Type u'} {β : Type}
    {S₁ : Q₁ → Type} {S₂ : Q₂ → Type}
    (σ : (q : Q₁) → ProbOracleComp S₂ (S₁ q)) (q : Q₁) (f : S₁ q → β) :
    simulate σ (f <$> query (spec := S₁) q) = f <$> σ q :=
  (simulate_map σ f _).trans (congrArg (f <$> ·) (simulate_query σ q))

end Cslib.ProbOracleComp
