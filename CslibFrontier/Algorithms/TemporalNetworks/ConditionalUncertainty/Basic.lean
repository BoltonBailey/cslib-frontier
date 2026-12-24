/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module

-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Basic
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic

/-!
# Conditional temporal networks with uncertain durations

A conditional network (`CSTN`) in which some durations are not chosen but only observed. A
*contingent link* starts at a time-point `act k`. It ends at the time-point `tgt k`, after a
duration between `lower k` and `upper k` that becomes known when the link ends. The network is
*dynamically controllable* if there is a strategy that meets all constraints for all truth values
and durations, and that only uses what has been observed.

## Relation to the source

The definitions follow Definitions 2 and 7 to 13 of
[HunsbergerPosenato2018Complete][HunsbergerPosenato2018Complete], for streamlined networks
(Definition 4), in which time-points have no labels. They differ as follows.

* As in `CSTN`, no time is after a horizon `h`. The time-point `zero` can be an observation or the
  end of a link, but it is still at `0`.
* As in `CSTN`, there is one bound for every two time-points and label, instead of a set of
  constraints.
* Times lie in any linearly ordered commutative group, instead of the reals.
* The least and the greatest duration of a link can be equal.
* The source does not allow a link that ends at its activation time-point. Here it is allowed, but
  no strategy can give it a positive duration.
* The order of the observations agrees with their times (`CSTNU.IsDynamicOn.coherent`). In the
  source this is a separate property of strategies (Definition 10), and Definition 13 does not ask
  for it. As in `CSTN`, the order is given by distinct natural numbers instead of a permutation.

As in the source, a strategy reacts at once. The durations of the links that end at a time are
known to everything else that is executed then. The observations made at one time are ordered, and
each can only use those before it.

The links and what is known about them are those of a network with uncertainty (`STNU`), see
`CSTNU.links`.

## Main definitions

* `CSTNU`: a conditional network with contingent links.
* `CSTNU.IsDynamicallyControllable`: there is a viable dynamic strategy.
* `CSTNU.IsDynamicallyControllableOn`: the same if the durations are known to form a situation in a
  given set.

## References

* [Hunsberger and Posenato, *Sound-and-Complete Algorithms for Checking the Dynamic Controllability
  of Conditional Simple Temporal Networks with Uncertainty*][HunsbergerPosenato2018Complete]
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

/-- A conditional network on the time-points `V` with the propositions `P` and the contingent links
`K`. -/
structure CSTNU (V P K G : Type*) extends CSTN V P G where
  /-- The time-point at which a link starts. -/
  act : K → V
  /-- The time-point at which a link ends. -/
  tgt : K → V
  /-- The least duration of a link. -/
  lower : K → G
  /-- The greatest duration of a link. -/
  upper : K → G

namespace CSTNU

variable {V P K G : Type*}

/-- The contingent links alone, as a network with uncertainty that has no requirements. -/
abbrev links (N : CSTNU V P K G) : STNU V K G where
  req _ _ := ⊤
  act := N.act
  tgt := N.tgt
  lower := N.lower
  upper := N.upper

/-- The links are well-formed, every proposition has its own observation, and no observation is the
end of a link. -/
structure WellFormed [Zero G] [Preorder G] (N : CSTNU V P K G) : Prop
    extends N.links.WellFormed where
  obs_injective : Function.Injective N.obs
  obs_ne_tgt : ∀ p k, N.obs p ≠ N.tgt k

/-- A strategy for every situation. On the situations in `Ω`, it meets all constraints, all times
are between `0` and the horizon `h`, and every link has its duration. -/
structure IsViableOn [Zero G] [Add G] [LE G] (N : CSTNU V P K G) (h : G) (Ω : Set (K → G))
    (σ : (K → G) → CSTN.Strategy V P G) : Prop where
  viable : ∀ ω ∈ Ω, N.toCSTN.IsViable h (σ ω)
  follows : ∀ ω ∈ Ω, ∀ s k, (σ ω).time s (N.tgt k) = (σ ω).time s (N.act k) + ω k

/-- On the situations in `Ω`, the strategy only uses what has been observed: if another scenario and
situation have the same truth values and durations known when `x` is executed, `x` is executed there
at the same time and position. The observations are ordered, in agreement with their times. -/
structure IsDynamicOn [Sub G] [LE G] [LT G] (N : CSTNU V P K G) (Ω : Set (K → G))
    (σ : (K → G) → CSTN.Strategy V P G) : Prop where
  injective : ∀ ω ∈ Ω, ∀ s, Function.Injective ((σ ω).order s)
  coherent : ∀ ω ∈ Ω, ∀ s p q, (σ ω).time s (N.obs p) < (σ ω).time s (N.obs q) →
    (σ ω).order s p < (σ ω).order s q
  dynamic : ∀ s₁ s₂, ∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ∀ x, ¬ N.links.IsContingent x →
    N.history (σ ω₁) ((σ ω₁).time s₁ x) (N.pos (σ ω₁) s₁ x) s₁ =
      N.history (σ ω₂) ((σ ω₁).time s₁ x) (N.pos (σ ω₁) s₁ x) s₂ →
    N.links.history ((σ ω₁).time s₁) ((σ ω₁).time s₁ x) .instantaneous =
      N.links.history ((σ ω₂).time s₂) ((σ ω₁).time s₁ x) .instantaneous →
    (σ ω₂).time s₂ x = (σ ω₁).time s₁ x ∧ N.pos (σ ω₂) s₂ x = N.pos (σ ω₁) s₁ x

/-- A viable dynamic strategy exists if the durations are known to form a situation in `Ω`. -/
@[expose] def IsDynamicallyControllableOn [Zero G] [Add G] [Sub G] [LE G] [LT G]
    (N : CSTNU V P K G) (h : G) (Ω : Set (K → G)) : Prop :=
  ∃ σ, N.IsViableOn h Ω σ ∧ N.IsDynamicOn Ω σ

/-- A viable dynamic strategy exists. -/
@[expose] def IsDynamicallyControllable [Zero G] [Add G] [Sub G] [LE G] [LT G]
    (N : CSTNU V P K G) (h : G) : Prop :=
  N.IsDynamicallyControllableOn h {ω | N.links.IsSituation ω}

end CSTNU

end Cslib.Algorithms.TemporalNetworks
