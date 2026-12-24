/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Potential
public import CslibFrontier.Foundations.Computability.WordRewrite
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Monoid.Lex
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Relation

/-!
# Simple temporal networks with uncertainty

A simple temporal network with uncertainty (STNU) is a simple temporal network some of whose
time-points are not chosen by the agent: a *contingent link* from an activation `A` to a contingent
time-point `C` takes a duration between two bounds, and the agent observes it when `C` happens. The
network is *dynamically controllable* if the other, *executable*, time-points can be executed so
that every requirement is met whatever the durations turn out to be, each decision depending only
on what was observed before it.

This module holds the definitions: the network (`STNU`), strategies and dynamic controllability,
the labelled distance graph, the edge-generation rules, and semi-reducible negative loops
(`STNU.HasSRNLoop`). `STNU.isDynamicallyControllable_iff_not_hasSRNLoop`, in `Controllability`, says
that the two notions are complementary.

## Relation to the source

The definitions are those of [Hunsberger2016][Hunsberger2016]: Definition 4 (`STNU`,
`STNU.WellFormed`), 5 (`STNU.IsSituation`), 8 and 9 (`STNU.IsViable`), 10 (`STNU.history`), 11
(`STNU.IsDynamic`), 12 (`STNU.IsDynamicallyControllable`) and 24 (`STNU.HasEdge`), Table 1
(`STNU.Rule`), and Definitions 25 (`STNU.Transforms`), 27 (`STNU.IsSemiReducible`) and 28
(`STNU.HasSRNLoop`). They differ as follows.

* Times and bounds lie in a linearly ordered commutative group instead of the reals.
* The bounds of a link may be equal, where the source has `x < y`.
* There may be no time-points at all.
* The requirements are a matrix, so there is one bound for each ordered pair of time-points, and
  `⊤` where there is none.
* `STNU.Rule` does not ask that a lower-case edge be the edge of its link, or that the upper-case
  edge in label removal end at the activation of its link. On a path that comes from the graph of
  the network both always hold, since lower-case edges are never generated and a generated
  upper-case edge keeps its target. So this makes no difference to `STNU.HasSRNLoop`.

By default the agent reacts strictly after what it observes, as in the source. The definitions take
a `Reaction`, whose other value lets the agent react at once. They are then those of
[CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018], Section 2.1 and Table 1: `<` becomes `≤` in
`STNU.history`, and the rules have the guard `w < 0` instead of `w ≤ 0` and no conditions on
endpoints, except that the two links in the cross case differ. That variant is due to
[Morris2006][Morris2006]. If a link can have duration `0`, an action can then depend on its own
effect. `STNU.IsCausallyControllable` avoids this by an order of the events at one time, as
[CairoCominRizzi2016][CairoCominRizzi2016] do for conditional networks. `InstantaneousReaction`
says when it makes a difference.

`STNU.IsDynamicallyControllableOn` restricts the situations that can occur, as in
[CairoRizzi2017][CairoRizzi2017], Section 2. `ExtremeDurations` shows that this makes no difference
for the sets of their Definition 2 (`STNU.IsExtremalClosed`), if they are not empty.
`STNU.IsDynamicallyControllableRevealing` also lets the agent learn a duration before the link ends.
Their Definition 3 is the case in which it does so when the least duration has passed.

## References

* [Hunsberger, *Efficient execution of dynamically controllable simple temporal networks with
  uncertainty*][Hunsberger2016], Section 2.
* [Cairo, Hunsberger and Rizzi, *Faster Dynamic Controllability Checking for Simple Temporal
  Networks with Uncertainty*][CairoHunsbergerRizzi2018], Section 2, on instantaneous reaction.
* [Morris, *A Structural Characterization of Temporal Dynamic Controllability*][Morris2006],
  Section 2.3, on instantaneous reaction.
* [Cairo, Comin and Rizzi, *Instantaneous Reaction-Time in Dynamic-Consistency Checking of
  Conditional Simple Temporal Networks*][CairoCominRizzi2016], Definitions 14-16 of the extended
  version, on the order within an instant.
* [Cairo and Rizzi, *Dynamic Controllability Made Simple*][CairoRizzi2017], Definitions 2
  and 3, on restricted sets of situations and durations that are revealed early.
-/

@[expose] public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

/-- A simple temporal network with uncertainty (STNU). -/
structure STNU (V K G : Type*) where
  /-- The requirements, as a distance matrix: `req i j = w` is the constraint `t j ≤ t i + w`,
  and `⊤` constrains nothing. -/
  req : V → V → WithTop G
  /-- The activation time-point of a contingent link. -/
  act : K → V
  /-- The contingent time-point of a contingent link. -/
  tgt : K → V
  /-- The least duration of a contingent link. -/
  lower : K → G
  /-- The greatest duration of a contingent link. -/
  upper : K → G

namespace STNU

variable {V K G : Type*}

/-- A time-point that ends a contingent link. The others are *executable*. -/
def IsContingent (N : STNU V K G) (x : V) : Prop := ∃ k, N.tgt k = x

/-- Durations are positive, their bounds are in order, and distinct links have distinct
contingent time-points. The activation of a link may itself be contingent. -/
structure WellFormed [Zero G] [Preorder G] (N : STNU V K G) : Prop where
  lower_pos : ∀ k, 0 < N.lower k
  lower_le_upper : ∀ k, N.lower k ≤ N.upper k
  tgt_injective : Function.Injective N.tgt

/-- Durations are nonnegative, their bounds are in order, no link has greatest duration `0`, and
distinct links have distinct contingent time-points. -/
structure WeaklyWellFormed [Zero G] [Preorder G] (N : STNU V K G) : Prop where
  lower_nonneg : ∀ k, 0 ≤ N.lower k
  lower_le_upper : ∀ k, N.lower k ≤ N.upper k
  upper_pos : ∀ k, 0 < N.upper k
  tgt_injective : Function.Injective N.tgt

theorem WellFormed.weaklyWellFormed [Zero G] [Preorder G] {N : STNU V K G} (hN : N.WellFormed) :
    N.WeaklyWellFormed where
  lower_nonneg k := (hN.lower_pos k).le
  lower_le_upper := hN.lower_le_upper
  upper_pos k := (hN.lower_pos k).trans_le (hN.lower_le_upper k)
  tgt_injective := hN.tgt_injective

/-! ### Dynamic controllability -/

/-- When the agent can act on an observation: strictly after it, or already at the same time. -/
inductive Reaction
  /-- Actions depend on what happened strictly before them. -/
  | delayed
  /-- Actions depend on what happened before them or at the same time. -/
  | instantaneous

/-- What happens at time `s` is known to an action at time `t`. -/
def Reaction.Seen [LE G] [LT G] : Reaction → G → G → Prop
  | .delayed, s, t => s < t
  | .instantaneous, s, t => s ≤ t

@[simp] theorem Reaction.seen_delayed [LE G] [LT G] {s t : G} :
    Reaction.delayed.Seen s t ↔ s < t := Iff.rfl

@[simp] theorem Reaction.seen_instantaneous [LE G] [LT G] {s t : G} :
    Reaction.instantaneous.Seen s t ↔ s ≤ t := Iff.rfl

/-- A situation gives every contingent link a duration within its bounds. -/
def IsSituation [LE G] (N : STNU V K G) (ω : K → G) : Prop :=
  ∀ k, N.lower k ≤ ω k ∧ ω k ≤ N.upper k

/-- A strategy assigns a schedule to each situation. This one is *viable*: its schedules give
every contingent link its duration and meet every requirement. -/
structure IsViable [Add G] [LE G] (N : STNU V K G) (σ : (K → G) → V → G) : Prop where
  follows : ∀ ω, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k
  meets : ∀ ω, N.IsSituation ω → ∀ i j, (σ ω j : WithTop G) ≤ σ ω i + N.req i j

/-- The durations known at time `t` in a schedule: those of the links that end before `t`, or by
`t` if reaction is instantaneous. -/
def history [Sub G] [LE G] [LT G] (N : STNU V K G) (s : V → G) (t : G)
    (r : Reaction := .delayed) : Set (K × G) :=
  {p | r.Seen (s (N.tgt p.1)) t ∧ s (N.tgt p.1) - s (N.act p.1) = p.2}

/-- A strategy is *dynamic* if the time it gives an executable time-point depends only on the
durations known at that time. -/
def IsDynamic [Sub G] [LE G] [LT G] (N : STNU V K G) (σ : (K → G) → V → G)
    (r : Reaction := .delayed) : Prop :=
  ∀ ω₁ ω₂, N.IsSituation ω₁ → N.IsSituation ω₂ → ∀ x, ¬ N.IsContingent x →
    N.history (σ ω₁) (σ ω₁ x) r = N.history (σ ω₂) (σ ω₁ x) r → σ ω₁ x = σ ω₂ x

/-- A network is *dynamically controllable* if it has a viable dynamic strategy. -/
def IsDynamicallyControllable [Add G] [Sub G] [LE G] [LT G] (N : STNU V K G)
    (r : Reaction := .delayed) : Prop :=
  ∃ σ, N.IsViable σ ∧ N.IsDynamic σ r

/-! ### Restricted durations -/

/-- A strategy is viable on a set `Ω` of situations: `IsViable`, but only the situations in `Ω`
count. -/
structure IsViableOn [Add G] [LE G] (N : STNU V K G) (Ω : Set (K → G)) (σ : (K → G) → V → G) :
    Prop where
  follows : ∀ ω ∈ Ω, ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k
  meets : ∀ ω ∈ Ω, ∀ i j, (σ ω j : WithTop G) ≤ σ ω i + N.req i j

/-- A strategy is dynamic on a set `Ω` of situations: `IsDynamic`, but only the situations in `Ω`
count. -/
def IsDynamicOn [Sub G] [LE G] [LT G] (N : STNU V K G) (Ω : Set (K → G)) (σ : (K → G) → V → G)
    (r : Reaction := .delayed) : Prop :=
  ∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ∀ x, ¬ N.IsContingent x →
    N.history (σ ω₁) (σ ω₁ x) r = N.history (σ ω₂) (σ ω₁ x) r → σ ω₁ x = σ ω₂ x

/-- A network is dynamically controllable on a set `Ω` of situations if it has a strategy that is
viable and dynamic when the durations are known to form a situation in `Ω`. -/
def IsDynamicallyControllableOn [Add G] [Sub G] [LE G] [LT G] (N : STNU V K G) (Ω : Set (K → G))
    (r : Reaction := .delayed) : Prop :=
  ∃ σ, N.IsViableOn Ω σ ∧ N.IsDynamicOn Ω σ r

/-- The durations known at time `t` in a schedule if the duration `d` of a link `k` is revealed
`ρ k d` after the activation of the link, which may be before its end. In a commutative
group this is `history` if `ρ k d = d`. -/
def revealedHistory [Add G] [Sub G] [LE G] [LT G] (N : STNU V K G) (ρ : K → G → G) (s : V → G)
    (t : G) (r : Reaction := .delayed) : Set (K × G) :=
  {p | r.Seen (s (N.act p.1) + ρ p.1 p.2) t ∧ s (N.tgt p.1) - s (N.act p.1) = p.2}

/-- A strategy is dynamic on a set `Ω` of situations if durations are revealed at the times `ρ`:
each executable time-point has a time that depends only on the durations revealed by then. For the
least duration `ρ k d = N.lower k` this is Definition 3 of [CairoRizzi2017][CairoRizzi2017]. -/
def IsDynamicRevealing [Add G] [Sub G] [LE G] [LT G] (N : STNU V K G) (ρ : K → G → G)
    (Ω : Set (K → G)) (σ : (K → G) → V → G) (r : Reaction := .delayed) : Prop :=
  ∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ∀ x, ¬ N.IsContingent x →
    N.revealedHistory ρ (σ ω₁) (σ ω₁ x) r = N.revealedHistory ρ (σ ω₂) (σ ω₁ x) r →
      σ ω₁ x = σ ω₂ x

/-- A network is dynamically controllable on a set `Ω` of situations, with durations revealed at
the times `ρ`, if it has a strategy that is viable on `Ω` and dynamic for these times. -/
def IsDynamicallyControllableRevealing [Add G] [Sub G] [LE G] [LT G] (N : STNU V K G)
    (ρ : K → G → G) (Ω : Set (K → G)) (r : Reaction := .delayed) : Prop :=
  ∃ σ, N.IsViableOn Ω σ ∧ N.IsDynamicRevealing ρ Ω σ r

/-- A set of situations is *extremal-closed* if in each of them any one duration can be replaced by
the least or the greatest duration of its link ([CairoRizzi2017][CairoRizzi2017],
Definition 2). -/
structure IsExtremalClosed [LE G] [DecidableEq K] (N : STNU V K G) (Ω : Set (K → G)) : Prop where
  isSituation : ∀ ω ∈ Ω, N.IsSituation ω
  update_lower : ∀ ω ∈ Ω, ∀ k, Function.update ω k (N.lower k) ∈ Ω
  update_upper : ∀ ω ∈ Ω, ∀ k, Function.update ω k (N.upper k) ∈ Ω

/-- The set of all situations is extremal-closed. -/
theorem isExtremalClosed_setOf_isSituation [Preorder G] [DecidableEq K] {N : STNU V K G} :
    N.IsExtremalClosed {ω | N.IsSituation ω} where
  isSituation _ hω := hω
  update_lower ω hω k :=
    (Function.forall_update_iff ω fun k d => N.lower k ≤ d ∧ d ≤ N.upper k).mpr
      ⟨⟨le_rfl, (hω k).1.trans (hω k).2⟩, fun j _ => hω j⟩
  update_upper ω hω k :=
    (Function.forall_update_iff ω fun k d => N.lower k ≤ d ∧ d ≤ N.upper k).mpr
      ⟨⟨(hω k).1.trans (hω k).2, le_rfl⟩, fun j _ => hω j⟩

/-- Fewer situations are easier. -/
theorem IsDynamicallyControllableOn.mono [Add G] [Sub G] [LE G] [LT G] {N : STNU V K G}
    {Ω Ω' : Set (K → G)} {r : Reaction} (h : N.IsDynamicallyControllableOn Ω r) (hΩ : Ω' ⊆ Ω) :
    N.IsDynamicallyControllableOn Ω' r :=
  let ⟨σ, hv, hd⟩ := h
  ⟨σ, ⟨fun ω hω => hv.follows ω (hΩ hω), fun ω hω => hv.meets ω (hΩ hω)⟩,
    fun ω₁ h₁ ω₂ h₂ => hd ω₁ (hΩ h₁) ω₂ (hΩ h₂)⟩

/-- On the set of all situations this is dynamic controllability. -/
theorem isDynamicallyControllableOn_setOf_isSituation [Add G] [Sub G] [LE G] [LT G]
    {N : STNU V K G} {r : Reaction} :
    N.IsDynamicallyControllableOn {ω | N.IsSituation ω} r ↔ N.IsDynamicallyControllable r :=
  exists_congr fun _ => and_congr ⟨fun h => ⟨h.follows, h.meets⟩, fun h => ⟨h.follows, h.meets⟩⟩
    ⟨fun h ω₁ ω₂ h₁ h₂ => h ω₁ h₁ ω₂ h₂, fun h ω₁ h₁ ω₂ h₂ => h ω₁ ω₂ h₁ h₂⟩

/-! ### Causal controllability -/

/-- A duration in ranked time, where the events of one instant have ranks: a duration of `0` takes
one rank. -/
def rankedDuration [Zero G] [DecidableEq G] (d : G) : G ×ₗ ℤ := toLex (d, if d = 0 then 1 else 0)

/-- Ranked durations are positive. -/
theorem rankedDuration_pos [Zero G] [LinearOrder G] {d : G} (h : 0 ≤ d) :
    0 < rankedDuration d := by
  rcases h.lt_or_eq with h | rfl
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl, by simp⟩)

/-- A longer duration has a longer ranked duration. -/
theorem rankedDuration_mono [Zero G] [LinearOrder G] : Monotone (rankedDuration (G := G)) := by
  intro a b h
  rcases h.lt_or_eq with h | rfl
  · exact Prod.Lex.toLex_le_toLex.mpr (.inl h)
  · exact le_rfl

/-- A strategy is *causal* if it reacts at once to what happened before. It gives every time-point a
time and a rank, which orders the events of one instant. -/
structure IsCausal [AddCommGroup G] [LinearOrder G] (N : STNU V K G)
    (σ : (K → G) → V → G ×ₗ ℤ) : Prop where
  /-- A link of duration `0` ends at its activation time, one rank later. Any other link ends with
  the rank of its activation. -/
  follows : ∀ ω, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + rankedDuration (ω k)
  /-- Requirements restrict the times only. -/
  meets : ∀ ω, N.IsSituation ω → ∀ i j,
    ((ofLex (σ ω j)).1 : WithTop G) ≤ (ofLex (σ ω i)).1 + N.req i j
  /-- An executable time-point depends on the durations of the links that end before it, at an
  earlier time or at the same time with a smaller rank. -/
  dynamic : ∀ ω₁ ω₂, N.IsSituation ω₁ → N.IsSituation ω₂ → ∀ x, ¬ N.IsContingent x →
    {p : K × G | σ ω₁ (N.tgt p.1) < σ ω₁ x ∧ ω₁ p.1 = p.2} =
      {p | σ ω₂ (N.tgt p.1) < σ ω₁ x ∧ ω₂ p.1 = p.2} → σ ω₁ x = σ ω₂ x

/-- A network is *causally controllable* if it has a causal strategy. -/
def IsCausallyControllable [AddCommGroup G] [LinearOrder G] (N : STNU V K G) : Prop :=
  ∃ σ, N.IsCausal σ

/-! ### The labelled distance graph -/

/-- The label of an edge: none, or the lower-case or upper-case label of a contingent link. -/
inductive Label (K : Type*)
  /-- An ordinary edge. -/
  | ordinary
  /-- A lower-case edge: the link `k` may take its least duration. -/
  | lower (k : K)
  /-- An upper-case edge: the link `k` may take its greatest duration. -/
  | upper (k : K)

/-- A labelled edge. -/
structure Edge (V K G : Type*) where
  /-- The source. -/
  src : V
  /-- The label. -/
  label : Label K
  /-- The length. -/
  weight : G
  /-- The target. -/
  dst : V

/-- All labelled edges, as a graph. -/
def edgeGraph (V K G : Type*) : ArcGraph V (Edge V K G) G := ⟨Edge.src, Edge.dst, Edge.weight⟩

/-- The edges of the graph of a network: one for each requirement, and for each contingent link
from `A` to `C` with bounds `x` and `y` a lower-case edge `A → C` of length `x` and an upper-case
edge `C → A` of length `-y`. -/
inductive HasEdge [Neg G] (N : STNU V K G) : Edge V K G → Prop
  | requirement {i j : V} {w : G} (h : N.req i j = w) : N.HasEdge ⟨i, .ordinary, w, j⟩
  | lower (k : K) : N.HasEdge ⟨N.act k, .lower k, N.lower k, N.tgt k⟩
  | upper (k : K) : N.HasEdge ⟨N.tgt k, .upper k, -N.upper k, N.act k⟩

/-- The lengths of the edges that a lower-case edge composes with. -/
def Reaction.Guard [Zero G] [LE G] [LT G] : Reaction → G → Prop
  | .delayed, w => w ≤ 0
  | .instantaneous, w => w < 0

/-- The edge-generation rules: `N.Rule r es e` if the consecutive edges `es` generate `e`. -/
inductive Rule [AddGroup G] [LE G] [LT G] (N : STNU V K G) (r : Reaction) :
    List (Edge V K G) → Edge V K G → Prop
  | noCase (d e f : V) (v w : G) :
      N.Rule r [⟨d, .ordinary, v, e⟩, ⟨e, .ordinary, w, f⟩] ⟨d, .ordinary, v + w, f⟩
  | upperCase (d e f : V) (v w : G) (k : K) (hd : r = .delayed → d ≠ N.tgt k) :
      N.Rule r [⟨d, .ordinary, v, e⟩, ⟨e, .upper k, w, f⟩] ⟨d, .upper k, v + w, f⟩
  | lowerCase (a c f : V) (v w : G) (k : K) (hw : r.Guard w)
      (hf : r = .delayed → c ≠ f) :
      N.Rule r [⟨a, .lower k, v, c⟩, ⟨c, .ordinary, w, f⟩] ⟨a, .ordinary, v + w, f⟩
  | crossCase (a c f : V) (v w : G) (k j : K) (hw : r.Guard w) (hj : N.tgt j ≠ c)
      (hf : r = .delayed → c ≠ f) :
      N.Rule r [⟨a, .lower k, v, c⟩, ⟨c, .upper j, w, f⟩] ⟨a, .upper j, v + w, f⟩
  | labelRemoval (d a : V) (z : G) (k : K) (hz : -N.lower k ≤ z) :
      N.Rule r [⟨d, .upper k, z, a⟩] ⟨d, .ordinary, z, a⟩

/-- One transformation of a path: some consecutive edges are replaced by the edge that they
generate. This is one step of word rewriting, with the edge-generation rules as its rules. -/
def Transforms [AddGroup G] [LE G] [LT G] (N : STNU V K G) (r : Reaction) :
    List (Edge V K G) → List (Edge V K G) → Prop :=
  PostCorrespondence.Rewrites fun d => ∃ e, d.bottom = [e] ∧ N.Rule r d.top e

/-- A path is *semi-reducible* if it transforms into a path without lower-case edges. -/
def IsSemiReducible [AddGroup G] [LE G] [LT G] (N : STNU V K G) (es : List (Edge V K G))
    (r : Reaction := .delayed) : Prop :=
  ∃ es', Relation.ReflTransGen (N.Transforms r) es es' ∧ ∀ e ∈ es', ∀ k, e.label ≠ .lower k

/-- The graph of the network has a semi-reducible loop of negative length. -/
def HasSRNLoop [AddCommGroup G] [LE G] [LT G] (N : STNU V K G)
    (r : Reaction := .delayed) : Prop :=
  ∃ u es, (edgeGraph V K G).IsWalk N.HasEdge u u es ∧ N.IsSemiReducible es r ∧
    (edgeGraph V K G).walkWeight es < 0

section

variable [AddCommGroup G] [LE G] [LT G] {N : STNU V K G} {r : Reaction}

/-- In a viable strategy, the durations observed are those of the situation. -/
theorem IsViable.mem_history {σ : (K → G) → V → G} (h : N.IsViable σ) {ω : K → G}
    (hω : N.IsSituation ω) {k : K} {d t : G} :
    (k, d) ∈ N.history (σ ω) t r ↔ r.Seen (σ ω (N.tgt k)) t ∧ ω k = d := by
  simp [history, h.follows ω hω k]

/-- Rules preserve the endpoints and the length of a path. -/
private theorem Rule.isWalk {es : List (Edge V K G)} {e : Edge V K G} (h : N.Rule r es e) {u v : V}
    {bs : List (Edge V K G)} (hw : (edgeGraph V K G).IsWalk (fun _ => True) u v (es ++ bs)) :
    (edgeGraph V K G).IsWalk (fun _ => True) u v (e :: bs) ∧
      (edgeGraph V K G).walkWeight es = e.weight := by
  cases h <;>
    simp_all [ArcGraph.IsWalk, ArcGraph.walkWeight, edgeGraph]

omit [AddCommGroup G] in
/-- A property of edges that the rules preserve is preserved by transformations. -/
theorem Transforms.forall_mem [AddGroup G] {P : Edge V K G → Prop}
    (hP : ∀ {es e}, N.Rule r es e → (∀ e ∈ es, P e) → P e) {es es' : List (Edge V K G)}
    (h : N.Transforms r es es') (hes : ∀ e ∈ es, P e) : ∀ e ∈ es', P e := by
  obtain ⟨as, ⟨es, _⟩, bs, ⟨e, rfl, hr⟩, rfl, rfl⟩ := h
  simp only [List.mem_append, List.mem_singleton] at hes ⊢
  rintro e' ((he | rfl) | he)
  · exact hes _ (.inl (.inl he))
  · exact hP hr fun e he => hes e (.inl (.inr he))
  · exact hes _ (.inr he)

/-- Transformations preserve the endpoints and the length of a path. -/
theorem Transforms.isWalk {es es' : List (Edge V K G)} (h : N.Transforms r es es') {u v : V}
    (hw : (edgeGraph V K G).IsWalk (fun _ => True) u v es) :
    (edgeGraph V K G).IsWalk (fun _ => True) u v es' ∧
      (edgeGraph V K G).walkWeight es' = (edgeGraph V K G).walkWeight es := by
  obtain ⟨as, ⟨es, _⟩, bs, ⟨e, rfl, hr⟩, rfl, rfl⟩ := h
  simp only [List.append_assoc, List.singleton_append] at hw hr ⊢
  induction as generalizing u with
  | nil =>
    have := hr.isWalk hw
    exact ⟨this.1, by simp only [List.nil_append, ArcGraph.walkWeight_append,
      ArcGraph.walkWeight_cons, this.2]; rfl⟩
  | cons a as ih =>
    obtain ⟨h1, h2, h3⟩ := hw
    have := ih h3
    exact ⟨⟨h1, h2, this.1⟩, by simpa using this.2⟩

/-- Any number of transformations preserve the endpoints and the length of a path, and a property of
its edges that the rules preserve. -/
theorem isWalk_of_reflTransGen_transforms {P : Edge V K G → Prop}
    (hP : ∀ {es e}, N.Rule r es e → (∀ e ∈ es, P e) → P e) {es es' : List (Edge V K G)}
    (h : Relation.ReflTransGen (N.Transforms r) es es') {u v : V}
    (hw : (edgeGraph V K G).IsWalk P u v es) :
    (edgeGraph V K G).IsWalk (fun _ => True) u v es' ∧
      (edgeGraph V K G).walkWeight es' = (edgeGraph V K G).walkWeight es ∧ ∀ e ∈ es', P e := by
  induction h with
  | refl => exact ⟨hw.mono fun _ _ => trivial, rfl, fun e he => hw.mem e he⟩
  | tail _ h ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    exact ⟨(h.isWalk h₁).1, (h.isWalk h₁).2.trans h₂, h.forall_mem hP h₃⟩

end

end STNU

end Cslib.Algorithms.TemporalNetworks
