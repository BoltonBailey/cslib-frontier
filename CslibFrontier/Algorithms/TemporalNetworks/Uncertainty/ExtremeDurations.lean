/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Controllability
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.InstantaneousReaction
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Soundness
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation

/-!
# Only the least and the greatest durations matter

A network is dynamically controllable if it is when every contingent link is known to take its least
or its greatest duration. So nothing is gained by knowing that the durations in between do not
occur.

More generally, the durations may be known to form a situation in a set `Ω`. If `Ω` is not empty and
is *extremal-closed* (`STNU.IsExtremalClosed`: any one duration can be replaced by the least or the
greatest one of its link), then `Ω` makes no difference.

The proof uses the fundamental theorem. The rules are sound already for the situations in `Ω`,
because each changes one duration at a time to the least or the greatest value. So a strategy for
`Ω` rules out a semi-reducible negative loop, and without such a loop there is a strategy for all
situations.

## Relation to the source

This is the second half of Corollary 14 of [CairoRizzi2017][CairoRizzi2017], with the condition on
`Ω` from their Definition 2. As there (Section 2), `Ω` is not empty: on the empty set every network
is controllable. It differs as follows.

* The corollary is about the least and the greatest durations only. The source's Lemma 6 covers
  every extremal-closed `Ω`, and so does the theorem here.
* The source's Theorem 12 is for networks with a fixed time horizon (*upper-bounded*). No horizon
  is needed here.
* The source has delayed reaction. The theorem holds for both values of `Reaction`.
* Times lie in any linearly ordered commutative group, instead of the reals.
* The source uses its own rules and a strategy that acts as late as possible. The proof here goes
  through the edge-generation rules of `STNU.Rule` and the theorems on `STNU.HasSRNLoop`.
* The first half of the corollary is not covered: that it makes no difference if a duration is
  already revealed when the least duration has passed.

Least durations are positive, as in the source. With instantaneous reaction this is needed: see the
example `overlap` in `BackPropagation`.

## Main results

* `STNU.isDynamicallyControllableOn_iff`: an extremal-closed set of situations that is not empty
  makes no difference to dynamic controllability.
* `STNU.isDynamicallyControllableOn_extremes_iff`: in particular, it is enough to control the
  situations in which every duration is least or greatest.

## References

* [Cairo and Rizzi, *Dynamic Controllability Made Simple*][CairoRizzi2017], Definition 2, Lemma 6
  and Corollary 14.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable {N : STNU V K G} {Ω : Set (K → G)} {r : Reaction}

/-- **Only extreme durations matter**: if the durations are known to form a situation in a set that
is extremal-closed ([CairoRizzi2017][CairoRizzi2017], Definition 2) and not empty, this does not
make the network easier to control. This generalizes the second half of their Corollary 14, which is
`isDynamicallyControllableOn_extremes_iff`. -/
theorem isDynamicallyControllableOn_iff [Finite V] [DecidableEq K] (hN : N.WellFormed)
    (hΩ : N.IsExtremalClosed Ω) (hne : Ω.Nonempty) :
    N.IsDynamicallyControllableOn Ω r ↔ N.IsDynamicallyControllable r := by
  refine ⟨fun h => ?_, fun h =>
    (isDynamicallyControllableOn_setOf_isSituation.mpr h).mono hΩ.isSituation⟩
  have hloop : ¬ N.HasSRNLoop r := fun hl =>
    not_isDynamicallyControllableOn_of_hasSRNLoop hN hΩ hne hl h
  cases r with
  | delayed => exact (isDynamicallyControllable_iff_not_hasSRNLoop hN).mpr hloop
  | instantaneous => exact (isDynamicallyControllable_instantaneous_iff hN).mpr hloop

omit [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] in
/-- The situations in which every duration is least or greatest form an extremal-closed set. -/
theorem isExtremalClosed_extremes [Preorder G] [DecidableEq K]
    (h : ∀ k, N.lower k ≤ N.upper k) :
    N.IsExtremalClosed {ω | ∀ k, ω k = N.lower k ∨ ω k = N.upper k} where
  isSituation ω hω k := by rcases hω k with e | e <;> simp [e, h k]
  update_lower ω hω k :=
    (Function.forall_update_iff ω fun k d => d = N.lower k ∨ d = N.upper k).mpr
      ⟨.inl rfl, fun j _ => hω j⟩
  update_upper ω hω k :=
    (Function.forall_update_iff ω fun k d => d = N.lower k ∨ d = N.upper k).mpr
      ⟨.inr rfl, fun j _ => hω j⟩

/-- **It is enough to control the least and the greatest durations**: a network is dynamically
controllable if and only if it is when every link is known to take one of these two
([CairoRizzi2017][CairoRizzi2017], Corollary 14, second half). -/
theorem isDynamicallyControllableOn_extremes_iff [Finite V] (hN : N.WellFormed) :
    N.IsDynamicallyControllableOn {ω | ∀ k, ω k = N.lower k ∨ ω k = N.upper k} r ↔
      N.IsDynamicallyControllable r := by
  classical
  exact isDynamicallyControllableOn_iff hN (isExtremalClosed_extremes hN.lower_le_upper)
    ⟨N.lower, fun _ => .inl rfl⟩

/-! ### Examples -/

/-- A link from `0` to `1` of duration 1 to 3, and `2` comes exactly 1 before `1`. -/
private def announce : STNU (Fin 3) (Fin 1) ℤ where
  req := ![![⊤, ⊤, ⊤], ![⊤, ⊤, (-1 : ℤ)], ![⊤, (1 : ℤ), ⊤]]
  act := ![0]
  tgt := ![1]
  lower := ![1]
  upper := ![3]

private theorem announce_wellFormed : announce.WellFormed :=
  ⟨by decide, by decide, by decide⟩

/-- The end of the link must be announced before it is seen, so this network is not
controllable. Hence it is not if only the durations 1 and 3 can occur. -/
private example : ¬ announce.IsDynamicallyControllableOn
    {ω | ∀ k, ω k = announce.lower k ∨ ω k = announce.upper k} := by
  rw [isDynamicallyControllableOn_extremes_iff announce_wellFormed,
    isDynamicallyControllable_iff_not_hasSRNLoop announce_wellFormed, not_not]
  refine ⟨0, [⟨0, .lower 0, 1, 1⟩, ⟨1, .ordinary, -1, 2⟩, ⟨2, .ordinary, 1, 1⟩,
    ⟨1, .upper 0, -3, 0⟩], ⟨rfl, .lower (N := announce) 0, rfl, .requirement rfl,
      rfl, .requirement rfl, rfl, .upper (N := announce) 0, rfl⟩,
    ⟨[⟨0, .ordinary, 1 + -1, 2⟩, ⟨2, .ordinary, 1, 1⟩, ⟨1, .upper 0, -3, 0⟩],
      .single ⟨[], ⟨[_, _], [_]⟩, [_, _],
        ⟨_, rfl, .lowerCase _ _ _ _ _ _ (by simp [Reaction.Guard])
          fun _ => by decide⟩, rfl, rfl⟩,
      by simp⟩, ?_⟩
  simp [ArcGraph.walkWeight, edgeGraph]

/-- The set must be extremal-closed: if only the duration 2 can occur, the network is
controllable. -/
private example : announce.IsDynamicallyControllableOn {fun _ => 2} := by
  refine ⟨fun _ => ![0, 2, 1], ⟨?_, ?_⟩, fun _ _ _ _ _ _ _ => rfl⟩
  · rintro ω rfl; decide
  · rintro ω rfl; decide

/-- The set must not be empty. -/
private example : announce.IsDynamicallyControllableOn ∅ :=
  ⟨0, ⟨by simp, by simp⟩, by simp [IsDynamicOn]⟩

end Cslib.Algorithms.TemporalNetworks.STNU
