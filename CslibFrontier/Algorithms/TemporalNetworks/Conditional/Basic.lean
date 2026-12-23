/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.NormNum

/-!
# Conditional temporal networks

In a conditional network some time-points are observations. Each reveals the truth value of one
proposition, and a constraint can have a label that says for which truth values it has to hold. An
execution strategy gives the times for every *scenario*, that is, for all truth values. It is
*dynamic* if it only uses what has been observed.

An observation can be used at the same time at which it is made. If several are made at one time,
the strategy says in which order. Otherwise observations at one time could depend on each other in a
circle.

Soundness of the rules in `Conditional.Propagation` only uses the third condition of `IsDynamic`.
The other two make the order one in which the observations can be made.

## Relation to the source

The definitions follow [HunsbergerPosenato2018Simpler][HunsbergerPosenato2018Simpler], Definitions
1-6 and 11-16, for the semantics of [CairoCominRizzi2016][CairoCominRizzi2016] (*π-dynamic*). The
older paper asks that the history is consistent with the other scenario, and the newer one, as here,
that the two histories are equal. As in the newer one, only constraints have labels, not
time-points. It differs as follows.

* For two time-points and a label there is one bound, instead of a set of constraints. Of finitely
  many the least one counts.
* The order of the observations is given by any different natural numbers. The source uses the
  numbers `1, ..., k`.
* No time is before that of `zero`, and a strategy has to end within a horizon `h`. In the source
  both are constraints that its algorithm adds, not a part of the definition of a viable strategy.
  The first one matters: a time-point that has to come before `zero` is allowed there, not here.
* Times lie in a linearly ordered commutative group. The source has real numbers.

## Main definitions

* `CSTN`: a conditional network.
* `CSTN.Strategy`, `CSTN.IsViable`, `CSTN.IsDynamic`: execution strategies.
* `CSTN.IsDynamicallyConsistent`: there is a viable dynamic strategy.

## Main results

* `CSTN.IsDynamic.time_eq`: a dynamic strategy executes a time-point at the same time in two
  scenarios that agree on everything observed before it.

## References

* [Hunsberger and Posenato, *Simpler and Faster Algorithm for Checking the Dynamic Consistency of
  Conditional Simple Temporal Networks*][HunsbergerPosenato2018Simpler], Definitions 1-6 and 11-16.
* [Cairo, Comin and Rizzi, *Instantaneous Reaction-Time in Dynamic-Consistency Checking of
  Conditional Simple Temporal Networks*][CairoCominRizzi2016].
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

/-- A conditional network on the time-points `V` with the propositions `P`. A *label* is a partial
truth assignment `P → Option Bool`. -/
structure CSTN (V P G : Type*) where
  /-- The time-point that is executed at time `0`. -/
  zero : V
  /-- `obs p` is the time-point that reveals the truth value of `p`. -/
  obs : P → V
  /-- The time of `y` is at most `con x y l` later than that of `x` in every scenario that satisfies
  the label `l`. -/
  con : V → V → (P → Option Bool) → WithTop G

namespace CSTN

variable {V P G : Type*}

/-- The scenario `s` satisfies the label `l`. -/
@[expose] def Sat (s : P → Bool) (l : P → Option Bool) : Prop := ∀ p b, l p = some b → s p = b

/-- Times for every scenario, and an order of the observations. -/
structure Strategy (V P G : Type*) where
  /-- The time of each time-point. -/
  time : (P → Bool) → V → G
  /-- The place of each observation in the order in which they are made. -/
  order : (P → Bool) → P → ℕ

/-- The position of `x` in the order of the observations. It is `⊤` if `x` is not an observation, so
that `x` can use everything observed at the same time. -/
@[expose] noncomputable def pos (N : CSTN V P G) (σ : Strategy V P G) (s : P → Bool) (x : V) : ℕ∞ :=
  ⨅ (p) (_ : N.obs p = x), (σ.order s p : ℕ∞)

/-- In the scenario `s`, `p` is observed before the time `t` and the position `d`. -/
@[expose] def Before [LE G] (N : CSTN V P G) (σ : Strategy V P G) (t : G) (d : ℕ∞) (s : P → Bool)
    (p : P) : Prop :=
  σ.time s (N.obs p) ≤ t ∧ (σ.order s p : ℕ∞) < d

/-- What has been observed before the time `t` and the position `d`. -/
@[expose] def history [LE G] (N : CSTN V P G) (σ : Strategy V P G) (t : G) (d : ℕ∞)
    (s : P → Bool) : Set (P × Bool) :=
  {q | q.2 = s q.1 ∧ N.Before σ t d s q.1}

/-- The strategy meets all constraints, and all times are between `0` and the horizon `h`. -/
structure IsViable [Zero G] [Add G] [LE G] (N : CSTN V P G) (h : G) (σ : Strategy V P G) :
    Prop where
  zero : ∀ s, σ.time s N.zero = 0
  nonneg : ∀ s x, 0 ≤ σ.time s x
  le : ∀ s x, σ.time s x ≤ h
  meets : ∀ s x y l, Sat s l → (σ.time s y : WithTop G) ≤ σ.time s x + N.con x y l

/-- The strategy only uses what has been observed: if another scenario has the same history when
`x` is executed, `x` is executed there at the same time and position. The order of the observations
agrees with their times. -/
structure IsDynamic [LE G] [LT G] (N : CSTN V P G) (σ : Strategy V P G) : Prop where
  injective : ∀ s, Function.Injective (σ.order s)
  coherent : ∀ s p q, σ.time s (N.obs p) < σ.time s (N.obs q) → σ.order s p < σ.order s q
  dynamic : ∀ s₁ s₂ x, N.history σ (σ.time s₁ x) (N.pos σ s₁ x) s₁ =
      N.history σ (σ.time s₁ x) (N.pos σ s₁ x) s₂ →
    σ.time s₂ x = σ.time s₁ x ∧ N.pos σ s₂ x = N.pos σ s₁ x

/-- A viable dynamic strategy exists. -/
@[expose] def IsDynamicallyConsistent [Zero G] [Add G] [LE G] [LT G] (N : CSTN V P G) (h : G) :
    Prop :=
  ∃ σ, N.IsViable h σ ∧ N.IsDynamic σ

variable {N : CSTN V P G} {σ : Strategy V P G}

/-- The position of an observation, if every proposition has its own. -/
theorem pos_obs (hN : Function.Injective N.obs) (s : P → Bool) (p : P) :
    N.pos σ s (N.obs p) = σ.order s p := by
  unfold pos
  refine le_antisymm (iInf₂_le (f := fun q (_ : N.obs q = N.obs p) => (σ.order s q : ℕ∞)) p rfl)
    (le_iInf₂ fun q hq => ?_)
  rw [hN hq]

variable [Preorder G]

/-- Scenarios that agree on what is observed before `t` and `d` have the same history there. -/
private theorem IsDynamic.history_eq (hN : Function.Injective N.obs) (hσ : N.IsDynamic σ)
    {s s' : P → Bool} {t : G} {d : ℕ∞} (hs : ∀ p, N.Before σ t d s p → s' p = s p) :
    N.history σ t d s = N.history σ t d s' := by
  induction d using WellFoundedLT.induction generalizing t with
  | ind d ih =>
    -- An observation before `t` and `d` is made at the same time and position in both.
    have h₁ : ∀ p, N.Before σ t d s p → σ.time s' (N.obs p) = σ.time s (N.obs p) ∧
        N.pos σ s' (N.obs p) = N.pos σ s (N.obs p) := fun p hp =>
      hσ.dynamic s s' _ <| ih _ (by rw [pos_obs hN]; exact hp.2) fun q hq =>
        hs q ⟨hq.1.trans hp.1, hq.2.trans (by rw [pos_obs hN]; exact hp.2)⟩
    have h₂ : ∀ p, N.Before σ t d s' p → σ.time s (N.obs p) = σ.time s' (N.obs p) ∧
        N.pos σ s (N.obs p) = N.pos σ s' (N.obs p) := fun p hp =>
      hσ.dynamic s' s _ <| .symm <| ih _ (by rw [pos_obs hN]; exact hp.2) fun q hq =>
        hs q ⟨hq.1.trans hp.1, hq.2.trans (by rw [pos_obs hN]; exact hp.2)⟩
    simp only [pos_obs hN] at h₁ h₂
    ext ⟨q, b⟩
    constructor
    · rintro ⟨hb, hq⟩
      exact ⟨hb.trans (hs q hq).symm, (h₁ q hq).1.trans_le hq.1, (h₁ q hq).2.trans_lt hq.2⟩
    · rintro ⟨hb, hq⟩
      have hq' : N.Before σ t d s q := ⟨(h₂ q hq).1.trans_le hq.1, (h₂ q hq).2.trans_lt hq.2⟩
      exact ⟨hb.trans (hs q hq'), hq'⟩

/-- A dynamic strategy executes `x` at the same time in two scenarios that agree on everything
observed before `x`. -/
theorem IsDynamic.time_eq (hN : Function.Injective N.obs) (hσ : N.IsDynamic σ) {s s' : P → Bool}
    {x : V} (hs : ∀ p, N.Before σ (σ.time s x) (N.pos σ s x) s p → s' p = s p) :
    σ.time s' x = σ.time s x :=
  (hσ.dynamic s s' x (hσ.history_eq hN hs)).1

/-! ### Example -/

/-- `some ()` is the observation. The other time-point, `none`, comes at `2` or later if the result
is `true`, and at `1` or earlier otherwise. -/
private def react : CSTN (Option Unit) Unit ℤ where
  zero := some ()
  obs _ := some ()
  con x y l := match x, y, l () with
    | none, some _, some true => ((-2 : ℤ) : WithTop ℤ)
    | some _, none, some false => ((1 : ℤ) : WithTop ℤ)
    | _, _, _ => ⊤

/-- Observe at `0`, then decide. -/
private example : react.IsDynamicallyConsistent 2 := by
  refine ⟨⟨fun s x => if x = none ∧ s () then 2 else 0, fun _ _ => 0⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨fun _ _ _ _ => rfl, ?_, ?_⟩⟩
  · simp [react]
  · intro s x
    dsimp only
    split_ifs <;> norm_num
  · intro s x
    dsimp only
    split_ifs <;> norm_num
  · intro s x y l hl
    have := hl ()
    rcases x with _ | _ <;> rcases y with _ | _ <;> rcases h : l () with _ | _ | _ <;>
      simp_all [react]
  · simp [react]
  · intro s₁ s₂ x hx
    rcases x with _ | _
    · have h₁ : ((), s₁ ()) ∈ react.history ⟨fun s x => if x = none ∧ s () then (2 : ℤ) else 0,
          fun _ _ => 0⟩ (if (none : Option Unit) = none ∧ s₁ () then 2 else 0)
          (react.pos ⟨fun s x => if x = none ∧ s () then (2 : ℤ) else 0, fun _ _ => 0⟩ s₁ none)
          s₁ := by
        refine ⟨rfl, ?_, ?_⟩
        · simp only [react]
          split_ifs <;> simp_all
        · simp [pos, react]
      rw [hx] at h₁
      have : s₁ () = s₂ () := h₁.1
      simp [this, pos]
    · simp [pos]

end CSTN

end Cslib.Algorithms.TemporalNetworks
