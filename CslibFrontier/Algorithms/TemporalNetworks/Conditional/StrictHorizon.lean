/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Squeeze
import Mathlib.Data.Set.Card

/-!
# A long enough horizon when observations can only be used later

Here not only the constraints of a conditional network have labels, but also its time-points: a
time-point is only executed in the scenarios that satisfy its label. A strategy is dynamic if it
only uses what has been observed at a strictly earlier time. Suppose that such a network with `n`
time-points has a viable dynamic strategy, and that no constraint has a bound below `-M`. Then it
has one with all times between `0` and `(n - 1) • M`. For `M = 0` this needs that every time-point
comes after the observations in its label.

[CairoHunsbergerPosenatoRizzi2017][CairoHunsbergerPosenatoRizzi2017] proves this with the horizon
`n * M` for rational bounds (Lemma 17), and conjectures it for real ones. Here bounds and times lie
in any linearly ordered commutative group, for example the real numbers.

The proof shortens every gap between consecutive times of a given strategy to at most `M`, as in
`Conditional.Horizon`. That module has the result for the definition in which an observation can be
used at the same time.

## Relation to the source

The definitions follow Definitions 2 and 8-14. They differ as follows.

* For two time-points and a label there is one bound, instead of a set of constraints. Of finitely
  many the least one counts.
* A constraint only has to hold if both of its time-points are executed. In a well-defined network
  of the source they are, whenever the label of the constraint is satisfied (Definition 4).
* Lemma 17 does not say that the network is well defined. Here only the second half of Definition 5
  is used (`IsObservedFirst`): a time-point with a label comes after the observations in its label.
  This is only asked for `M = 0`, where it means that no time-point has a label. An example shows
  that it is needed there.
* There is no special time-point at time `0`, as in Definition 2. The source's proof fixes one, `Z`,
  and in Definition 18 the horizon is a constraint on `X - Z`. The bound holds here for any `Z` that
  is always executed, as all times are between `0` and `(n - 1) • M`.
* Several propositions can share an observation, and there can be infinitely many. The source has
  finitely many propositions, each with its own observation.
* The source's proof looks at the bounds that its rules derive. The proof here does not use rules.

## Main definitions

* `LabeledCSTN`: a conditional network with labels on constraints and time-points.
* `LabeledCSTN.IsViable`, `LabeledCSTN.IsDynamic`: execution strategies.
* `LabeledCSTN.IsDynamicallyConsistent`: there is a viable dynamic strategy.
* `LabeledCSTN.IsDynamicallyConsistentWithin`: there is one with all times between `0` and `h`.

## Main results

* `LabeledCSTN.isDynamicallyConsistentWithin_iff`: a long enough horizon makes no difference.
* `LabeledCSTN.IsDynamic.history_eq`: scenarios that agree on what the first one observes before `t`
  have the same history there.

## References

* [Cairo, Hunsberger, Posenato and Rizzi, *A Streamlined Model of Conditional Simple Temporal
  Networks*][CairoHunsbergerPosenatoRizzi2017], Definitions 2-14 and Lemma 17.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open CSTN (Sat squeeze)

/-- A conditional network on the time-points `V` with the propositions `P`, in which time-points
have labels too. -/
structure LabeledCSTN (V P G : Type*) where
  /-- `obs p` is the time-point that reveals the truth value of `p`. -/
  obs : P → V
  /-- The time-point `x` is executed in the scenarios that satisfy `label x`. -/
  label : V → P → Option Bool
  /-- The time of `y` is at most `con x y l` later than that of `x` in every scenario that satisfies
  the label `l`. -/
  con : V → V → (P → Option Bool) → WithTop G

namespace LabeledCSTN

variable {V P G : Type*}

/-- The time-point `x` is executed in the scenario `s`. -/
@[expose] def IsExecuted (N : LabeledCSTN V P G) (s : P → Bool) (x : V) : Prop := Sat s (N.label x)

/-- What has been observed before the time `t`. A strategy gives a time for every scenario and
time-point. The time of a time-point that is not executed has no meaning. -/
@[expose] def history [LT G] (N : LabeledCSTN V P G) (σ : (P → Bool) → V → G) (t : G)
    (s : P → Bool) : Set (P × Bool) :=
  {q | q.2 = s q.1 ∧ N.IsExecuted s (N.obs q.1) ∧ σ s (N.obs q.1) < t}

/-- The strategy meets all constraints between time-points that are executed. -/
@[expose] def IsViable [Add G] [LE G] (N : LabeledCSTN V P G) (σ : (P → Bool) → V → G) : Prop :=
  ∀ s x y l, Sat s l → N.IsExecuted s x → N.IsExecuted s y →
    (σ s y : WithTop G) ≤ σ s x + N.con x y l

/-- The strategy only uses what has been observed: if another scenario has the same history when `x`
is executed, `x` is executed there too, at the same time. -/
@[expose] def IsDynamic [LT G] (N : LabeledCSTN V P G) (σ : (P → Bool) → V → G) : Prop :=
  ∀ s₁ s₂ x, N.IsExecuted s₁ x → N.history σ (σ s₁ x) s₁ = N.history σ (σ s₁ x) s₂ →
    N.IsExecuted s₂ x ∧ σ s₂ x = σ s₁ x

/-- A viable dynamic strategy exists. -/
@[expose] def IsDynamicallyConsistent [Add G] [LE G] [LT G] (N : LabeledCSTN V P G) : Prop :=
  ∃ σ, N.IsViable σ ∧ N.IsDynamic σ

/-- A viable dynamic strategy exists that executes everything between `0` and `h`. -/
@[expose] def IsDynamicallyConsistentWithin [Zero G] [Add G] [LE G] [LT G] (N : LabeledCSTN V P G)
    (h : G) : Prop :=
  ∃ σ, N.IsViable σ ∧ N.IsDynamic σ ∧ ∀ s x, N.IsExecuted s x → 0 ≤ σ s x ∧ σ s x ≤ h

/-- A constraint puts every time-point after the observations in its label. -/
@[expose] def IsObservedFirst [Zero G] [LT G] (N : LabeledCSTN V P G) : Prop :=
  ∀ x p, N.label x p ≠ none → N.con x (N.obs p) (N.label x) < 0

variable {N : LabeledCSTN V P G} {σ : (P → Bool) → V → G}

/-- The times at which something is executed. -/
private noncomputable def times [Finite V] (N : LabeledCSTN V P G)
    (σ : (P → Bool) → V → G) (s : P → Bool) : Finset G :=
  ((Set.toFinite {x | N.IsExecuted s x}).image (σ s)).toFinset

private theorem mem_times [Finite V] {s : P → Bool} {a : G} :
    a ∈ N.times σ s ↔ ∃ x, N.IsExecuted s x ∧ σ s x = a := by
  simp [times]

/-- Scenarios that agree on what the first one observes before `t` have the same history there. -/
theorem IsDynamic.history_eq [LinearOrder G] [Finite V] (hσ : N.IsDynamic σ) (s₁ s₂ : P → Bool)
    (t : G)
    (h : ∀ p, N.IsExecuted s₁ (N.obs p) → σ s₁ (N.obs p) < t → s₂ p = s₁ p) :
    N.history σ t s₁ = N.history σ t s₂ := by
  have h₁ : ∀ p, N.IsExecuted s₁ (N.obs p) → σ s₁ (N.obs p) < t →
      N.IsExecuted s₂ (N.obs p) ∧ σ s₂ (N.obs p) = σ s₁ (N.obs p) := fun p hp hlt =>
    hσ s₁ s₂ _ hp (history_eq hσ s₁ s₂ _ fun q hq hql => h q hq (hql.trans hlt))
  have h₂ : ∀ p, N.IsExecuted s₂ (N.obs p) → σ s₂ (N.obs p) < t →
      N.IsExecuted s₁ (N.obs p) ∧ σ s₁ (N.obs p) = σ s₂ (N.obs p) := fun p hp hlt =>
    hσ s₂ s₁ _ hp (history_eq hσ s₁ s₂ _ fun q hq hql => h q hq (hql.trans hlt)).symm
  ext ⟨p, b⟩
  constructor
  · rintro ⟨hb, hp, hlt⟩
    exact ⟨hb.trans (h p hp hlt).symm, (h₁ p hp hlt).1, (h₁ p hp hlt).2 ▸ hlt⟩
  · rintro ⟨hb, hp, hlt⟩
    have hlt' : σ s₁ (N.obs p) < t := (h₂ p hp hlt).2 ▸ hlt
    exact ⟨hb.trans (h p (h₂ p hp hlt).1 hlt'), (h₂ p hp hlt).1, hlt'⟩
termination_by ((N.times σ s₁).filter (· < t)).card + ((N.times σ s₂).filter (· < t)).card
decreasing_by
  · exact Nat.add_lt_add_of_lt_of_le
      (CSTN.card_filter_lt_lt_card_filter_lt (mem_times.mpr ⟨_, hp, rfl⟩) hlt)
      (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ha => ha.trans hlt))
  · exact Nat.add_lt_add_of_le_of_lt
      (Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ha => ha.trans hlt))
      (CSTN.card_filter_lt_lt_card_filter_lt (mem_times.mpr ⟨_, hp, rfl⟩) hlt)

/-- With the same history before `t`, whatever is executed before `t` has the same time. -/
private theorem IsDynamic.eq_of_lt [LinearOrder G] [Finite V] (hσ : N.IsDynamic σ)
    {s₁ s₂ : P → Bool} {t : G}
    (he : N.history σ t s₁ = N.history σ t s₂) {y : V} (hy : N.IsExecuted s₁ y)
    (hlt : σ s₁ y < t) : N.IsExecuted s₂ y ∧ σ s₂ y = σ s₁ y :=
  hσ s₁ s₂ y hy <| hσ.history_eq s₁ s₂ _ fun p hp hpl =>
    ((Set.ext_iff.mp he (p, s₁ p)).mp ⟨rfl, hp, hpl.trans hlt⟩).1.symm

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {H M : G}

private theorem IsDynamicallyConsistent.within [Finite V] (hc : N.IsDynamicallyConsistent)
    (hM : 0 < M) (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) :
    N.IsDynamicallyConsistentWithin ((Nat.card V - 1) • M) := by
  obtain ⟨σ, hv, hσ⟩ := hc
  have hT : ∀ {s x}, N.IsExecuted s x → σ s x ∈ N.times σ s := fun h => mem_times.mpr ⟨_, h, rfl⟩
  refine ⟨fun s x => squeeze M (N.times σ s) (σ s x), fun s x y l hl hx hy =>
    CSTN.squeeze_le_add hM.le (hT hx) (hT hy) (hw x y l) (hv s x y l hl hx hy),
    fun s₁ s₂ x hx he => ?_, fun s x hx => ⟨CSTN.squeeze_nonneg hM.le (hT hx), ?_⟩⟩
  · have he' := hσ.history_eq s₁ s₂ (σ s₁ x) fun p hp hlt => ((Set.ext_iff.mp he (p, s₁ p)).mp
      ⟨rfl, hp, CSTN.squeeze_lt_squeeze hM (hT hp) hlt⟩).1.symm
    obtain ⟨h₁, h₂⟩ := hσ s₁ s₂ x hx he'
    refine ⟨h₁, ?_⟩
    change squeeze M (N.times σ s₂) (σ s₂ x) = squeeze M (N.times σ s₁) (σ s₁ x)
    rw [h₂]
    refine CSTN.squeeze_congr fun a ha => ?_
    simp only [mem_times]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hσ.eq_of_lt he'.symm hy ha⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hσ.eq_of_lt he' hy ha⟩
  · refine CSTN.squeeze_le_nsmul hM.le (hT hx) ?_
    rw [times, ← Set.ncard_eq_toFinset_card _ ((Set.toFinite _).image _)]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_card _)

/-- **A long enough horizon makes no difference.** If no constraint has a bound below `-M`, a
network with `n` time-points that has a viable dynamic strategy has one with all times between `0`
and `(n - 1) • M`. For `M = 0` this needs that every time-point comes after the observations in its
label. -/
theorem isDynamicallyConsistentWithin_iff [Finite V] (hN : M = 0 → N.IsObservedFirst) (hM : 0 ≤ M)
    (hw : ∀ x y l, ((-M : G) : WithTop G) ≤ N.con x y l) (hH : (Nat.card V - 1) • M ≤ H) :
    N.IsDynamicallyConsistentWithin H ↔ N.IsDynamicallyConsistent := by
  refine ⟨fun ⟨σ, hv, hσ, _⟩ => ⟨σ, hv, hσ⟩, fun hc => ?_⟩
  rcases hM.eq_or_lt with rfl | hM
  · -- Every bound is at least `0`, so there are no labels, and everything can be executed at `0`.
    have hw : ∀ x y l, 0 ≤ N.con x y l := by simpa using hw
    have hx : ∀ s x, N.IsExecuted s x := fun s x p b hb =>
      absurd (hN rfl x p (by simp [hb])) (hw _ _ _).not_gt
    exact ⟨fun _ _ => 0, fun s x y l _ _ _ => by simpa using hw x y l,
      fun _ s₂ x _ _ => ⟨hx s₂ x, rfl⟩, fun _ _ _ => ⟨le_rfl, by simpa using hH⟩⟩
  · obtain ⟨σ, hv, hσ, h⟩ := hc.within hM hw
    exact ⟨σ, hv, hσ, fun s x hx => ⟨(h s x hx).1, (h s x hx).2.trans hH⟩⟩

/-! ### Examples -/

/-- `none` is only executed if the observation `some ()` gives `true`, and at least `1` later. -/
private def ordered : LabeledCSTN (Option Unit) Unit ℤ where
  obs := some
  label x _ := if x = none then some true else none
  con x y _ := if x = none ∧ y = some () then ((-1 : ℤ) : WithTop ℤ) else ⊤

private example : ordered.IsObservedFirst := by
  rintro (_ | _) p hp
  · exact WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)
  · exact absurd rfl hp

/-- For `M = 1`, the horizon `(n - 1) • M` is `1`. It is enough. -/
private example : ordered.IsDynamicallyConsistentWithin 1 := by
  refine ⟨fun _ x => if x = none then 1 else 0, ?_, ?_, ?_⟩
  · rintro s (_ | _) (_ | _) l _ _ _ <;> simp [ordered]
  · rintro s₁ s₂ (_ | _) hx he
    · have h₁ : s₁ () = true := hx () true rfl
      have := (Set.ext_iff.mp he ((), s₁ ())).mp ⟨rfl, nofun, by simp [ordered]⟩
      exact ⟨fun p b hb => by cases hb; exact this.1.symm.trans h₁, rfl⟩
    · exact ⟨nofun, rfl⟩
  · rintro _ (_ | _) _ <;> simp

/-- An earlier horizon is too early. -/
private example : ¬ ordered.IsDynamicallyConsistentWithin 0 := by
  rintro ⟨σ, hv, -, h⟩
  have hx : ordered.IsExecuted (fun _ => true) none := fun p b hb => by cases hb; rfl
  have h₁ : (σ (fun _ => true) (some ()) : WithTop ℤ) ≤
      σ (fun _ => true) none + ((-1 : ℤ) : WithTop ℤ) :=
    hv _ none (some ()) (fun _ => none) (fun _ _ h => nomatch h) hx nofun
  have h₂ : σ (fun _ => true) (some ()) ≤ σ (fun _ => true) none + -1 := by exact_mod_cast h₁
  have h₃ := (h _ _ hx).2
  have h₄ := (h (fun _ => true) (some ()) nofun).1
  lia

/-- `none` is only executed if the observation `some ()` gives `true`, but no constraint puts it
after the observation. No bound is negative, so `(n - 1) • M` is `0` for `M = 0`. -/
private def unordered : LabeledCSTN (Option Unit) Unit ℤ where
  obs := some
  label x _ := if x = none then some true else none
  con _ _ _ := ⊤

/-- The network has a strategy. -/
private example : unordered.IsDynamicallyConsistent := by
  refine ⟨fun _ x => if x = none then 1 else 0, fun s x y l _ _ _ => by simp [unordered], ?_⟩
  rintro s₁ s₂ (_ | _) hx he
  · have h₁ : s₁ () = true := hx () true rfl
    have := (Set.ext_iff.mp he ((), s₁ ())).mp ⟨rfl, nofun, by simp [unordered]⟩
    exact ⟨fun p b hb => by cases hb; exact this.1.symm.trans h₁, rfl⟩
  · exact ⟨nofun, rfl⟩

/-- It has none that executes everything at `0`. -/
private example : ¬ unordered.IsDynamicallyConsistentWithin 0 := by
  rintro ⟨σ, -, hσ, h⟩
  have h₀ : ∀ s x, unordered.IsExecuted s x → σ s x = 0 := fun s x hx =>
    le_antisymm (h s x hx).2 (h s x hx).1
  have ht : unordered.IsExecuted (fun _ => true) none := fun p b hb => by cases hb; rfl
  have he : ∀ s, unordered.history σ 0 s = ∅ := fun s => Set.eq_empty_of_forall_notMem
    fun q hq => (h₀ s _ hq.2.1 ▸ hq.2.2).false
  have := (hσ _ (fun _ => false) none ht (by rw [h₀ _ _ ht, he, he])).1 () true rfl
  exact Bool.false_ne_true this

end LabeledCSTN

end Cslib.Algorithms.TemporalNetworks
