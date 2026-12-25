/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.StrictHorizon
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.List.MinMax

/-!
# Dynamic consistency of conditional temporal networks, as decision problems

In a conditional temporal network some time-points are observations, which reveal the truth value of
a proposition, and a constraint can have a label that says for which truth values it has to hold.
Is there a strategy that meets all constraints and only uses what has been observed? This module has
the networks as finite data with an encoding, and this question as a decision problem, for two
definitions of what a strategy can use:

* `ConditionalNetwork.dynamicallyConsistentStrict`: an observation can only be used later
  (`LabeledCSTN.IsDynamicallyConsistent`). This is the definition of
  [CairoRizzi2016, Definitions 7-13][CairoRizzi2016], for networks with integer bounds and without
  labels on time-points. The source also allows real bounds.
* `ConditionalNetwork.dynamicallyConsistent`: an observation can be used at the time at which it is
  made (`CSTN.IsDynamicallyConsistent`). Here the time-point `zero` is at time `0`, no time is
  negative, and all times are at most some horizon.

In the source time-points can have labels too, and are only executed in the scenarios that satisfy
them. `PointLabeledNetwork` has such labels, and `PointLabeledNetwork.dynamicallyConsistentStrict`
is the first problem for these networks. The source requires that the label of a constraint
implies the labels of its time-points (Definition 8). Here this is not required, and a constraint
only has to hold if both of its time-points are executed.

`ConditionalTemporalNetwork.Membership` proves that all three problems are `PSPACE`-complete, those
with observations that can only be used later for times in an ordered field or integers.
`ConditionalTemporalNetwork.Hardness` has the hardness proof for the two problems without labels on
time-points.

Bounds are integers in binary, and times lie in a linearly ordered ring `K`, for example the real
numbers. The label of a constraint is a list of literals. The proposition `p` is the one that the
`p`-th observation reveals, and a literal for any other number is ignored. So is a constraint on a
number that is not a time-point. A list with a proposition and its negation is never satisfied.
Several constraints can have the same time-points and the same label. The labels of time-points are
a table, in which the first entry for a time-point and a proposition counts, and entries for other
numbers are ignored.

## Main definitions

* `Cslib.Complexity.ConditionalConstraint`, `Cslib.Complexity.ConditionalNetwork`: constraints and
  networks, with the encodings `encConditionalConstraint` and `ConditionalNetwork.enc`.
* `Cslib.Complexity.ConditionalNetwork.toLabeledCSTN`, `Cslib.Complexity.ConditionalNetwork.toCSTN`:
  the networks of `Algorithms.TemporalNetworks.Conditional`.
* `Cslib.Complexity.ConditionalNetwork.dynamicallyConsistentStrict`,
  `Cslib.Complexity.ConditionalNetwork.dynamicallyConsistent`: the decision problems.
* `Cslib.Complexity.PointLabeledNetwork`,
  `Cslib.Complexity.PointLabeledNetwork.dynamicallyConsistentStrict`: networks with labels on
  time-points, and the problem for them.

## Main results

* `Cslib.Complexity.ConditionalNetwork.meets_iff`: some times meet the bounds of these networks if
  and only if they meet the listed constraints.

## References

* [M. Cairo and R. Rizzi, *Dynamic Controllability of Conditional Simple Temporal Networks Is
  PSPACE-complete*][CairoRizzi2016]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Algorithms.TemporalNetworks

/-- A constraint of a conditional network. -/
structure ConditionalConstraint where
  /-- The time-point from which the time is measured. -/
  source : ℕ
  /-- The time-point to which the time is measured. -/
  target : ℕ
  /-- `target` comes at most this much after `source`. -/
  bound : ℤ
  /-- The constraint has to hold if these propositions have these values. -/
  label : List (ℕ × Bool)
  deriving DecidableEq, Repr

/-- Numbers in binary, the bound in signed binary, and a list of literals. -/
enc_structure encConditionalConstraint : ConditionalConstraint where
  source : encNat, target : encNat, bound : encIntBin, label : (encList (encProd encNat encBool))

/-- A conditional network with integers as bounds. -/
structure ConditionalNetwork where
  /-- A time-point. It is at time `0` in `dynamicallyConsistent`, and it has no special role in
  `dynamicallyConsistentStrict`. -/
  zero : ℕ
  /-- The time-points that reveal the propositions `0, 1, ...`. -/
  observations : List ℕ
  /-- The other time-points. -/
  others : List ℕ
  /-- The constraints. -/
  constraints : List ConditionalConstraint
  deriving DecidableEq, Repr

namespace ConditionalNetwork

/-- Lists of numbers in binary, and a list of constraints. -/
enc_structure enc : ConditionalNetwork where
  zero : encNat, observations : (encList encNat), others : (encList encNat),
  constraints : (encList encConditionalConstraint)

/-! ### Networks -/

/-- The time-points. -/
abbrev Point (N : ConditionalNetwork) : Type := {v // v ∈ N.zero :: (N.observations ++ N.others)}

/-- The time-point that reveals `p`. -/
@[expose] def obs (N : ConditionalNetwork) (p : Fin N.observations.length) : N.Point :=
  ⟨N.observations[p], by simp⟩

/-- The least bound for two time-points and a label, or `⊤` if there is none. -/
@[expose] def con (K : Type*) [IntCast K] [LinearOrder K] (N : ConditionalNetwork) (x y : N.Point)
    (l : Fin N.observations.length → Option Bool) : WithTop K :=
  ((N.constraints.filter fun c => c.source = x.val ∧ c.target = y.val ∧
    ∀ p b, l p = some b ↔ (p.val, b) ∈ c.label).map fun c => (c.bound : K)).minimum

/-- The network, if an observation can be used at the same time. -/
@[expose] def toCSTN (K : Type*) [IntCast K] [LinearOrder K] (N : ConditionalNetwork) :
    CSTN N.Point (Fin N.observations.length) K where
  zero := ⟨N.zero, List.mem_cons_self⟩
  obs := N.obs
  con := N.con K

/-- The network, if an observation can only be used later. -/
@[expose] def toLabeledCSTN (K : Type*) [IntCast K] [LinearOrder K] (N : ConditionalNetwork) :
    LabeledCSTN N.Point (Fin N.observations.length) K where
  obs := N.obs
  label _ _ := none
  con := N.con K

/-- All time-points are executed, since they have no labels. -/
theorem isExecuted {K : Type*} [IntCast K] [LinearOrder K] {N : ConditionalNetwork}
    (s : Fin N.observations.length → Bool) (x : N.Point) : (N.toLabeledCSTN K).IsExecuted s x :=
  fun _ _ h => nomatch h

/-- Different propositions have different observations if the list has no duplicates. -/
theorem obs_injective {N : ConditionalNetwork} (hN : N.observations.Nodup) :
    Function.Injective N.obs := fun _ _ h =>
  Fin.ext (hN.getElem_inj_iff.mp (congrArg Subtype.val h))

section Meets

variable {K : Type*} [Add K] [IntCast K] [LinearOrder K] [AddLeftMono K] {N : ConditionalNetwork}
  {s : Fin N.observations.length → Bool} {t : N.Point → K}

/-- The entries of the matrix for `x` and `y` hold if and only if the constraints do. -/
theorem meets_at_iff {x y : N.Point} :
    (∀ l, CSTN.Sat s l → (t y : WithTop K) ≤ t x + N.con K x y l) ↔
      ∀ c ∈ N.constraints, x.val = c.source → y.val = c.target →
        (∀ p b, (p.val, b) ∈ c.label → s p = b) → t y ≤ t x + c.bound := by
  constructor
  · intro h c hc hx hy hs
    have h1 := h (fun p => if (p.val, s p) ∈ c.label then some (s p) else none) (by
      intro p b hb
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hb
      exact hb.2)
    have h2 : N.con K x y (fun p => if (p.val, s p) ∈ c.label then some (s p) else none) ≤
        ((c.bound : K) : WithTop K) := by
      refine List.minimum_le_of_mem' (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, rfl⟩)
      simp only [decide_eq_true_eq]
      refine ⟨hx.symm, hy.symm, fun p b => ?_⟩
      simp only [Option.ite_none_right_eq_some, Option.some.injEq]
      exact ⟨fun ⟨h, hb⟩ => hb ▸ h, fun h => by have := hs p b h; subst this; exact ⟨h, rfl⟩⟩
    exact_mod_cast h1.trans (add_le_add_right h2 _)
  · intro h l hl
    cases hm : N.con K x y l with
    | top => simp
    | coe w =>
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.minimum_mem hm)
      simp only [List.mem_filter, decide_eq_true_eq] at hc
      exact_mod_cast h c hc.1 hc.2.1.symm hc.2.2.1.symm fun p b hb =>
        hl p b ((hc.2.2.2 p b).mpr hb)

/-- The entries of the matrix hold if and only if the constraints do. -/
theorem meets_iff : (∀ x y l, CSTN.Sat s l → (t y : WithTop K) ≤ t x + N.con K x y l) ↔
    ∀ c ∈ N.constraints, ∀ x y : N.Point, x.val = c.source → y.val = c.target →
      (∀ p b, (p.val, b) ∈ c.label → s p = b) → t y ≤ t x + c.bound := by
  simp only [meets_at_iff]
  exact ⟨fun h c hc x y => h x y c hc, fun h x y c hc => h c hc x y⟩

end Meets

/-! ### The problems -/

/-- The networks with a viable dynamic strategy, if an observation can only be used later. Every
proposition has its own observation. -/
@[expose] def dynamicallyConsistentStrict (K : Type*) [Ring K] [LinearOrder K] :
    Set ConditionalNetwork :=
  {N | N.observations.Nodup ∧ (N.toLabeledCSTN K).IsDynamicallyConsistent}

/-- The networks with a viable dynamic strategy, if an observation can be used at the same time.
Every proposition has its own observation. -/
@[expose] def dynamicallyConsistent (K : Type*) [Ring K] [LinearOrder K] : Set ConditionalNetwork :=
  {N | N.observations.Nodup ∧ ∃ h, (N.toCSTN K).IsDynamicallyConsistent h}

/-! ### Examples -/

/-- Without constraints there is a strategy. -/
private example : (⟨0, [], [], []⟩ : ConditionalNetwork) ∈ dynamicallyConsistentStrict ℤ :=
  ⟨List.nodup_nil, fun _ _ => 0,
    fun _ x y l hl _ _ => (meets_iff (t := fun _ => 0)).mpr (by simp) x y l hl,
    fun _ _ _ _ _ => ⟨fun _ _ h => (nomatch h), rfl⟩⟩

/-- The time-point `0` cannot be before itself. -/
private example : (⟨0, [], [], [⟨0, 0, -1, []⟩]⟩ : ConditionalNetwork) ∉
    dynamicallyConsistentStrict ℤ := by
  rintro ⟨_, σ, hv, _⟩
  have := meets_iff.mp (fun x y l hl => hv (fun _ => false) x y l hl (fun _ _ h => (nomatch h))
    fun _ _ h => (nomatch h)) ⟨0, 0, -1, []⟩ (by simp) ⟨0, by simp⟩ ⟨0, by simp⟩ rfl rfl (by simp)
  simp at this

/-- A label with a proposition and its negation is never satisfied. -/
private example : (⟨0, [1], [], [⟨0, 0, -1, [(0, true), (0, false)]⟩]⟩ : ConditionalNetwork) ∈
    dynamicallyConsistentStrict ℤ := by
  refine ⟨by simp, fun _ _ => 0, fun s x y l hl _ _ =>
    (meets_iff (t := fun _ => 0)).mpr ?_ x y l hl, fun _ _ _ _ _ => ⟨fun _ _ h => (nomatch h), rfl⟩⟩
  simp only [List.mem_singleton, forall_eq]
  intro x y _ _ h
  have h₁ := h ⟨0, by simp⟩ true (by simp)
  have h₂ := h ⟨0, by simp⟩ false (by simp)
  exact absurd (h₁.symm.trans h₂) (by simp)

/-- Constraints on numbers that are not time-points are ignored. -/
private example : (⟨0, [], [], [⟨0, 7, -1, []⟩, ⟨7, 7, -1, []⟩]⟩ : ConditionalNetwork) ∈
    dynamicallyConsistentStrict ℤ := by
  refine ⟨List.nodup_nil, fun _ _ => 0, fun s x y l hl _ _ =>
    (meets_iff (t := fun _ => 0)).mpr ?_ x y l hl, fun _ _ _ _ _ => ⟨fun _ _ h => (nomatch h), rfl⟩⟩
  intro c hc x y _ hy
  have := y.property
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at hc this
  rcases hc with rfl | rfl <;> simp only at hy <;> omega

/-- A literal without an observation is ignored, so this constraint always has to hold. -/
private example : (⟨0, [], [], [⟨0, 0, -1, [(5, true)]⟩]⟩ : ConditionalNetwork) ∉
    dynamicallyConsistentStrict ℤ := by
  rintro ⟨_, σ, hv, _⟩
  have := meets_iff.mp (fun x y l hl => hv (fun _ => false) x y l hl (fun _ _ h => (nomatch h))
    fun _ _ h => (nomatch h)) ⟨0, 0, -1, [(5, true)]⟩ (by simp) ⟨0, by simp⟩ ⟨0, by simp⟩ rfl rfl
    fun p => p.elim0
  simp at this

/-- The time-point `2` has to come at the latest with the observation `1` if it reveals `true`, and
later if it reveals `false`. -/
private def reactAtOnce : ConditionalNetwork :=
  ⟨0, [1], [2], [⟨1, 2, 0, [(0, true)]⟩, ⟨2, 1, -1, [(0, false)]⟩]⟩

/-- The two definitions differ: this is possible if the observation can be used at the same time. -/
private example : reactAtOnce ∈ dynamicallyConsistent ℤ := by
  let σ : CSTN.Strategy reactAtOnce.Point (Fin reactAtOnce.observations.length) ℤ :=
    ⟨fun s x => if x.val = 2 ∧ s ⟨0, by decide⟩ = false then 1 else 0, fun _ p => p⟩
  have hobs : ∀ s p, σ.time s (reactAtOnce.obs p) = 0 := by
    intro s ⟨p, hp⟩
    obtain rfl : p = 0 := by simpa [reactAtOnce] using hp
    rfl
  have h0 : ∀ s x, 0 ≤ σ.time s x := fun s x => by
    change 0 ≤ ite _ _ _
    split_ifs <;> simp
  refine ⟨by simp [reactAtOnce], 1, σ, ⟨fun _ => rfl, h0, fun s x => ?_, fun s x y l hl => ?_⟩,
    ⟨fun _ _ _ h => Fin.ext h, fun s p q h => ?_, fun s₁ s₂ x he => ⟨?_, rfl⟩⟩⟩
  · change ite _ _ _ ≤ _
    split_ifs <;> simp
  · refine meets_iff.mpr ?_ x y l hl
    intro c hc x y hx hy hs
    simp only [reactAtOnce, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have := hs ⟨0, by decide⟩ true (by simp)
      simp [σ, hx, hy, this]
    · have := hs ⟨0, by decide⟩ false (by simp)
      simp [σ, hx, hy, this]
  · exact absurd (((hobs s p).symm.trans_lt h).trans_eq (hobs s q)) (lt_irrefl _)
  · by_cases hx : x.val = 2
    · have hpos : (reactAtOnce.toCSTN ℤ).pos σ s₁ x = ⊤ := by
        refine iInf₂_eq_top.mpr fun p hp => absurd (congrArg Subtype.val hp) ?_
        obtain ⟨p, hp'⟩ := p
        obtain rfl : p = 0 := by simpa [reactAtOnce] using hp'
        exact fun h => absurd (h.trans hx) (by simp [toCSTN, obs, reactAtOnce])
      have := ((Set.ext_iff.mp he (⟨0, by decide⟩, s₁ ⟨0, by decide⟩)).mp
        ⟨rfl, (hobs _ _).trans_le (h0 _ _), hpos ▸ ENat.natCast_lt_top _⟩).1
      simp only at this
      simp [σ, this]
    · simp [σ, hx]

/-- It is not possible if the observation can only be used later. -/
private example : reactAtOnce ∉ dynamicallyConsistentStrict ℤ := by
  rintro ⟨_, σ, hv, hσ⟩
  have hex : ∀ s x, (reactAtOnce.toLabeledCSTN ℤ).IsExecuted s x := fun _ _ _ _ h => (nomatch h)
  have hm := fun s => meets_iff.mp fun x y l hl => hv s x y l hl (hex s x) (hex s y)
  let x₁ : reactAtOnce.Point := ⟨1, by decide⟩
  let x₂ : reactAtOnce.Point := ⟨2, by decide⟩
  have h₁ : σ (fun _ => true) x₂ ≤ σ (fun _ => true) x₁ := by
    simpa using hm (fun _ => true) ⟨1, 2, 0, [(0, true)]⟩ (by simp [reactAtOnce]) x₁ x₂ rfl rfl
      (by simp)
  have h₂ : σ (fun _ => false) x₁ + 1 ≤ σ (fun _ => false) x₂ := by
    have := hm (fun _ => false) ⟨2, 1, -1, [(0, false)]⟩ (by simp [reactAtOnce]) x₂ x₁ rfl rfl
      (by simp)
    push_cast at this
    omega
  have hobs : ∀ p, reactAtOnce.obs p = x₁ := by
    intro ⟨p, hp⟩
    obtain rfl : p = 0 := by simpa [reactAtOnce] using hp
    rfl
  -- nothing is observed before the time of `1`
  have key : ∀ x, σ (fun _ => true) x ≤ σ (fun _ => true) x₁ →
      σ (fun _ => false) x = σ (fun _ => true) x := fun x hx =>
    (hσ _ _ x (hex _ x) (hσ.history_eq _ _ _ fun p _ hp =>
      absurd (hobs p ▸ hp : σ (fun _ => true) x₁ < _) hx.not_gt)).2
  have := key x₁ le_rfl
  have := key x₂ h₁
  omega

end ConditionalNetwork

/-! ### Labels on time-points -/

/-- A conditional network in which time-points have labels too. -/
structure PointLabeledNetwork where
  /-- The time-points and constraints. -/
  network : ConditionalNetwork
  /-- An entry `((x, p), b)` says that `x` is only executed if the proposition `p` has the value
  `b`. Only the first entry for `x` and `p` counts. -/
  labels : List ((ℕ × ℕ) × Bool)
  deriving DecidableEq, Repr

namespace PointLabeledNetwork

/-- The network, and a list of pairs of numbers in binary with a bit. -/
enc_structure enc : PointLabeledNetwork where
  network : ConditionalNetwork.enc, labels : (encList (encProd (encProd encNat encNat) encBool))

/-- The network, if an observation can only be used later. -/
@[expose] def toLabeledCSTN (K : Type*) [IntCast K] [LinearOrder K] (N : PointLabeledNetwork) :
    LabeledCSTN N.network.Point (Fin N.network.observations.length) K where
  obs := N.network.obs
  label x p := N.labels.lookup (x.val, p.val)
  con := N.network.con K

/-- The networks with a viable dynamic strategy, if an observation can only be used later. Every
proposition has its own observation. -/
@[expose] def dynamicallyConsistentStrict (K : Type*) [Ring K] [LinearOrder K] :
    Set PointLabeledNetwork :=
  {N | N.network.observations.Nodup ∧ (N.toLabeledCSTN K).IsDynamicallyConsistent}

/-! ### Examples -/

/-- With this entry `2` is only executed if the observation of `0` gives `true`. -/
private theorem isExecuted_iff {N : ConditionalNetwork} {s : Fin N.observations.length → Bool}
    {x : N.Point} : (toLabeledCSTN ℤ ⟨N, [((2, 0), true)]⟩).IsExecuted s x ↔
      (x.val = 2 → ∀ p : Fin N.observations.length, p.val = 0 → s p = true) := by
  have hl : ∀ p : Fin N.observations.length, (toLabeledCSTN ℤ ⟨N, [((2, 0), true)]⟩).label x p =
      if x.val = 2 ∧ p.val = 0 then some true else none := fun p => by
    simp only [toLabeledCSTN, List.lookup]
    by_cases h : (x.val, p.val) = (2, 0)
    · simp_all
    · rw [beq_eq_false_iff_ne.mpr h, ite_eq_right (by simpa using h)]
  constructor
  · exact fun h hx p hp => h p true (by rw [hl]; simp [hx, hp])
  · intro h p b hb
    rw [hl] at hb
    split_ifs at hb with hc
    · exact (h hc.1 p hc.2).trans (Option.some.inj hb)

/-- The first entry for a time-point and a proposition counts. -/
private example : (toLabeledCSTN ℤ ⟨⟨0, [1], [2], []⟩, [((2, 0), true), ((2, 0), false)]⟩).label
    ⟨2, by decide⟩ ⟨0, by decide⟩ = some true := by decide

/-- The time-point `2` cannot be before itself if the observation `1` gives `false`. -/
private def loop : ConditionalNetwork := ⟨0, [1], [2], [⟨2, 2, -1, [(0, false)]⟩]⟩

/-- If `2` is only executed if the observation gives `true`, the constraint does not matter. -/
private example : ⟨loop, [((2, 0), true)]⟩ ∈ dynamicallyConsistentStrict ℤ := by
  refine ⟨List.nodup_singleton 1, fun _ x => if x.val = 2 then 1 else 0,
    fun s x y l hl hx _ => ?_, fun s₁ s₂ x hx he => ⟨isExecuted_iff.mpr fun h2 p hp => ?_, rfl⟩⟩
  · refine (ConditionalNetwork.meets_at_iff (N := loop) (t := fun x => if x.val = 2 then 1 else 0)
      (K := ℤ)).mpr (fun c hc hx' _ hs => ?_) l hl
    obtain rfl : c = ⟨2, 2, -1, [(0, false)]⟩ := by simpa [loop] using hc
    exact absurd ((isExecuted_iff.mp hx hx' ⟨0, by decide⟩ rfl).symm.trans
      (hs ⟨0, by decide⟩ false (by simp))) (by simp)
  · have hobs : (loop.obs p).val = 1 := by
      obtain ⟨p, hp'⟩ := p
      obtain rfl : p = 0 := hp
      rfl
    have := (Set.ext_iff.mp he (p, s₁ p)).mp
      ⟨rfl, isExecuted_iff.mpr fun h => absurd (hobs.symm.trans h) (by decide), by
        simp [toLabeledCSTN, hobs, h2]⟩
    exact this.1.symm.trans (isExecuted_iff.mp hx h2 p hp)

/-- Without the label the constraint has to hold. -/
private example : ⟨loop, []⟩ ∉ dynamicallyConsistentStrict ℤ := by
  rintro ⟨_, σ, hv, _⟩
  have := (ConditionalNetwork.meets_at_iff (N := loop) (K := ℤ)).mp (fun l hl =>
    hv (fun _ => false) ⟨2, by decide⟩ ⟨2, by decide⟩ l hl (fun _ _ h => (nomatch h))
      fun _ _ h => (nomatch h)) ⟨2, 2, -1, [(0, false)]⟩ (by simp [loop]) rfl rfl (by simp)
  simp at this

/-- The time-point `2` comes at the latest with the observation `1`. -/
private def early : ConditionalNetwork := ⟨0, [1], [2], [⟨1, 2, 0, []⟩]⟩

/-- There is no strategy if `2` is only executed if the observation gives `true`, because it has to
come after the observation then. -/
private example : ⟨early, [((2, 0), true)]⟩ ∉ dynamicallyConsistentStrict ℤ := by
  rintro ⟨_, σ, hv, hσ⟩
  let x₁ : early.Point := ⟨1, by decide⟩
  let x₂ : early.Point := ⟨2, by decide⟩
  have h₂ := isExecuted_iff (N := early) (s := fun _ => true) (x := x₂) |>.mpr fun _ _ _ => rfl
  have hle := (ConditionalNetwork.meets_at_iff (N := early) (K := ℤ)).mp (fun l hl =>
    hv (fun _ => true) x₁ x₂ l hl (isExecuted_iff.mpr (by simp [x₁])) h₂) ⟨1, 2, 0, []⟩
      (by simp [early]) rfl rfl (by simp)
  have := (hσ _ (fun _ => false) x₂ h₂ (hσ.history_eq _ _ _ fun p _ hp => by
    obtain rfl : p = ⟨0, by decide⟩ := Fin.ext (by simpa [early] using p.isLt)
    exact absurd (hp.trans_le hle) (by simp [x₁, toLabeledCSTN, ConditionalNetwork.obs, early]))).1
  exact Bool.false_ne_true (isExecuted_iff.mp this rfl ⟨0, by decide⟩ rfl)

end PointLabeledNetwork

end Cslib.Complexity
