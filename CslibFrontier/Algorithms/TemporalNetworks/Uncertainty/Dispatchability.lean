/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Dispatchability
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Defs
import CslibFrontier.Foundations.Algebra.Order.WithTop
import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Algebra.Order.Group.Int -- shake: keep (`IsOrderedAddMonoid ℤ`, by instance search)
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FinCases

/-!
# Dispatchability of simple temporal networks with uncertainty

A simple temporal network with uncertainty can be executed as time passes, by checking only the
entries between a time-point and those already executed. The agent chooses when to execute an
executable time-point, and observes when a contingent link ends. The network may also have *waits*:
"`x` comes at least `w` after the activation of `k`, unless `k` has ended before".

Such a network is called *dispatchable* if it is a dispatchable simple temporal network whatever the
durations of its links are (`ExtendedSTNU.IsDispatchable`). This definition speaks of networks with
known durations, and says nothing about an agent that does not know them. This file proves that it
is the right one.

`ExtendedSTNU.IsRun` is the execution algorithm, as a set of runs. The durations `ω` appear in it in
two places only: a link ends when its duration has passed, and time cannot pass the end of a link
before the link has ended. The conditions on the agent (`ExtendedSTNU.MayExecute` and
`ExtendedSTNU.CanReach.le_deadline`) do not mention `ω`.

## Main results

* `Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.isDispatchable_iff_runsSucceed`: a network is
  dispatchable exactly when every run of the execution algorithm succeeds, whatever the durations
  turn out to be.
* `Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.isDynamicallyControllable`: so a
  dispatchable network is dynamically controllable, with instantaneous reaction, respecting its
  waits (`ExtendedSTNU.IsViable`).
* `Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.exists_isDynamic`: the strategy
  meets every entry of the projections directly.

## The proof

*Dispatchable networks succeed.* A run is a dispatch sequence of the projection to its durations.
The hard case is a link that ends: all that has to come before its end must have been executed. If
not, the agent could have waited until this moment (`IsDispatchable.exists_isExecution_ge`), and
there would be no time left for it.

*Successful runs are enough.* A dispatch sequence of a projection is almost a run. The difference is
a wait that ends together with its link: the agent has to see the link end first, while the
projection does not order the two. So the run may contain links that end at the current time and are
not yet in the dispatch sequence (`IsSync`).

*Controllability.* In each state of a run the agent plans the next action from what it has seen, as
if every running link took its greatest duration. If a link ends before, the agent plans again. Two
situations that look the same up to some time lead to the same events up to then.

## Differences from the sources

The first theorem is Corollary 1 of [HunsbergerPosenato2024], and the second is Theorem 4 of
[Morris2014], which has a short, informal proof.

* Times lie in any linearly ordered commutative group instead of the reals, and the bounds of a
  link may be equal. Least durations are positive, as in [HunsbergerPosenato2024]. [Morris2014]
  also allows `0`, and from Section 3 on assumes a normal form in which every least duration is
  `0`, without loss of generality. His Theorem 4 is proved here only for positive ones, without
  that normal form.
* The source gives pseudocode (Algorithms 2-8). The agent there commits to an execution `(t, x)` or
  decides to wait, and an oracle either lets this happen or ends some links first. Here a run is a
  sequence of single events. Runs are grouped by the durations of all links, which the agent does
  not see. Events at one time are ordered, so that the agent can react to a link that ends at the
  same time. If links end at the time `t` itself, the source executes `x` first; that order is a
  run here too. The source starts at time `0`; here a run can start at any time.
* Algorithm 5 does not say that the time chosen by the oracle is not before the current time. It
  has to be, as Definitions 5 and 6 there assume, and it is here (`ExtendedSTNU.CanReach.le`).
* The source's algorithm fails as soon as no enabled time-point can be executed by the first
  deadline because of its waits, even if the links are sure to end before. With a wait that is
  longer than the greatest duration of its link this can happen in a dispatchable network, such as
  `meet (-5)` below. Later work by the same authors calls such waits misleading, and shortens them
  first ([HunsbergerPosenato2024Minimal], p. 292). Here a run fails only if it gets stuck or ends
  with a constraint violated. A long wait alone is no failure, so there is no condition on its
  length.
* The activation of a link may be contingent, and waits on such a link count like any others. In
  the source only the execution of an executable time-point activates waits (Algorithm 8), so its
  algorithm, read literally, ignores these. The later paper assumes, without loss of generality,
  that there are no such links.
* Theorem 2 of the source takes runs of its algorithm to runs in projections. That successful runs
  are enough needs the other direction, which is proved here.
* A wait may be given for a contingent time-point. The source's algorithm never uses it, since the
  agent does not choose that time, but it is an entry of every projection. So success means here
  that all entries of the projection hold, not only the requirements.
* There is no claim about running time. `DispatchableForm` is about making a network dispatchable.

## References

* [Hunsberger and Posenato, *Foundations of Dispatchability for Simple Temporal Networks with
  Uncertainty*][HunsbergerPosenato2024], Definitions 3 and 4, Algorithms 2-8, Theorem 2 and
  Corollary 1.
* [Morris, *Dynamic Controllability and Dispatchability Relationships*][Morris2014], Definition 3
  and Theorem 4.
* [Hunsberger and Posenato, *Converting Simple Temporal Networks with Uncertainty into Minimal
  Equivalent Dispatchable Form*][HunsbergerPosenato2024Minimal], on misleading waits.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

variable {V K G : Type*}

/-- An STNU with waits. An entry `wait x k = -w` says that `x` comes at least `w` after the
activation of link `k`, unless the link has ended before; `⊤` is no wait. -/
structure ExtendedSTNU (V K G : Type*) extends STNU V K G where
  /-- The waits, as entries towards the activation of the link. -/
  wait : V → K → WithTop G

open Cslib.Algorithms.ShortestPaths Cslib.ForMathlib.WithTop

namespace ExtendedSTNU

/-- The network without its waits is well-formed, and waits are positive. -/
structure WellFormed [Zero G] [Preorder G] (N : ExtendedSTNU V K G) : Prop
    extends N.toSTNU.WellFormed where
  wait_neg : ∀ x k, N.wait x k ≠ ⊤ → N.wait x k < 0

/-- A strategy is *viable* for a network with waits if its schedules give every contingent link its
duration, meet every requirement, and respect every wait: each time-point comes at least the wait
after the link's activation, or not before the link ends. -/
structure IsViable [Add G] [LE G] (N : ExtendedSTNU V K G) (σ : (K → G) → V → G) : Prop
    extends N.toSTNU.IsViable σ where
  /-- Each wait is met by time, or its link has ended by then. -/
  waits : ∀ ω, N.IsSituation ω → ∀ x k,
    (σ ω (N.act k) : WithTop G) ≤ σ ω x + N.wait x k ∨ σ ω (N.tgt k) ≤ σ ω x

/-- A network with waits is *dynamically controllable* if it has a viable dynamic strategy. -/
@[expose] def IsDynamicallyControllable [Add G] [Sub G] [LE G] [LT G]
    (N : ExtendedSTNU V K G) (r : STNU.Reaction := .delayed) : Prop :=
  ∃ σ, N.IsViable σ ∧ N.IsDynamic σ r

section Definitions

variable [AddCommGroup G] [LinearOrder G]

/-- The network that is left if each link `k` has duration `ω k`: the requirements, the durations in
both directions, and each wait cut off at the end of its link ([HunsbergerPosenato2024],
Definition 3). -/
@[expose] def projection [Fintype K] [DecidableEq V] (N : ExtendedSTNU V K G) (ω : K → G) :
    V → V → WithTop G := fun i j =>
  N.req i j ⊓ Finset.univ.inf fun k =>
    (if N.act k = i ∧ N.tgt k = j then (ω k : WithTop G) else ⊤) ⊓
      if N.act k = j then
        (if N.tgt k = i then ((-ω k : G) : WithTop G) else ⊤) ⊓
          (N.wait i k ⊔ ((-ω k : G) : WithTop G))
      else ⊤

/-- A network with uncertainty is dispatchable if every projection is ([Morris2014], Definition 3).
-/
@[expose] def IsDispatchable [Fintype K] [DecidableEq V] (N : ExtendedSTNU V K G) : Prop :=
  ∀ ω, N.IsSituation ω → TemporalNetworks.IsDispatchable (N.projection ω)

/-- After `l`, all that an executable `x` has to come after has been executed. For a contingent `x`
the activation of its link is not included. -/
@[expose] def IsEnabled (N : ExtendedSTNU V K G) (l : List V) (x : V) : Prop :=
  (∀ j, N.req x j < 0 → j ∈ l) ∧ ∀ k, N.wait x k ≠ ⊤ → N.act k ∈ l

/-- After `l`, the agent may execute `x` at time `s x`. The durations are not mentioned. -/
structure MayExecute (N : ExtendedSTNU V K G) (s : V → G) (l : List V) (x : V) : Prop where
  /-- The agent does not choose the time of a contingent time-point. -/
  not_isContingent : ¬ N.IsContingent x
  /-- Whatever has to come before has been executed. -/
  isEnabled : N.IsEnabled l x
  /-- The requirements from `x` to executed time-points hold. -/
  le_req : ∀ i ∈ l, (s i : WithTop G) ≤ s x + N.req x i
  /-- Each wait is over, by time or because its link has ended. -/
  le_wait : ∀ k, N.tgt k ∉ l → (s (N.act k) : WithTop G) ≤ s x + N.wait x k

/-- After `l`, time can go on to `t`. -/
structure CanReach (N : ExtendedSTNU V K G) (ω : K → G) (s : V → G) (l : List V) (t : G) :
    Prop where
  /-- Time does not run backwards. -/
  le : ∀ i ∈ l, s i ≤ t
  /-- The agent does not let an enabled time-point miss a deadline. -/
  le_deadline : ∀ x ∉ l, ¬ N.IsContingent x → N.IsEnabled l x → ∀ i ∈ l,
    (t : WithTop G) ≤ s i + N.req i x
  /-- No running link should have ended before. -/
  le_end : ∀ k, N.act k ∈ l → N.tgt k ∉ l → t ≤ s (N.act k) + ω k

/-- `l` is a run at the times `s` if the links have the durations `ω`. -/
inductive IsRun (N : ExtendedSTNU V K G) (ω : K → G) (s : V → G) : List V → Prop
  | nil : N.IsRun ω s []
  /-- The next event is an action of the agent or the end of a link. -/
  | concat {l : List V} {x : V} (h : N.IsRun ω s l) (hx : x ∉ l) (ht : N.CanReach ω s l (s x))
      (hs : N.MayExecute s l x ∨ ∃ k, N.tgt k = x ∧ N.act k ∈ l ∧ s x = s (N.act k) + ω k) :
      N.IsRun ω s (l ++ [x])

/-- Whatever the durations are, every run can go on to a run of all time-points that meets every
constraint. For finitely many time-points this says that no run gets stuck, and that every complete
run is a solution. -/
@[expose] def RunsSucceed [Fintype K] [DecidableEq V] (N : ExtendedSTNU V K G) : Prop :=
  ∀ ω, N.IsSituation ω → ∀ s l, N.IsRun ω s l → ∃ s' r, (∀ i ∈ l, s' i = s i) ∧
    N.IsRun ω s' (l ++ r) ∧ (∀ v, v ∈ l ++ r) ∧
    ∀ i j, (s' j : WithTop G) ≤ s' i + N.projection ω i j

end Definitions

variable [AddCommGroup G] [LinearOrder G] {N : ExtendedSTNU V K G} {ω : K → G} {s : V → G}
  {l : List V}

omit [LinearOrder G] [AddCommGroup G] in
private theorem WellFormed.pos [Zero G] [Preorder G] (hN : N.WellFormed) (hω : N.IsSituation ω)
    (k : K) : 0 < ω k :=
  (hN.lower_pos k).trans_le (hω k).1

/-! ### Projections -/

section Projection

variable [Fintype K] [DecidableEq V]

/-- An entry of a projection is the least of the entries that it is made of. -/
theorem le_projection_iff {b : WithTop G} {i j : V} : b ≤ N.projection ω i j ↔
    b ≤ N.req i j ∧ ∀ k, (N.act k = i → N.tgt k = j → b ≤ ω k) ∧
      (N.act k = j → (N.tgt k = i → b ≤ ((-ω k : G) : WithTop G)) ∧
        b ≤ N.wait i k ⊔ ((-ω k : G) : WithTop G)) := by
  simp only [projection, le_inf_iff, Finset.le_inf_iff, Finset.mem_univ, true_imp_iff]
  refine and_congr_right fun _ => forall_congr' fun k => and_congr ?_ ?_
  · split_ifs with h
    · simp [h.1, h.2]
    · simp only [le_top, true_iff]
      exact fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  · split_ifs with h h'
    · simp only [h, h', true_imp_iff, le_inf_iff]
    · simp [h, h']
    · simp [h]

/-- An entry of a projection is one of the entries that it is made of. -/
theorem projection_le_coe_iff {b : G} {i j : V} : N.projection ω i j ≤ b ↔
    N.req i j ≤ b ∨ ∃ k, (N.act k = i ∧ N.tgt k = j ∧ ω k ≤ b) ∨
      N.act k = j ∧ (N.tgt k = i ∧ -ω k ≤ b ∨ N.wait i k ⊔ ((-ω k : G) : WithTop G) ≤ b) := by
  simp only [projection, inf_le_iff, Finset.inf_le_iff (WithTop.coe_lt_top b), Finset.mem_univ,
    true_and]
  refine or_congr_right (exists_congr fun k => or_congr ?_ ?_)
  · split_ifs with h
    · simp [h.1, h.2]
    · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
      exact fun h' => h ⟨h'.1, h'.2.1⟩
  · split_ifs with h h'
    · simp only [h, h', true_and, inf_le_iff, WithTop.coe_le_coe]
    · simp [h, h']
    · simp [h]

/-- A projection respects the requirements. -/
theorem projection_le_req (i j : V) : N.projection ω i j ≤ N.req i j :=
  (le_projection_iff.mp le_rfl).1

/-- A projection respects the duration of a link, from above. -/
theorem projection_act_tgt (k : K) : N.projection ω (N.act k) (N.tgt k) ≤ ω k :=
  ((le_projection_iff.mp le_rfl).2 k).1 rfl rfl

/-- A projection respects the duration of a link, from below. -/
theorem projection_tgt_act (k : K) :
    N.projection ω (N.tgt k) (N.act k) ≤ ((-ω k : G) : WithTop G) :=
  (((le_projection_iff.mp le_rfl).2 k).2 rfl).1 rfl

/-- A projection respects a wait, unless the link ends earlier. -/
theorem projection_wait (x : V) (k : K) :
    N.projection ω x (N.act k) ≤ N.wait x k ⊔ ((-ω k : G) : WithTop G) :=
  (((le_projection_iff.mp le_rfl).2 k).2 rfl).2

variable [IsOrderedAddMonoid G]

private theorem projection_tgt_act_neg (hω : ∀ k, 0 < ω k) (k : K) :
    N.projection ω (N.tgt k) (N.act k) < 0 :=
  (projection_tgt_act k).trans_lt (by exact_mod_cast neg_neg_of_pos (hω k))

private theorem projection_wait_neg (hN : N.WellFormed) (hω : ∀ k, 0 < ω k) {x : V} {k : K}
    (h : N.wait x k ≠ ⊤) : N.projection ω x (N.act k) < 0 :=
  (projection_wait x k).trans_lt
    (max_lt (hN.wait_neg x k h) (by exact_mod_cast neg_neg_of_pos (hω k)))

/-- What must come strictly before `x` in a projection does not depend on the durations. -/
private theorem forall_projection_neg_iff (hN : N.WellFormed) (hω : ∀ k, 0 < ω k) {x : V} :
    (∀ j, N.projection ω x j < 0 → j ∈ l) ↔
      N.IsEnabled l x ∧ ∀ k, N.tgt k = x → N.act k ∈ l := by
  constructor
  · refine fun h => ⟨⟨fun j hj => h j ((projection_le_req x j).trans_lt hj),
      fun k hk => h _ (projection_wait_neg hN hω hk)⟩, ?_⟩
    rintro k rfl
    exact h _ (projection_tgt_act_neg hω k)
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩ j hj
    by_contra hjl
    refine hj.not_ge (le_projection_iff.mpr ⟨not_lt.mp fun h => hjl (h₁ j h), fun k =>
      ⟨fun _ _ => by exact_mod_cast (hω k).le, ?_⟩⟩)
    rintro rfl
    refine ⟨fun h => absurd (h₃ k h) hjl, ?_⟩
    by_cases hw : N.wait x k = ⊤
    · simp [hw]
    · exact absurd (h₂ k hw) hjl

/-- For an executable `y` that need not come before `i`, only the requirement counts. -/
private theorem le_projection_of_le_req (hN : N.WellFormed) (hω : ∀ k, 0 < ω k) {i y : V}
    (hy : ¬ N.IsContingent y) (h : ¬ N.projection ω i y < 0) {b : WithTop G}
    (hb : b ≤ N.req i y) : b ≤ N.projection ω i y := by
  refine le_projection_iff.mpr ⟨hb, fun k => ⟨fun _ hk => absurd ⟨k, hk⟩ hy, ?_⟩⟩
  rintro rfl
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact absurd (projection_tgt_act_neg hω k) h
  · by_cases hw : N.wait i k = ⊤
    · simp [hw]
    · exact absurd (projection_wait_neg hN hω hw) h

private theorem end_eq {k : K}
    (h₁ : (s (N.tgt k) : WithTop G) ≤ s (N.act k) + N.projection ω (N.act k) (N.tgt k))
    (h₂ : (s (N.act k) : WithTop G) ≤ s (N.tgt k) + N.projection ω (N.tgt k) (N.act k)) :
    s (N.tgt k) = s (N.act k) + ω k := by
  have h₁ := h₁.trans (add_le_add_right (projection_act_tgt k) _)
  have h₂ := h₂.trans (add_le_add_right (projection_tgt_act k) _)
  norm_cast at h₁ h₂
  exact le_antisymm h₁ (by rwa [← sub_eq_add_neg, le_sub_iff_add_le] at h₂)

/-- A strategy is viable for a network with waits exactly when its schedules meet every entry of
every projection. -/
theorem isViable_iff_le_projection {σ : (K → G) → V → G} :
    N.IsViable σ ↔
      ∀ ω, N.IsSituation ω → ∀ i j, (σ ω j : WithTop G) ≤ σ ω i + N.projection ω i j := by
  refine ⟨fun h ω hω i j => ?_, fun h => ?_⟩
  · rw [coe_le_coe_add_iff, le_projection_iff]
    refine ⟨coe_le_coe_add_iff.mp (h.meets ω hω i j), fun k => ⟨?_, ?_⟩⟩
    · rintro rfl rfl
      rw [h.follows ω hω k, add_sub_cancel_left]
    · rintro rfl
      refine ⟨?_, le_sup_iff.mpr ?_⟩
      · rintro rfl
        rw [h.follows ω hω k, sub_add_cancel_left]
      · exact (h.waits ω hω i k).imp coe_le_coe_add_iff.mp fun hle => by
          have hf := h.follows ω hω k
          exact_mod_cast (by grind : σ ω (N.act k) - σ ω i ≤ -ω k)
  · have hfol : ∀ ω, N.IsSituation ω → ∀ k, σ ω (N.tgt k) = σ ω (N.act k) + ω k :=
      fun ω hω k => end_eq (h ω hω _ _) (h ω hω _ _)
    refine ⟨⟨hfol, fun ω hω i j =>
      (h ω hω i j).trans (add_le_add_right (projection_le_req i j) _)⟩, fun ω hω x k => ?_⟩
    have hw := (h ω hω x (N.act k)).trans (add_le_add_right (projection_wait x k) _)
    rw [coe_le_coe_add_iff, le_sup_iff] at hw
    exact hw.imp coe_le_coe_add_iff.mpr fun hle => by
      have hf := hfol ω hω k
      have hle : σ ω (N.act k) - σ ω x ≤ -ω k := by exact_mod_cast hle
      grind

/-- A wait on a link that has not ended is over by time. -/
private theorem le_wait_of_lt_end {x : V} {k : K}
    (h : (s (N.act k) : WithTop G) ≤ s x + N.projection ω x (N.act k))
    (hlt : s x < s (N.act k) + ω k) : (s (N.act k) : WithTop G) ≤ s x + N.wait x k := by
  have := h.trans (add_le_add_right (projection_wait x k) _)
  rw [coe_le_coe_add_iff] at this ⊢
  refine (le_sup_iff.mp this).resolve_right fun h => ?_
  norm_cast at h
  rw [sub_le_iff_le_add, neg_add_eq_sub, le_sub_iff_add_le] at h
  exact absurd hlt (not_lt.mpr h)

/-- The deadlines of a projection are deadlines for the agent. -/
private theorem le_req_of_le_projection (hN : N.WellFormed) (hω : ∀ k, 0 < ω k) {t : G}
    {l₁ : List V} {s₁ : V → G} (hsub : ∀ i ∈ l, i ∈ l₁) (hl : ∀ v ∈ l₁, v ∈ l)
    (heq : ∀ i ∈ l, s₁ i = s i)
    (hdl : ∀ x ∉ l, (∀ j, N.projection ω x j < 0 → j ∈ l) → ∀ i ∈ l,
      (t : WithTop G) ≤ s i + N.projection ω i x) :
    ∀ y ∉ l₁, ¬ N.IsContingent y → N.IsEnabled l₁ y → ∀ i ∈ l₁,
      (t : WithTop G) ≤ s₁ i + N.req i y := fun y hy hc hen i hi => by
  have := hdl y (fun hyl => hy (hsub y hyl)) ((forall_projection_neg_iff hN hω).mpr
    ⟨⟨fun j hj => hl j (hen.1 j hj), fun k hk => hl _ (hen.2 k hk)⟩,
      fun k hk => absurd ⟨k, hk⟩ hc⟩) i (hl i hi)
  rw [heq i (hl i hi)]
  exact this.trans (add_le_add_right (projection_le_req i y) _)

end Projection

/-! ### Runs -/

private theorem IsRun.nodup (h : N.IsRun ω s l) : l.Nodup := by
  induction h with
  | nil => simp
  | concat _ hx _ _ ih =>
    exact List.nodup_append.mpr ⟨ih, by simp, by rintro i hi j hj rfl; simp_all⟩

private theorem IsRun.monotone (h : N.IsRun ω s l) : l.Pairwise fun i j => s i ≤ s j := by
  induction h with
  | nil => simp
  | concat _ _ ht _ ih =>
    refine List.pairwise_append.mpr ⟨ih, by simp, fun i hi j hj => ?_⟩
    rw [List.mem_singleton.mp hj]
    exact ht.le i hi

private theorem isRun_concat {x : V} : N.IsRun ω s (l ++ [x]) ↔ N.IsRun ω s l ∧ x ∉ l ∧
    N.CanReach ω s l (s x) ∧
      (N.MayExecute s l x ∨ ∃ k, N.tgt k = x ∧ N.act k ∈ l ∧ s x = s (N.act k) + ω k) := by
  refine ⟨fun h => ?_, fun h => .concat h.1 h.2.1 h.2.2.1 h.2.2.2⟩
  generalize hl : l ++ [x] = l' at h
  cases h with
  | nil => simp at hl
  | concat h hx ht hs =>
    obtain ⟨rfl, h'⟩ := List.append_inj' hl rfl
    obtain rfl : x = _ := by simpa using h'
    exact ⟨h, hx, ht, hs⟩

private theorem IsRun.of_append {r : List V} (h : N.IsRun ω s (l ++ r)) : N.IsRun ω s l := by
  induction r using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton r x ih =>
    rw [← List.append_assoc] at h
    exact ih (isRun_concat.mp h).1

private theorem CanReach.congr {s' : V → G} {t : G} (hs : ∀ i ∈ l, s' i = s i)
    (h : N.CanReach ω s l t) : N.CanReach ω s' l t where
  le i hi := hs i hi ▸ h.le i hi
  le_deadline x hx hc he i hi := hs i hi ▸ h.le_deadline x hx hc he i hi
  le_end k ha hk := hs _ ha ▸ h.le_end k ha hk

private theorem MayExecute.congr {s' : V → G} {x : V} (hs : ∀ i ∈ l, s' i = s i) (hx : s' x = s x)
    (h : N.MayExecute s l x) : N.MayExecute s' l x where
  not_isContingent := h.not_isContingent
  isEnabled := h.isEnabled
  le_req i hi := by rw [hs i hi, hx]; exact h.le_req i hi
  le_wait k hk := by
    by_cases hw : N.wait x k = ⊤
    · simp [hw]
    · rw [hs _ (h.isEnabled.2 k hw), hx]
      exact h.le_wait k hk

/-- A run depends only on the times in it, on the durations of the links that have ended, and on
lower bounds for the durations of the others. -/
private theorem IsRun.congr [IsOrderedAddMonoid G] {s' : V → G} {ω' : K → G} (h : N.IsRun ω s l) :
    (∀ i ∈ l, s' i = s i) → (∀ k, N.tgt k ∈ l → ω' k = ω k) →
      (∀ k, N.act k ∈ l → N.tgt k ∉ l → ω k ≤ ω' k) → N.IsRun ω' s' l := by
  induction h with
  | nil => exact fun _ _ _ => .nil
  | @concat l x _ hx ht hs ih =>
    intro hs' h₁ h₂
    have hl : ∀ i ∈ l, s' i = s i := fun i hi => hs' i (List.mem_append_left _ hi)
    have hxs : s' x = s x := hs' x (by simp)
    have hle : ∀ k, N.act k ∈ l → N.tgt k ∉ l → ω k ≤ ω' k := fun k ha hk => by
      by_cases hkx : N.tgt k = x
      · exact (h₁ k (by simp [hkx])).ge
      · exact h₂ k (by simp [ha]) (by simp [hk, hkx])
    refine .concat (ih hl (fun k hk => h₁ k (by simp [hk])) hle) hx ?_ ?_
    · have := ht.congr hl
      rw [hxs]
      exact ⟨this.le, this.le_deadline, fun k ha hk =>
        (this.le_end k ha hk).trans (add_le_add_right (hle k ha hk) _)⟩
    · refine hs.imp (fun h => h.congr hl hxs) ?_
      rintro ⟨k, rfl, ha, hk⟩
      exact ⟨k, rfl, ha, by rw [hxs, hl _ ha, h₁ k (by simp), hk]⟩

/-- Ending the link `k` next. -/
private theorem IsRun.observe [IsOrderedAddMonoid G] [DecidableEq V] (h : N.IsRun ω s l) {k : K}
    (ha : N.act k ∈ l) (hk : N.tgt k ∉ l) (ht : N.CanReach ω s l (s (N.act k) + ω k)) :
    N.IsRun ω (Function.update s (N.tgt k) (s (N.act k) + ω k)) (l ++ [N.tgt k]) := by
  have hs : ∀ i ∈ l, Function.update s (N.tgt k) (s (N.act k) + ω k) i = s i := fun i hi =>
    Function.update_of_ne (fun e : i = N.tgt k => hk (e ▸ hi)) _ _
  refine .concat (h.congr hs (fun _ _ => rfl) fun _ _ _ => le_rfl) hk ?_ (.inr ⟨k, rfl, ha, ?_⟩)
  · rw [Function.update_self]
    exact ht.congr hs
  · rw [Function.update_self, hs _ ha]

/-! ### Dispatchable projections make runs succeed -/

section Succeed

variable [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V]

/-- If the projection is dispatchable, then a run is a dispatch sequence of it. -/
private theorem IsRun.isDispatch (hN : N.WellFormed) (hω : ∀ k, 0 < ω k)
    (hP : TemporalNetworks.IsDispatchable (N.projection ω)) (h : N.IsRun ω s l) :
    IsDispatch (N.projection ω) s l := by
  induction h with
  | nil => exact ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  | @concat l x _ hx ht hs ih =>
  have key : ∀ y ∉ l, (∀ j, N.projection ω y j < 0 → j ∈ l) → ∀ i ∈ l,
      (s x : WithTop G) ≤ s i + N.projection ω i y := by
    intro y hy hen i hi
    by_cases hc : N.IsContingent y
    · obtain ⟨k, rfl⟩ := hc
      obtain ⟨s', r, hs', he, hall⟩ := hP s l ih
      have ha : N.act k ∈ l := hen _ (projection_tgt_act_neg hω k)
      have hle : ∀ i j, (s' j : WithTop G) ≤ s' i + N.projection ω i j := fun i j =>
        he.le_add i (hall i) j (hall j)
      have hend := end_eq (hle (N.act k) (N.tgt k)) (hle _ _)
      have h₁ := hle i (N.tgt k)
      rw [hend, hs' _ ha, hs' i hi] at h₁
      exact le_trans (by exact_mod_cast ht.le_end k ha hy) h₁
    · have := ht.le_deadline y hy hc ((forall_projection_neg_iff hN hω).mp hen).1 i hi
      rw [coe_le_coe_add_iff] at this ⊢
      exact le_projection_of_le_req hN hω hc (fun h => hy (ih.mem_of_neg i hi y h)) this
  obtain ⟨s', r, hs', he, hall, hge⟩ := hP.exists_isExecution_ge ih key
  have hle : ∀ i j, (s' j : WithTop G) ≤ s' i + N.projection ω i j := fun i j =>
    he.le_add i (hall i) j (hall j)
  have hpred : ∀ j, N.projection ω x j < 0 → j ∈ l := by
    rcases hs with hs | ⟨k, rfl, ha, hk⟩
    · exact (forall_projection_neg_iff hN hω).mpr ⟨hs.isEnabled, fun k hk =>
        absurd ⟨k, hk⟩ hs.not_isContingent⟩
    · intro j hj
      by_contra hjl
      refine (nonneg_of_coe_le_coe_add (hle (N.tgt k) j) ?_).not_gt hj
      rw [end_eq (hle (N.act k) (N.tgt k)) (hle _ _), hs' _ ha, ← hk]
      exact hge j ((List.mem_append.mp (hall j)).resolve_left hjl)
  have hout : ∀ i ∈ l, (s i : WithTop G) ≤ s x + N.projection ω x i := by
    intro i hi
    rcases hs with hs | ⟨k, rfl, ha, hk⟩
    · rw [coe_le_coe_add_iff, le_projection_iff]
      refine ⟨coe_le_coe_add_iff.mp (hs.le_req i hi), fun k => ⟨?_, ?_⟩⟩
      · rintro rfl rfl
        exact absurd (ih.mem_of_neg _ hi _ (projection_tgt_act_neg hω k)) hx
      · rintro rfl
        refine ⟨fun h => absurd ⟨k, h⟩ hs.not_isContingent, ?_⟩
        by_cases hk : N.tgt k ∈ l
        · refine le_sup_of_le_right ?_
          have h₁ := end_eq (ih.le_add _ hi _ hk) (ih.le_add _ hk _ hi)
          have h₂ := ht.le _ hk
          rw [h₁] at h₂
          norm_cast
          rwa [sub_le_iff_le_add, neg_add_eq_sub, le_sub_iff_add_le]
        · exact le_sup_of_le_left (coe_le_coe_add_iff.mp (hs.le_wait k hk))
    · have := hle (N.tgt k) i
      rwa [end_eq (hle (N.act k) (N.tgt k)) (hle _ _), hs' _ ha, ← hk, hs' i hi] at this
  have := ih.toIsExecution.concat hx hpred ht.le hout key
  rwa [Function.update_eq_self] at this

/-- If the projection is dispatchable, then a run that is not complete can go on. -/
private theorem IsRun.exists_concat (hN : N.WellFormed) (hω : ∀ k, 0 < ω k)
    (hP : TemporalNetworks.IsDispatchable (N.projection ω)) (h : N.IsRun ω s l) {v : V}
    (hv : v ∉ l) : ∃ s' x, (∀ i ∈ l, s' i = s i) ∧ N.IsRun ω s' (l ++ [x]) := by
  obtain ⟨s', r, hs', he, hall⟩ := hP s l (h.isDispatch hN hω hP)
  have hm := List.pairwise_append.mp he.monotone
  cases r with
  | nil => exact absurd (hall v) (by simpa using hv)
  | cons x r =>
  have hx : x ∉ l := fun hl => (List.nodup_append.mp he.nodup).2.2 x hl x (by simp) rfl
  have hle : ∀ i j, (s' j : WithTop G) ≤ s' i + N.projection ω i j := fun i j =>
    he.le_add i (hall i) j (hall j)
  have hfirst : ∀ y ∉ l, s' x ≤ s' y := fun y hy => by
    rcases List.mem_cons.mp ((List.mem_append.mp (hall y)).resolve_left hy) with rfl | hy
    · exact le_rfl
    · exact (List.pairwise_cons.mp hm.2.1).1 y hy
  have hend : ∀ k, s' (N.tgt k) = s' (N.act k) + ω k := fun k => end_eq (hle _ _) (hle _ _)
  have h' : N.IsRun ω s' l := h.congr hs' (fun _ _ => rfl) fun _ _ _ => le_rfl
  have hreach : N.CanReach ω s' l (s' x) := by
    refine ⟨fun i hi => hm.2.2 i hi x (by simp), fun y hy _ _ i _ => ?_, fun k _ hk => ?_⟩
    · exact le_trans (by exact_mod_cast hfirst y hy)
        ((hle i y).trans (add_le_add_right (projection_le_req i y) _))
    · exact hend k ▸ hfirst _ hk
  by_cases hk : ∃ k, N.act k ∈ l ∧ N.tgt k ∉ l ∧ s' (N.tgt k) ≤ s' x
  · obtain ⟨k, ha, hk, hkx⟩ := hk
    refine ⟨s', N.tgt k, hs', .concat h' hk ?_ (.inr ⟨k, rfl, ha, hend k⟩)⟩
    rwa [le_antisymm hkx (hfirst _ hk)]
  · push Not at hk
    have hpred : ∀ j, N.projection ω x j < 0 → j ∈ l := fun j hj => by
      by_contra hjl
      exact (nonneg_of_coe_le_coe_add (hle x j) (hfirst j hjl)).not_gt hj
    obtain ⟨hen, hact⟩ := (forall_projection_neg_iff hN hω).mp hpred
    refine ⟨s', x, hs', .concat h' hx hreach (.inl ⟨?_, hen, fun i _ => ?_, fun k hkl => ?_⟩)⟩
    · rintro ⟨k, rfl⟩
      exact (hk k (hact k rfl) hx).false
    · exact (hle x i).trans (add_le_add_right (projection_le_req x i) _)
    · by_cases hw : N.wait x k = ⊤
      · simp [hw]
      exact le_wait_of_lt_end (hle x _) (hend k ▸ hk k (hen.2 k hw) hkl)

private theorem IsRun.exists_complete [Finite V] (hN : N.WellFormed) (hω : ∀ k, 0 < ω k)
    (hP : TemporalNetworks.IsDispatchable (N.projection ω)) (h : N.IsRun ω s l) :
    ∃ s' r, (∀ i ∈ l, s' i = s i) ∧ N.IsRun ω s' (l ++ r) ∧ (∀ v, v ∈ l ++ r) :=
  exists_complete_of_exists_concat (P := fun s l => N.IsRun ω s l) (fun h => h.nodup)
    (fun h hv => h.exists_concat hN hω hP hv) h

end Succeed

/-! ### Successful runs make projections dispatchable -/

section Dispatch

variable [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V]

/-- A schedule that a run can still lead to. -/
private structure IsOutcome (N : ExtendedSTNU V K G) (ω : K → G) (s : V → G) (l : List V)
    (σ : V → G) : Prop where
  eq : ∀ i ∈ l, σ i = s i
  le_add : ∀ i j, (σ j : WithTop G) ≤ σ i + N.projection ω i j
  le : ∀ i ∈ l, ∀ v ∉ l, s i ≤ σ v

omit [IsOrderedAddMonoid G] in
private theorem RunsSucceed.exists_isOutcome (hR : N.RunsSucceed) (hω : N.IsSituation ω)
    (h : N.IsRun ω s l) : ∃ σ, N.IsOutcome ω s l σ := by
  obtain ⟨σ, r, hσ, hr, hall, hle⟩ := hR ω hω s l h
  refine ⟨σ, hσ, hle, fun i hi v hv => hσ i hi ▸ ?_⟩
  exact (List.pairwise_append.mp hr.monotone).2.2 i hi v
    ((List.mem_append.mp (hall v)).resolve_left hv)

private theorem IsOutcome.end_eq {σ : V → G} (h : N.IsOutcome ω s l σ)
    (k : K) : σ (N.tgt k) = σ (N.act k) + ω k :=
  ExtendedSTNU.end_eq (h.le_add _ _) (h.le_add _ _)

private theorem IsOutcome.mem_of_neg {σ : V → G} (h : N.IsOutcome ω s l σ) {i j : V} (hi : i ∈ l)
    (hij : N.projection ω i j < 0) : j ∈ l := by
  by_contra hj
  exact (nonneg_of_coe_le_coe_add (h.le_add i j) ((h.eq i hi).le.trans (h.le i hi j hj))).not_gt hij

/-- The run `l₁` at the times `s₁` has reached time `t` and contains `l`. All else that it contains
are links that ended at time `t`. -/
private structure IsSync (N : ExtendedSTNU V K G) (ω : K → G) (s : V → G) (l : List V) (t : G)
    (s₁ : V → G) (l₁ : List V) : Prop where
  isRun : N.IsRun ω s₁ l₁
  subset : ∀ i ∈ l, i ∈ l₁
  eq : ∀ i ∈ l, s₁ i = s i
  extra : ∀ v ∈ l₁, v ∉ l → N.IsContingent v ∧ s₁ v = t
  le : ∀ i ∈ l₁, s₁ i ≤ t
  le_end : ∀ k, N.act k ∈ l₁ → N.tgt k ∉ l₁ → t ≤ s₁ (N.act k) + ω k

private theorem IsSync.canReach (hN : N.WellFormed) (hω : N.IsSituation ω) (hR : N.RunsSucceed)
    {t : G} {s₁ : V → G} {l₁ : List V} (h : N.IsSync ω s l t s₁ l₁)
    (hdl : ∀ x ∉ l, (∀ j, N.projection ω x j < 0 → j ∈ l) → ∀ i ∈ l,
      (t : WithTop G) ≤ s i + N.projection ω i x) : N.CanReach ω s₁ l₁ t := by
  have hpos := hN.pos hω
  refine ⟨h.le, fun y hy hc hen i hi => ?_, h.le_end⟩
  by_cases hl : ∀ v ∈ l₁, v ∈ l
  · exact le_req_of_le_projection hN hpos h.subset hl h.eq hdl y hy hc hen i hi
  · push Not at hl
    obtain ⟨v, hv, hvl⟩ := hl
    obtain ⟨σ, hσ⟩ := hR.exists_isOutcome hω h.isRun
    refine le_trans (b := (σ y : WithTop G)) ?_ ?_
    · exact_mod_cast (h.extra v hv hvl).2.ge.trans (hσ.le v hv y hy)
    · rw [← hσ.eq i hi]
      exact (hσ.le_add i y).trans (add_le_add_right (projection_le_req i y) _)

omit [Fintype K] in
private theorem IsSync.observe (hω : ∀ k, 0 < ω k) {t : G} {s₁ : V → G} {l₁ : List V}
    (h : N.IsSync ω s l t s₁ l₁) (ht : N.CanReach ω s₁ l₁ t) {k : K} (ha : N.act k ∈ l₁)
    (hk : N.tgt k ∉ l₁) (hkt : s₁ (N.act k) + ω k = t) :
    N.IsSync ω s l t (Function.update s₁ (N.tgt k) t) (l₁ ++ [N.tgt k]) := by
  have hs : ∀ i ∈ l₁, Function.update s₁ (N.tgt k) t i = s₁ i := fun i hi =>
    Function.update_of_ne (fun e : i = N.tgt k => hk (e ▸ hi)) _ _
  have hself : Function.update s₁ (N.tgt k) t (N.tgt k) = t := Function.update_self _ _ _
  refine ⟨hkt ▸ h.isRun.observe ha hk (hkt ▸ ht), fun i hi => by simp [h.subset i hi],
    fun i hi => (hs i (h.subset i hi)).trans (h.eq i hi), fun v hv hvl => ?_, fun i hi => ?_,
    fun k' ha' hk' => ?_⟩
  · rcases List.mem_append.mp hv with hv | hv
    · exact hs v hv ▸ h.extra v hv hvl
    · rw [List.mem_singleton.mp hv]
      exact ⟨⟨k, rfl⟩, hself⟩
  · rcases List.mem_append.mp hi with hi | hi
    · exact hs i hi ▸ h.le i hi
    · rw [List.mem_singleton.mp hi, hself]
  · rcases List.mem_append.mp ha' with ha' | ha'
    · exact hs _ ha' ▸ h.le_end k' ha' fun hm => hk' (by simp [hm])
    · rw [List.mem_singleton.mp ha', hself]
      exact le_add_of_nonneg_right (hω k').le

/-- Links that end at time `t` can end before the agent does anything at time `t`. -/
private theorem IsSync.exists_lt_end [Fintype V] (hN : N.WellFormed) (hω : N.IsSituation ω)
    (hR : N.RunsSucceed) {t : G}
    (hdl : ∀ x ∉ l, (∀ j, N.projection ω x j < 0 → j ∈ l) → ∀ i ∈ l,
      (t : WithTop G) ≤ s i + N.projection ω i x) :
    ∀ (n : ℕ) {s₁ : V → G} {l₁ : List V}, N.IsSync ω s l t s₁ l₁ →
      Fintype.card V ≤ l₁.length + n → ∃ s₂ l₂, N.IsSync ω s l t s₂ l₂ ∧
        ∀ k, N.act k ∈ l₂ → N.tgt k ∉ l₂ → t < s₂ (N.act k) + ω k := by
  have hpos := hN.pos hω
  intro n
  induction n with
  | zero =>
    intro s₁ l₁ h hn
    exact ⟨s₁, l₁, h, fun k _ hk => absurd
      (h.isRun.nodup.mem_of_subset_of_card_le_length (fun _ _ => Finset.mem_univ _) hn
        (Finset.mem_univ _)) hk⟩
  | succ n ih =>
    intro s₁ l₁ h hn
    by_cases hall : ∀ k, N.act k ∈ l₁ → N.tgt k ∉ l₁ → t < s₁ (N.act k) + ω k
    · exact ⟨s₁, l₁, h, hall⟩
    · push Not at hall
      obtain ⟨k, ha, hk, hkt⟩ := hall
      exact ih (h.observe hpos (h.canReach hN hω hR hdl) ha hk
        (le_antisymm hkt (h.le_end k ha hk))) (by simp; omega)

/-- The run `l₁` at the times `s₁` contains the dispatch sequence `l`. All else that it contains are
links that ended at the current time. -/
private structure Follows (N : ExtendedSTNU V K G) (ω : K → G) (s : V → G) (l : List V)
    (s₁ : V → G) (l₁ : List V) : Prop where
  isRun : N.IsRun ω s₁ l₁
  subset : ∀ i ∈ l, i ∈ l₁
  eq : ∀ i ∈ l, s₁ i = s i
  extra : ∀ v ∈ l₁, v ∉ l →
    N.IsContingent v ∧ (∀ i ∈ l₁, s₁ i ≤ s₁ v) ∧ ∃ i ∈ l, s₁ v ≤ s i

omit [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] in
/-- A run follows one more time-point `a` if it contains `a`, and otherwise only links that end at
the same time. -/
private theorem Follows.of_mem {a : V} {s₁ : V → G} {l₁ : List V} (h : N.IsRun ω s₁ l₁)
    (hsub : ∀ i ∈ l, i ∈ l₁) (heq : ∀ i ∈ l, s₁ i = s i) (ha : a ∈ l₁) (hsa : s₁ a = s a)
    (hle : ∀ i ∈ l₁, s₁ i ≤ s a)
    (hextra : ∀ v ∈ l₁, v ∉ l → v ≠ a → N.IsContingent v ∧ s₁ v = s a) :
    N.Follows ω s (l ++ [a]) s₁ l₁ := by
  refine ⟨h, ?_, ?_, fun v hv hvl => ?_⟩
  · simpa [or_imp, forall_and] using ⟨hsub, ha⟩
  · simpa [or_imp, forall_and] using ⟨heq, hsa⟩
  · simp only [List.mem_append, List.mem_singleton, not_or] at hvl
    obtain ⟨hc, hva⟩ := hextra v hv hvl.1 hvl.2
    exact ⟨hc, fun i hi => hva ▸ hle i hi, a, by simp, hva.le⟩

/-- At the time of the next time-point `a`, the links that the run has ended in advance end exactly
then, and no running link should have ended before. -/
private theorem Follows.isSync (hN : N.WellFormed) (hω : N.IsSituation ω)
    (hR : N.RunsSucceed) {a : V} (h : IsDispatch (N.projection ω) s (l ++ [a])) {s₁ : V → G}
    {l₁ : List V} (hf : N.Follows ω s l s₁ l₁) : N.IsSync ω s l (s a) s₁ l₁ := by
  have hpos := hN.pos hω
  obtain ⟨hrun, hsub, heq, hextra⟩ := hf
  have hle : ∀ i ∈ l, s i ≤ s a := fun i hi =>
    (List.pairwise_append.mp h.monotone).2.2 i hi a (by simp)
  have hdl := h.le_deadline l a rfl
  obtain ⟨σ, hσ⟩ := hR.exists_isOutcome hω hrun
  -- Whatever the run contains besides `l` ends exactly at the time of `a`.
  have hge : ∀ v ∈ l₁, v ∉ l → s a ≤ s₁ v := by
    intro v hv hvl
    obtain ⟨⟨k, rfl⟩, -, -⟩ := hextra v hv hvl
    have hen : ∀ j, N.projection ω (N.tgt k) j < 0 → j ∈ l := by
      intro j hj
      by_contra hjl
      have hj₁ := hσ.mem_of_neg hv hj
      refine (nonneg_of_coe_le_coe_add (hσ.le_add (N.tgt k) j) ?_).not_gt hj
      rw [hσ.eq _ hv, hσ.eq _ hj₁]
      exact (hextra j hj₁ hjl).2.1 _ hv
    have ha := hen _ (projection_tgt_act_neg hpos k)
    have h₁ := (hdl _ hvl hen _ ha).trans (add_le_add_right (projection_act_tgt k) _)
    rw [← hσ.eq _ hv, hσ.end_eq, hσ.eq _ (hsub _ ha), heq _ ha]
    exact_mod_cast h₁
  refine ⟨hrun, hsub, heq, fun v hv hvl => ⟨(hextra v hv hvl).1, le_antisymm ?_ (hge v hv hvl)⟩,
    fun i hi => ?_, ?_⟩
  · obtain ⟨i, hi, hvi⟩ := (hextra v hv hvl).2.2
    exact hvi.trans (hle i hi)
  · by_cases hil : i ∈ l
    · exact heq i hil ▸ hle i hil
    · obtain ⟨i', hi', hvi⟩ := (hextra i hi hil).2.2
      exact hvi.trans (hle i' hi')
  · by_contra hcon
    push Not at hcon
    obtain ⟨k₀, ha₀, hk₀, hlt₀⟩ := hcon
    obtain ⟨k, ⟨ha, hk⟩, hmin⟩ := Set.exists_min_image {k | N.act k ∈ l₁ ∧ N.tgt k ∉ l₁}
      (fun k => s₁ (N.act k) + ω k) (Set.toFinite _) ⟨k₀, ha₀, hk₀⟩
    have hlt : s₁ (N.act k) + ω k < s a := (hmin k₀ ⟨ha₀, hk₀⟩).trans_lt hlt₀
    have hnow : ∀ i ∈ l₁, s₁ i ≤ s₁ (N.act k) + ω k := fun i hi =>
      (hσ.le i hi _ hk).trans (by rw [hσ.end_eq, hσ.eq _ ha])
    have hl : ∀ v ∈ l₁, v ∈ l := fun v hv => by
      by_contra hvl
      exact ((hge v hv hvl).trans (hnow v hv)).not_gt hlt
    have hreach : N.CanReach ω s₁ l₁ (s₁ (N.act k) + ω k) := by
      refine ⟨hnow, fun y hy hc hen i hi => ?_, fun k' ha' hk' => hmin k' ⟨ha', hk'⟩⟩
      exact le_trans (by exact_mod_cast hlt.le)
        (le_req_of_le_projection hN hpos hsub hl heq hdl y hy hc hen i hi)
    obtain ⟨σ', hσ'⟩ := hR.exists_isOutcome hω (hrun.observe ha hk hreach)
    have hen : ∀ j, N.projection ω (N.tgt k) j < 0 → j ∈ l := fun j hj => by
      rcases List.mem_append.mp (hσ'.mem_of_neg (by simp) hj) with hj' | hj'
      · exact hl j hj'
      · rw [List.mem_singleton.mp hj'] at hj
        exact absurd hj (nonneg_of_coe_le_coe_add (hσ.le_add _ _) le_rfl).not_gt
    have h₁ := (hdl _ (fun hkl => hk (hsub _ hkl)) hen _ (hl _ ha)).trans
      (add_le_add_right (projection_act_tgt k) _)
    rw [← heq _ (hl _ ha)] at h₁
    exact absurd hlt (not_lt.mpr (by exact_mod_cast h₁))

/-- Executing an executable `a` next, after the links that end at the same time. -/
private theorem IsSync.exists_execute [Finite V] (hN : N.WellFormed) (hω : N.IsSituation ω)
    (hR : N.RunsSucceed) {a : V} (h : IsDispatch (N.projection ω) s (l ++ [a])) {s₁ : V → G}
    {l₁ : List V} (hsync : N.IsSync ω s l (s a) s₁ l₁) (hc : ¬ N.IsContingent a) (hal : a ∉ l)
    (hpred : ∀ j, N.projection ω a j < 0 → j ∈ l) :
    ∃ s₂ l₂, N.Follows ω s (l ++ [a]) s₂ l₂ := by
  have := Fintype.ofFinite V
  have hpos := hN.pos hω
  have hdl := h.le_deadline l a rfl
  obtain ⟨s₂, l₂, h₂, hlt⟩ := hsync.exists_lt_end hN hω hR hdl (Fintype.card V)
    (Nat.le_add_left _ _)
  have ha₂ : a ∉ l₂ := fun ha => hc (h₂.extra a ha hal).1
  obtain ⟨hen, -⟩ := (forall_projection_neg_iff hN hpos).mp hpred
  have hs : ∀ i ∈ l₂, Function.update s₂ a (s a) i = s₂ i := fun i hi =>
    Function.update_of_ne (fun e : i = a => ha₂ (e ▸ hi)) _ _
  have hself : Function.update s₂ a (s a) a = s a := Function.update_self _ _ _
  refine ⟨_, l₂ ++ [a], .of_mem
    (.concat (h₂.isRun.congr hs (fun _ _ => rfl) fun _ _ _ => le_rfl) ha₂
      (by rw [hself]; exact (h₂.canReach hN hω hR hdl).congr hs) (.inl ⟨hc,
      ⟨fun j hj => h₂.subset j (hen.1 j hj), fun k hk => h₂.subset _ (hen.2 k hk)⟩,
      fun i hi => ?_, fun k hk => ?_⟩)) (fun i hi => by simp [h₂.subset i hi])
    (fun i hi => (hs i (h₂.subset i hi)).trans (h₂.eq i hi)) (by simp) hself (fun i hi => ?_)
    fun v hv hvl hva => ?_⟩
  · rw [hself, hs i hi]
    by_cases hil : i ∈ l
    · rw [h₂.eq i hil]
      exact (h.le_add a (by simp) i (by simp [hil])).trans
        (add_le_add_right (projection_le_req a i) _)
    · rw [(h₂.extra i hi hil).2]
      exact le_add_of_nonneg_right (not_lt.mp fun h => hil (hen.1 i h))
  · by_cases hw : N.wait a k = ⊤
    · simp [hw]
    have hk' := hen.2 k hw
    rw [hself, hs _ (h₂.subset _ hk'), h₂.eq _ hk']
    exact le_wait_of_lt_end (h.le_add a (by simp) _ (by simp [hk']))
      (h₂.eq _ hk' ▸ hlt k (h₂.subset _ hk') hk)
  · rcases List.mem_append.mp hi with hi | hi
    · exact hs i hi ▸ h₂.le i hi
    · rw [List.mem_singleton.mp hi, hself]
  · have hv := (List.mem_append.mp hv).resolve_right (by simpa using hva)
    exact hs v hv ▸ h₂.extra v hv hvl

/-- A dispatch sequence of a projection is a run, up to links that end at the current time. -/
private theorem exists_follows [Finite V] (hN : N.WellFormed) (hω : N.IsSituation ω)
    (hR : N.RunsSucceed) (h : IsDispatch (N.projection ω) s l) :
    ∃ s₁ l₁, N.Follows ω s l s₁ l₁ := by
  have hpos := hN.pos hω
  induction l using List.reverseRecOn with
  | nil => exact ⟨s, [], .nil, by simp, by simp, by simp⟩
  | append_singleton l a ih =>
  obtain ⟨s₁, l₁, hf⟩ := ih h.of_concat
  have hal : a ∉ l := fun hl => (List.nodup_append.mp h.nodup).2.2 a hl a (by simp) rfl
  have hdl := h.le_deadline l a rfl
  have hsync := hf.isSync hN hω hR h
  by_cases ha₁ : a ∈ l₁
  · exact ⟨s₁, l₁, .of_mem hsync.isRun hsync.subset hsync.eq ha₁ (hsync.extra a ha₁ hal).2
      hsync.le fun v hv hvl _ => hsync.extra v hv hvl⟩
  have hpred : ∀ j, N.projection ω a j < 0 → j ∈ l := fun j hj => by
    rcases List.mem_append.mp (h.mem_of_neg a (by simp) j hj) with hj' | hj'
    · exact hj'
    · rw [List.mem_singleton.mp hj'] at hj
      exact absurd hj (nonneg_of_coe_le_coe_add (h.le_add a (by simp) a (by simp)) le_rfl).not_gt
  by_cases hc : N.IsContingent a
  · obtain ⟨k, rfl⟩ := hc
    have ha := hpred _ (projection_tgt_act_neg hpos k)
    have hend : s₁ (N.act k) + ω k = s (N.tgt k) := by
      rw [hsync.eq _ ha]
      exact (end_eq (h.le_add _ (by simp [ha]) _ (by simp))
        (h.le_add _ (by simp) _ (by simp [ha]))).symm
    have h₂ := hsync.observe hpos (hsync.canReach hN hω hR hdl) (hsync.subset _ ha) ha₁ hend
    exact ⟨_, _, .of_mem h₂.isRun h₂.subset h₂.eq (by simp) (Function.update_self _ _ _) h₂.le
      fun v hv hvl _ => h₂.extra v hv hvl⟩
  · exact hsync.exists_execute hN hω hR h hc hal hpred

end Dispatch

/-- **Dispatchability is successful execution** ([HunsbergerPosenato2024], Corollary 1): every
projection of a network is dispatchable exactly when every run of the execution algorithm, in which
the agent does not know the durations, can be completed and meets every constraint. -/
theorem isDispatchable_iff_runsSucceed [IsOrderedAddMonoid G] [Finite V] [Fintype K]
    [DecidableEq V] (hN : N.WellFormed) : N.IsDispatchable ↔ N.RunsSucceed := by
  constructor
  · intro h ω hω s l hl
    have hpos := hN.pos hω
    obtain ⟨s', r, hs', hr, hall⟩ := hl.exists_complete hN hpos (h ω hω)
    exact ⟨s', r, hs', hr, hall, fun i j =>
      (hr.isDispatch hN hpos (h ω hω)).le_add i (hall i) j (hall j)⟩
  · intro h ω hω s l hl
    obtain ⟨s₁, l₁, h₁, hsub, heq, hextra⟩ := exists_follows hN hω h hl
    obtain ⟨σ, r, hσ, hr, hall, hle⟩ := h ω hω s₁ l₁ h₁
    have hmem : ∀ v, v ∈ l ++ (l₁ ++ r).filter (· ∉ l) := fun v => by
      by_cases hv : v ∈ l <;> simp [hv, List.mem_append.mp (hall v)]
    refine ⟨σ, (l₁ ++ r).filter (· ∉ l), fun i hi => (hσ i (hsub i hi)).trans (heq i hi),
      ⟨List.nodup_append.mpr ⟨hl.nodup, hr.nodup.filter _, ?_⟩,
        List.pairwise_append.mpr ⟨hl.monotone.imp_of_mem fun hi hj hij => ?_,
          hr.monotone.filter _, fun i hi v hv => ?_⟩, fun i _ j _ => hle i j,
        fun _ _ j _ => hmem j⟩, hmem⟩
    · rintro i hi j hj rfl
      simp [hi] at hj
    · rwa [hσ _ (hsub _ hi), heq _ hi, hσ _ (hsub _ hj), heq _ hj]
    · have hvl : v ∉ l := by simpa using (List.mem_filter.mp hv).2
      rcases List.mem_append.mp (List.mem_filter.mp hv).1 with hv | hv
      · rw [hσ i (hsub i hi), hσ v hv]
        exact (hextra v hv hvl).2.1 i (hsub i hi)
      · exact (List.pairwise_append.mp hr.monotone).2.2 i (hsub i hi) v hv

/-! ### Dispatchable networks are controllable -/

section Strategy

/-- The durations that a state shows, with the greatest duration for links that have not ended. -/
private noncomputable def shown (N : ExtendedSTNU V K G) (s : V → G) (l : List V) (k : K) : G :=
  open Classical in if N.tgt k ∈ l then s (N.tgt k) - s (N.act k) else N.upper k

/-- The agent may plan `p.1` at time `p.2`, or wait until then: this is right if no running link
ends early. The durations are not mentioned. -/
private def IsPlan (N : ExtendedSTNU V K G) (s : V → G) (l : List V) (p : V × G) : Prop :=
  ∃ s', (∀ i ∈ l, s' i = s i) ∧ s' p.1 = p.2 ∧ N.IsRun (N.shown s l) s' (l ++ [p.1])

/-- The link `k` is the next to end, by time `t`. -/
private def EndsNext (N : ExtendedSTNU V K G) (ω : K → G) (s : V → G) (l : List V) (t : G)
    (k : K) : Prop :=
  (N.act k ∈ l ∧ N.tgt k ∉ l) ∧ s (N.act k) + ω k ≤ t ∧
    ∀ k', N.act k' ∈ l ∧ N.tgt k' ∉ l → s (N.act k) + ω k ≤ s (N.act k') + ω k'

open Classical in
/-- One event: a link ends, or the plan is carried out. -/
private noncomputable def next [DecidableEq V] (N : ExtendedSTNU V K G) (ω : K → G)
    (q : (V → G) × List V) :
    (V → G) × List V :=
  if h : ∃ p, N.IsPlan q.1 q.2 p then
    if hk : ∃ k, N.EndsNext ω q.1 q.2 h.choose.2 k then
      (Function.update q.1 (N.tgt hk.choose) (q.1 (N.act hk.choose) + ω hk.choose),
        q.2 ++ [N.tgt hk.choose])
    else (Function.update q.1 h.choose.1 h.choose.2, q.2 ++ [h.choose.1])
  else q

variable [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V]

private theorem RunsSucceed.exists_isPlan (hN : N.WellFormed) (hR : N.RunsSucceed)
    (hω : N.IsSituation ω)
    (h : N.IsRun ω s l) {v : V} (hv : v ∉ l) : ∃ p, N.IsPlan s l p := by
  obtain ⟨σ, hσ⟩ := hR.exists_isOutcome hω h
  have hend : ∀ k, N.tgt k ∈ l → N.shown s l k = ω k := fun k hk => by
    have ha := hσ.mem_of_neg hk
      (projection_tgt_act_neg (hN.pos hω) k)
    rw [shown, ite_eq_left hk, ← hσ.eq _ hk, ← hσ.eq _ ha, hσ.end_eq, add_sub_cancel_left]
  have hsit : N.IsSituation (N.shown s l) := fun k => by
    by_cases hk : N.tgt k ∈ l
    · exact hend k hk ▸ hω k
    · rw [shown, ite_eq_right hk]
      exact ⟨(hω k).1.trans (hω k).2, le_rfl⟩
  obtain ⟨s', r, hs', hr, hall, -⟩ := hR _ hsit s l (h.congr (fun _ _ => rfl) hend
    fun k _ hk => by rw [shown, ite_eq_right hk]; exact (hω k).2)
  cases r with
  | nil => exact absurd (hall v) (by simpa using hv)
  | cons x r =>
    exact ⟨(x, s' x), s', hs', rfl, IsRun.of_append (r := r) (by simpa using hr)⟩

/-- An event continues a run. -/
private theorem next_spec (hN : N.WellFormed) (hR : N.RunsSucceed) (hω : N.IsSituation ω)
    (h : N.IsRun ω s l) {v : V} (hv : v ∉ l) :
    ∃ x, (N.next ω (s, l)).2 = l ++ [x] ∧ (∀ i ∈ l, (N.next ω (s, l)).1 i = s i) ∧
      N.IsRun ω (N.next ω (s, l)).1 (N.next ω (s, l)).2 := by
  classical
  have hp := hR.exists_isPlan hN hω h hv
  obtain ⟨σ, hσ⟩ := hR.exists_isOutcome hω h
  obtain ⟨s', hs', hsp, hrun⟩ := hp.choose_spec
  obtain ⟨-, hx, ht, hstep⟩ := isRun_concat.mp hrun
  rw [hsp] at ht
  have ht := ht.congr fun i hi => (hs' i hi).symm
  have hup : ∀ {y : V} {e : G}, y ∉ l → ∀ i ∈ l, Function.update s y e i = s i :=
    fun {y} _ hy i hi => Function.update_of_ne (fun e : i = y => hy (e ▸ hi)) _ _
  simp only [next, dite_eq_left hp]
  split_ifs with hk
  · obtain ⟨⟨ha, hkl⟩, hle, hmin⟩ := hk.choose_spec
    dsimp only
    refine ⟨_, rfl, hup hkl, h.observe ha hkl ⟨fun i hi => ?_, fun y hy hc he i hi => ?_,
      fun k' ha' hk' => hmin k' ⟨ha', hk'⟩⟩⟩
    · exact (hσ.le i hi _ hkl).trans (by rw [hσ.end_eq, hσ.eq _ ha])
    · exact le_trans (by exact_mod_cast hle) (ht.le_deadline y hy hc he i hi)
  · have hlt : ∀ k, N.act k ∈ l → N.tgt k ∉ l → hp.choose.2 < s (N.act k) + ω k := by
      by_contra hcon
      push Not at hcon
      obtain ⟨k₀, ha₀, hk₀, hle₀⟩ := hcon
      obtain ⟨k, hkA, hmin⟩ := Set.exists_min_image {k | N.act k ∈ l ∧ N.tgt k ∉ l}
        (fun k => s (N.act k) + ω k) (Set.toFinite _) ⟨k₀, ha₀, hk₀⟩
      exact hk ⟨k, hkA, (hmin k₀ ⟨ha₀, hk₀⟩).trans hle₀, hmin⟩
    dsimp only
    refine ⟨_, rfl, hup hx, .concat (h.congr (hup hx) (fun _ _ => rfl) fun _ _ _ => le_rfl) hx ?_
      (.inl ?_)⟩
    · rw [Function.update_self]
      exact CanReach.congr (hup hx) ⟨ht.le, ht.le_deadline, fun k ha hk => (hlt k ha hk).le⟩
    · rcases hstep with hs | ⟨k, hkx, ha, hk⟩
      · exact hs.congr (fun i hi => (hup hx i hi).trans (hs' i hi).symm)
          (by rw [Function.update_self, hsp])
      · have hkl : N.tgt k ∉ l := hkx ▸ hx
        rw [hsp, hs' _ ha, shown, ite_eq_right hkl] at hk
        exact absurd (hlt k ha hkl) (not_lt.mpr (hk ▸ add_le_add_right (hω k).2 _))

omit [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] in
private theorem EndsNext.congr {ω₁ ω₂ : K → G} {t T : G} (htT : t ≤ T)
    (h₁ : ∀ k, N.act k ∈ l → N.tgt k ∉ l → s (N.act k) + ω₁ k ≤ T → ω₁ k = ω₂ k)
    (h₂ : ∀ k, N.act k ∈ l → N.tgt k ∉ l → s (N.act k) + ω₂ k ≤ T → ω₁ k = ω₂ k) {k : K}
    (h : N.EndsNext ω₁ s l t k) : N.EndsNext ω₂ s l t k := by
  obtain ⟨hk, hle, hmin⟩ := h
  have e := h₁ k hk.1 hk.2 (hle.trans htT)
  refine ⟨hk, e ▸ hle, fun k' hk' => ?_⟩
  rw [← e]
  by_contra hlt
  have e' := h₂ k' hk'.1 hk'.2 ((not_le.mp hlt).le.trans (hle.trans htT))
  exact hlt (e' ▸ hmin k' hk')

omit [IsOrderedAddMonoid G] [Fintype K] in
/-- An event by time `T` is the same for durations that show the same up to time `T`. -/
private theorem next_congr {ω₁ ω₂ : K → G} {T : G} (hp : ∃ p, N.IsPlan s l p)
    (hT : ∀ x, (N.next ω₁ (s, l)).2 = l ++ [x] → (N.next ω₁ (s, l)).1 x ≤ T)
    (h₁ : ∀ k, N.act k ∈ l → N.tgt k ∉ l → s (N.act k) + ω₁ k ≤ T → ω₁ k = ω₂ k)
    (h₂ : ∀ k, N.act k ∈ l → N.tgt k ∉ l → s (N.act k) + ω₂ k ≤ T → ω₁ k = ω₂ k) :
    N.next ω₁ (s, l) = N.next ω₂ (s, l) := by
  classical
  have back : ∀ {t k}, t ≤ T → N.EndsNext ω₂ s l t k → N.EndsNext ω₁ s l t k := fun ht h =>
    h.congr ht (fun k a b c => (h₂ k a b c).symm) fun k a b c => (h₁ k a b c).symm
  by_cases hk : ∃ k, N.EndsNext ω₁ s l hp.choose.2 k
  · have hle : s (N.act hk.choose) + ω₁ hk.choose ≤ T := by
      have := hT (N.tgt hk.choose) (by simp only [next, dite_eq_left hp, dite_eq_left hk])
      simpa only [next, dite_eq_left hp, dite_eq_left hk, Function.update_self] using this
    have hmin := hk.choose_spec
    -- Both sides choose among the links that end first, and these are the same.
    have key : N.EndsNext ω₁ s l hp.choose.2 = N.EndsNext ω₂ s l hp.choose.2 := by
      have aux : ∀ k, N.EndsNext ω₁ s l hp.choose.2 k ↔ N.EndsNext ω₁ s l
          (s (N.act hk.choose) + ω₁ hk.choose) k := fun k =>
        ⟨fun h => ⟨h.1, h.2.2 _ hmin.1, h.2.2⟩, fun h => ⟨h.1, h.2.1.trans hmin.2.1, h.2.2⟩⟩
      have e := h₁ _ hmin.1.1 hmin.1.2 hle
      funext k
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · have := EndsNext.congr hle h₁ h₂ ((aux k).mp h)
        exact ⟨this.1, this.2.1.trans hmin.2.1, this.2.2⟩
      · have h' : N.EndsNext ω₂ s l (s (N.act hk.choose) + ω₁ hk.choose) k :=
          ⟨h.1, e ▸ h.2.2 _ hmin.1, h.2.2⟩
        exact (aux k).mpr (back hle h')
    have hk₂ : ∃ k, N.EndsNext ω₂ s l hp.choose.2 k := key ▸ hk
    have hc : hk.choose = hk₂.choose := by congr 1
    have e := h₁ _ hmin.1.1 hmin.1.2 hle
    simp only [next, dite_eq_left hp, dite_eq_left hk, dite_eq_left hk₂, ← hc, e]
  · have hle : hp.choose.2 ≤ T := by
      have := hT hp.choose.1 (by simp only [next, dite_eq_left hp, dite_eq_right hk])
      simpa only [next, dite_eq_left hp, dite_eq_right hk, Function.update_self] using this
    have hk₂ : ¬ ∃ k, N.EndsNext ω₂ s l hp.choose.2 k := fun ⟨k, h⟩ =>
      hk ⟨k, back hle h⟩
    simp only [next, dite_eq_left hp, dite_eq_right hk, dite_eq_right hk₂]

/-- The run that carries out the plans, after `n` events. -/
private noncomputable def state (N : ExtendedSTNU V K G) (ω : K → G) (n : ℕ) :
    (V → G) × List V :=
  (N.next ω)^[n] (0, [])

omit [IsOrderedAddMonoid G] [Fintype K] in
private theorem state_succ (n : ℕ) : N.state ω (n + 1) = N.next ω (N.state ω n) :=
  Function.iterate_succ_apply' _ _ _

private theorem state_spec [Fintype V] (hN : N.WellFormed) (hR : N.RunsSucceed)
    (hω : N.IsSituation ω) :
    ∀ n ≤ Fintype.card V, N.IsRun ω (N.state ω n).1 (N.state ω n).2 ∧ (N.state ω n).2.length = n
  | 0, _ => ⟨.nil, rfl⟩
  | n + 1, hn => by
    obtain ⟨h, hl⟩ := state_spec hN hR hω n (by omega)
    obtain ⟨v, hv⟩ := Cardinal.exists_notMem_of_length_lt (N.state ω n).2
      (by rw [Cardinal.mk_fintype]; exact_mod_cast hl.trans_lt hn)
    obtain ⟨x, hx, -, hr⟩ := next_spec hN hR hω h hv
    rw [state_succ]
    exact ⟨hr, by rw [hx]; simp [hl]⟩

/-- Later events keep what has happened. -/
private theorem state_prefix [Fintype V] (hN : N.WellFormed) (hR : N.RunsSucceed)
    (hω : N.IsSituation ω) {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ Fintype.card V) :
    (N.state ω n).2 <+: (N.state ω m).2 ∧
      ∀ i ∈ (N.state ω n).2, (N.state ω m).1 i = (N.state ω n).1 i := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨List.prefix_rfl, fun _ _ => rfl⟩
  | succ m _ ih =>
    obtain ⟨h₁, h₂⟩ := ih (by omega)
    obtain ⟨h, hl⟩ := state_spec hN hR hω m (by omega)
    obtain ⟨v, hv⟩ := Cardinal.exists_notMem_of_length_lt (N.state ω m).2
      (by rw [Cardinal.mk_fintype]; exact_mod_cast hl.trans_lt hm)
    obtain ⟨x, hx, hs, -⟩ := next_spec hN hR hω h hv
    rw [state_succ]
    exact ⟨h₁.trans ⟨[x], hx.symm⟩, fun i hi => (hs i (h₁.subset hi)).trans (h₂ i hi)⟩

end Strategy

/-- A dispatchable network has a dynamic strategy, for an agent that reacts at once, that meets the
requirements and also respects the waits: its schedules meet every entry of the projections. -/
theorem IsDispatchable.exists_isDynamic [IsOrderedAddMonoid G] [Finite V] [Fintype K]
    [DecidableEq V] (hN : N.WellFormed) (h : N.IsDispatchable) :
    ∃ σ, N.IsViable σ ∧ N.IsDynamic σ .instantaneous ∧ ∀ ω, N.IsSituation ω → ∀ i j,
      (σ ω j : WithTop G) ≤ σ ω i + N.projection ω i j := by
  have := Fintype.ofFinite V
  have hR := (isDispatchable_iff_runsSucceed hN).mp h
  set c := Fintype.card V
  have hfin : ∀ ω, N.IsSituation ω → ∀ v, v ∈ (N.state ω c).2 := fun ω hω v => by
    obtain ⟨hr, hl⟩ := state_spec hN hR hω c le_rfl
    exact hr.nodup.mem_of_subset_of_card_le_length (fun _ _ => Finset.mem_univ _) hl.ge
      (Finset.mem_univ v)
  have hle : ∀ ω, N.IsSituation ω → ∀ i j,
      ((N.state ω c).1 j : WithTop G) ≤ (N.state ω c).1 i + N.projection ω i j := fun ω hω i j => by
    obtain ⟨σ, hσ⟩ := hR.exists_isOutcome hω (state_spec hN hR hω c le_rfl).1
    rw [← hσ.eq i (hfin ω hω i), ← hσ.eq j (hfin ω hω j)]
    exact hσ.le_add i j
  have hv : N.IsViable fun ω => (N.state ω c).1 := isViable_iff_le_projection.mpr hle
  refine ⟨_, hv, fun ω₁ ω₂ hω₁ hω₂ x _ hist => ?_, hle⟩
  set T := (N.state ω₁ c).1 x
  have hist₁ : ∀ k, (N.state ω₁ c).1 (N.tgt k) ≤ T → ω₁ k = ω₂ k := fun k hk => Eq.symm
    ((hv.toIsViable.mem_history hω₂).mp
      (hist ▸ (hv.toIsViable.mem_history (r := .instantaneous) hω₁).mpr ⟨hk, rfl⟩)).2
  have hist₂ : ∀ k, (N.state ω₂ c).1 (N.tgt k) ≤ T → ω₁ k = ω₂ k := fun k hk =>
    ((hv.toIsViable.mem_history hω₁).mp
      (hist ▸ (hv.toIsViable.mem_history (r := .instantaneous) hω₂).mpr ⟨hk, rfl⟩)).2
  -- As long as `x` has not been executed, the next event is by time `T`.
  have step : ∀ n < c, x ∉ (N.state ω₁ n).2 → N.state ω₁ n = N.state ω₂ n →
      N.state ω₁ (n + 1) = N.state ω₂ (n + 1) := by
    intro n hn hx heq
    have hactive : ∀ ω, N.IsSituation ω → N.state ω n = N.state ω₁ n → ∀ k,
        N.act k ∈ (N.state ω₁ n).2 →
        (N.state ω c).1 (N.tgt k) = (N.state ω₁ n).1 (N.act k) + ω k := fun ω hω he k ha => by
      rw [hv.follows ω hω k, (state_prefix hN hR hω hn.le le_rfl).2 _ (he ▸ ha), he]
    obtain ⟨⟨r, hrest⟩, hkeep⟩ := state_prefix hN hR hω₁ hn le_rfl
    have hmono := hrest ▸ (state_spec hN hR hω₁ c le_rfl).1.monotone
    rw [state_succ] at hrest hkeep hmono
    rw [state_succ, state_succ, ← heq]
    refine next_congr (T := T) (hR.exists_isPlan hN hω₁ (state_spec hN hR hω₁ n hn.le).1 hx)
      (fun y (hy : (N.next ω₁ (N.state ω₁ n)).2 = _) => ?_)
      (fun k ha _ hk => hist₁ k ((hactive ω₁ hω₁ rfl k ha).trans_le hk))
      (fun k ha _ hk => hist₂ k ((hactive ω₂ hω₂ heq.symm k ha).trans_le hk))
    have hyl : y ∈ (N.next ω₁ (N.state ω₁ n)).2 := by simp [hy]
    refine (hkeep y hyl).symm.trans_le ?_
    by_cases hxy : x = y
    · rw [← hxy]
    refine (List.pairwise_append.mp hmono).2.2 y hyl x ?_
    refine (List.mem_append.mp (hrest ▸ hfin ω₁ hω₁ x)).resolve_left fun hx' => ?_
    exact hx ((List.mem_append.mp (hy ▸ hx')).resolve_right (by simpa using hxy))
  -- The states agree until `x` is executed, and then so do its times.
  have inv : ∀ n ≤ c, (x ∈ (N.state ω₁ n).2 → (N.state ω₁ c).1 x = (N.state ω₂ c).1 x) ∧
      (x ∉ (N.state ω₁ n).2 → N.state ω₁ n = N.state ω₂ n) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨fun h => by simp [state] at h, fun _ => rfl⟩
    | succ n ih =>
      intro hn
      by_cases hx : x ∈ (N.state ω₁ n).2
      · exact ⟨fun _ => (ih (by omega)).1 hx, fun h =>
          absurd ((state_prefix hN hR hω₁ n.le_succ hn).1.subset hx) h⟩
      · have heq := step n hn hx ((ih (by omega)).2 hx)
        exact ⟨fun h => ((state_prefix hN hR hω₁ hn le_rfl).2 x h).trans
          (heq ▸ ((state_prefix hN hR hω₂ hn le_rfl).2 x (heq ▸ h)).symm), fun _ => heq⟩
  exact (inv c le_rfl).1 (hfin ω₁ hω₁ x)

/-- **A dispatchable network is dynamically controllable** ([Morris2014], Theorem 4), by an agent
that reacts at once, with a strategy that respects the waits. Least durations are positive here;
the source also allows `0`. -/
theorem IsDispatchable.isDynamicallyControllable [IsOrderedAddMonoid G] [Finite V] [Fintype K]
    [DecidableEq V] (hN : N.WellFormed) (h : N.IsDispatchable) :
    N.IsDynamicallyControllable .instantaneous :=
  have ⟨σ, hv, hd, _⟩ := h.exists_isDynamic hN
  ⟨σ, hv, hd⟩

/-! ### Examples

Link `0` starts at `A = 0` and ends at `C = 1` after `1` or `2`. The agent chooses `X = 2`, at most
`3` after `A` and at most `1` before `C`. -/

private def meet (w : WithTop ℤ) : ExtendedSTNU (Fin 3) (Fin 1) ℤ where
  req := ![![⊤, ⊤, 3], ![⊤, ⊤, ⊤], ![⊤, 1, ⊤]]
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := 2
  wait x _ := if x = 2 then w else ⊤

/-- Without a wait the network is not dispatchable, since the agent may execute `X` too early: after
`A` and `X` at time `0`, the link can take `2`. -/
private example : ¬ (meet ⊤).IsDispatchable := by
  have hN : (meet ⊤).WellFormed := ⟨⟨by decide, by decide, by decide⟩, by decide⟩
  have hω : (meet ⊤).IsSituation fun _ => 2 := by simp [STNU.IsSituation, meet]
  rw [isDispatchable_iff_runsSucceed hN]
  intro h
  have hrun : (meet ⊤).IsRun (fun _ => 2) 0 [0, 2] := by
    refine .concat (l := [0]) (.concat (l := []) .nil (by decide) ⟨by simp, by simp, by simp⟩
      (.inl ⟨?_, ⟨?_, ?_⟩, by simp, ?_⟩)) (by decide) ⟨by simp, ?_, ?_⟩
      (.inl ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩) <;>
      (try simp only [STNU.IsContingent, IsEnabled]) <;> decide
  obtain ⟨s, r, hs, -, -, hle⟩ := h _ hω _ _ hrun
  have h₁ := end_eq (N := meet ⊤) (k := 0) (hle _ _) (hle _ _)
  have h₂ := (hle 2 1).trans (add_le_add_right (projection_le_req 2 1) _)
  have h₀ : s 0 = 0 := hs 0 (by simp)
  have h₃ : s 2 = 0 := hs 2 (by simp)
  change s 1 = s 0 + 2 at h₁
  change (s 1 : WithTop ℤ) ≤ s 2 + ((1 : ℤ) : WithTop ℤ) at h₂
  norm_cast at h₂
  omega

/-- The projections of `meet (-5)`: the wait is cut off at the duration `w` of the link. -/
private def meetProjection (w : ℤ) : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![⊤, w, 3], ![((-w : ℤ) : WithTop ℤ), ⊤, ⊤], ![((-w : ℤ) : WithTop ℤ), 1, ⊤]]

/-- With a wait of `5` the network is dispatchable, although `X` is due at most `3` after `A`: the
link ends before. The source's algorithm gives up as soon as `A` is executed, at time `a`: the wait
lasts until `a + 5`, and the deadline is `a + 3`. -/
private example : (meet ((-5 : ℤ) : WithTop ℤ)).IsDispatchable := by
  intro ω hω
  have h : ω 0 = 1 ∨ ω 0 = 2 := by
    have := hω 0
    simp only [meet] at this
    omega
  have hP : (meet ((-5 : ℤ) : WithTop ℤ)).projection ω = meetProjection (ω 0) := by
    funext i j
    rcases h with h | h <;> simp only [projection, meet, Finset.univ_unique, Finset.inf_singleton,
      Fin.default_eq_zero, h] <;> fin_cases i <;> fin_cases j <;> decide
  rw [hP, isDispatchable_iff_hasVeePaths]
  generalize ω 0 = w at h
  -- The shortest distances, and the arcs that attain them.
  let d : Fin 3 → Fin 3 → ℤ := ![![0, w, 3], ![-w, 0, 3 - w], ![-w, 0, 0]]
  have arc : ∀ (a : {e : Fin 3 × Fin 3 // meetProjection w e.1 e.2 ≠ ⊤}) (j : Fin 3),
      d a.val.1 j ≤ (distanceGraph (meetProjection w)).weight a + d a.val.2 j := by
    rcases h with rfl | rfl <;> decide
  have walk : ∀ {p} {i j : Fin 3},
      (distanceGraph (meetProjection w)).IsWalk (fun _ => True) i j p →
        d i j ≤ (distanceGraph (meetProjection w)).walkWeight p := by
    intro p
    induction p with
    | nil =>
      rintro i j rfl
      fin_cases i <;> simp [d]
    | cons a p ih =>
      rintro _ j ⟨rfl, -, hp⟩
      rw [ShortestPaths.ArcGraph.walkWeight_cons]
      exact (arc a j).trans (add_le_add_right (ih hp) _)
  intro i j _
  suffices ∃ p q, (distanceGraph (meetProjection w)).IsWalk (fun _ => True) i j (p ++ q) ∧
      (∀ a ∈ p, (distanceGraph (meetProjection w)).weight a < 0) ∧
      (∀ a ∈ q, 0 ≤ (distanceGraph (meetProjection w)).weight a) ∧
      (distanceGraph (meetProjection w)).walkWeight (p ++ q) = d i j by
    obtain ⟨p, q, hw, hp, hq, hpq⟩ := this
    exact ⟨p, q, hw, hp, hq, fun r hr => hpq ▸ walk hr⟩
  let ac : {e : Fin 3 × Fin 3 // meetProjection w e.1 e.2 ≠ ⊤} := ⟨(0, 1), WithTop.coe_ne_top⟩
  let ax : {e : Fin 3 × Fin 3 // meetProjection w e.1 e.2 ≠ ⊤} := ⟨(0, 2), WithTop.coe_ne_top⟩
  let ca : {e : Fin 3 × Fin 3 // meetProjection w e.1 e.2 ≠ ⊤} := ⟨(1, 0), WithTop.coe_ne_top⟩
  let xa : {e : Fin 3 × Fin 3 // meetProjection w e.1 e.2 ≠ ⊤} := ⟨(2, 0), WithTop.coe_ne_top⟩
  rcases h with rfl | rfl <;> fin_cases i <;> fin_cases j <;> first
    | exact ⟨[], [], by decide, by decide, by decide, by decide⟩
    | exact ⟨[], [ac], by decide, by decide, by decide, by decide⟩
    | exact ⟨[], [ax], by decide, by decide, by decide, by decide⟩
    | exact ⟨[ca], [], by decide, by decide, by decide, by decide⟩
    | exact ⟨[xa], [], by decide, by decide, by decide, by decide⟩
    | exact ⟨[ca], [ax], by decide, by decide, by decide, by decide⟩
    | exact ⟨[xa], [ac], by decide, by decide, by decide, by decide⟩

/-- The strategy `![0, ω 0, 1]` is viable and dynamic for the underlying `STNU` of `meet w`. -/
private theorem meet_toSTNU_isViable_isDynamic (w : WithTop ℤ) :
    (meet w).toSTNU.IsViable (fun ω => ![0, ω 0, 1]) ∧
    (meet w).toSTNU.IsDynamic (fun ω => ![0, ω 0, 1]) .instantaneous := by
  refine ⟨⟨fun ω _ k => by rw [Fin.eq_zero k]; simp [meet], fun ω hω i j => ?_⟩,
    fun _ _ _ _ x hx _ => ?_⟩
  · have h : ω = (fun _ => 1) ∨ ω = (fun _ => 2) := by
      have h0 : 1 ≤ ω 0 ∧ ω 0 ≤ 2 := hω 0
      rcases (by omega : ω 0 = 1 ∨ ω 0 = 2) with h | h
      · exact .inl (funext fun k => by rw [Fin.eq_zero k, h])
      · exact .inr (funext fun k => by rw [Fin.eq_zero k, h])
    rcases h with rfl | rfl <;> (dsimp only [meet]; revert i j; decide)
  · fin_cases x
    · rfl
    · exact absurd ⟨0, rfl⟩ hx
    · rfl

/-- Positive witness: with a wait of `1`, the strategy `![0, ω 0, 1]` is viable for `meet (-1)`
and dynamically controllable with instantaneous reaction. -/
private example :
    (meet ((-1 : ℤ) : WithTop ℤ)).IsViable (fun ω => ![0, ω 0, 1]) ∧
    (meet ((-1 : ℤ) : WithTop ℤ)).IsDynamicallyControllable .instantaneous := by
  obtain ⟨hv₀, hd⟩ := meet_toSTNU_isViable_isDynamic ((-1 : ℤ) : WithTop ℤ)
  have hv : (meet ((-1 : ℤ) : WithTop ℤ)).IsViable (fun ω => ![0, ω 0, 1]) :=
    ⟨hv₀, fun _ _ x _ => by
      left
      match x with
      | 0 | 1 => simp [meet]
      | 2 =>
        change ((0 : ℤ) : WithTop ℤ) ≤ (1 : ℤ) + ((-1 : ℤ) : WithTop ℤ)
        exact_mod_cast (by decide : (0 : ℤ) ≤ 1 + -1)⟩
  exact ⟨hv, _, hv, hd⟩

/-- Negative witness: with a wait of `2`, the same strategy is still viable for the underlying
`STNU`, but fails `ExtendedSTNU.IsViable` when the link takes duration `2`. -/
private example :
    (meet ((-2 : ℤ) : WithTop ℤ)).toSTNU.IsViable (fun ω => ![0, ω 0, 1]) ∧
    ¬ (meet ((-2 : ℤ) : WithTop ℤ)).IsViable (fun ω => ![0, ω 0, 1]) := by
  refine ⟨(meet_toSTNU_isViable_isDynamic _).1, fun hv => ?_⟩
  have hw := hv.waits (fun _ => 2) (by simp [STNU.IsSituation, meet]) 2 0
  revert hw
  decide

/-- Boundary witness: an infeasible wait makes an `ExtendedSTNU` not dynamically controllable even
though its underlying `STNU` is. -/
private example :
    let M : ExtendedSTNU (Fin 3) (Fin 1) ℤ := { meet ⊤ with wait := fun _ _ => (-1 : ℤ) }
    M.toSTNU.IsDynamicallyControllable .instantaneous ∧
      ¬ M.IsDynamicallyControllable .instantaneous := by
  obtain ⟨hv₀, hd⟩ := meet_toSTNU_isViable_isDynamic ⊤
  refine ⟨⟨_, hv₀, hd⟩, ?_⟩
  rintro ⟨σ, hv, -⟩
  have hω : ({ meet ⊤ with wait := fun _ _ => (-1 : ℤ) } : ExtendedSTNU (Fin 3) (Fin 1) ℤ)
      |>.IsSituation (fun _ => 1) := by simp [STNU.IsSituation, meet]
  have hfol := hv.follows (fun _ => 1) hω 0
  have hw := hv.waits (fun _ => 1) hω 0 0
  simp only [meet] at hfol hw
  rcases hw with h | h
  · have : σ (fun _ => 1) 0 ≤ σ (fun _ => 1) 0 + (-1 : ℤ) := by exact_mod_cast h
    omega
  · omega

end ExtendedSTNU

end Cslib.Algorithms.TemporalNetworks
