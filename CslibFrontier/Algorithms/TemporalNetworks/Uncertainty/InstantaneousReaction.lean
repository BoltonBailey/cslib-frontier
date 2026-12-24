/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.BaseChange
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Checker
public import Mathlib.Algebra.Order.Monoid.Lex
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Soundness
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Dynamic controllability with instantaneous reaction

An agent that reacts instantaneously may act at the very time of an observation, instead of strictly
after it. The fundamental theorem holds for such an agent as well, with the edge-generation rules
for instantaneous reaction, when the least duration of every link is positive.

If a least duration is `0`, a link can end at the very time when it starts, and an action may then
depend on its own effect. `STNU.IsDynamicallyControllable .instantaneous` accepts strategies that
anticipate a duration in this way. In dense time this does not change which networks are
controllable, and the theorem still holds. In discrete time a network can be controllable in this
sense only by anticipating a duration. `STNU.IsCausallyControllable` does not allow this: it orders
the events of one instant, and an action depends only on earlier ones. With this definition the
theorem holds in every time domain. In both cases greatest durations must be positive.

The proof reduces to delayed reaction. `STNU.slacken` relaxes every requirement by an infinitesimal:
times become pairs of a time and an integer, in lexicographic order. A duration of `0` also becomes
an infinitesimal. This is possible because the theorem for delayed reaction holds in every linearly
ordered commutative group. In a strategy for the slackened network the integers are the order within
an instant, and slackening makes no loop that is not there for instantaneous reaction. So the
program for delayed reaction also decides controllability with instantaneous reaction.

## Main definitions

* `STNU.slacken`: the network with every requirement relaxed by an infinitesimal.

## Main results

* `STNU.isDynamicallyControllable_instantaneous_iff`: the fundamental theorem for instantaneous
  reaction.
* `STNU.isDynamicallyControllable_instantaneous_iff_of_dense`: the same for least durations that may
  be `0`, in dense time.
* `STNU.isCausallyControllable_iff_not_hasSRNLoop`: the same for causal strategies, in any time.
* `STNU.isCausallyControllable_iff_isDynamicallyControllable`: for positive least durations the two
  notions agree.
* `STNU.isDynamicallyControllable_instantaneous_map_iff`: for positive least durations,
  controllability does not depend on the group of times.
* `STNU.isDynamicallyControllable_instantaneous_map_iff_isCausallyControllable`: causal
  controllability, for example in integer time, is dynamic controllability in dense time, for
  example in real time.
* `STNU.isDynamicallyControllable_slacken_iff_causal` and
  `STNU.isDynamicallyControllable_slacken_iff`: reacting at once is reacting later in the slackened
  network.
* `STNU.isControllable_slacken_iff_causal` and `STNU.isControllable_slacken_iff`:
  the checker for instantaneous reaction.

## Relation to the source

`STNU.isDynamicallyControllable_instantaneous_iff_of_dense` is Theorem 1 of [Morris2006][Morris2006]
with his bounds on durations, or Theorem 2 of [Morris2014][Morris2014], which restates it. The other
two theorems are variants for any time domain. The definitions are those of
[CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018] (Section 2.1 and Table 1) or use causal
strategies. They differ from Morris's statement as follows, besides the differences listed in
`Basic`.

* Morris takes bounds `0 ≤ x < y` and then assumes, without loss of generality, that every least
  duration is `0`: he splits a link into a fixed part and one of least duration `0`. The theorems
  need no such step, and `x = y` is allowed if it is positive.
* Times are in a linearly ordered commutative group, while Morris's are real. If the group is not
  densely ordered, the usual definition needs positive least durations, as in
  [CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018]: the example `overlap` in `BackPropagation`
  is within Morris's bounds, with integer times.
* A link must not have both bounds `0`, which Morris excludes. The example `cycle` there shows that
  the theorem for causal strategies can then fail. For the usual definition there is only an example
  with integer times, `canary` below.
* The order within an instant is not in [Morris2006][Morris2006] or [Morris2014][Morris2014]. For
  conditional networks, which have observations instead of contingent links,
  [CairoCominRizzi2016][CairoCominRizzi2016] show that instantaneous reaction without such an order
  is inadequate, since observations can depend on each other in a circle, and add an order of the
  observations at one time. `STNU.IsCausallyControllable` is modelled on this. There only
  observations are ordered, and an action at the time of some of them comes after all of these.
* What an action may depend on is defined by its time, or its time and rank. The former is
  Hunsberger's correction ([Hunsberger2009][Hunsberger2009]), which [Morris2014][Morris2014],
  Section 2, adopts for instantaneous reaction. Morris's statement of 2006 defines it by the
  time-point.
* The graph has no ordinary edges for the bounds of a contingent link.

Morris derives the theorem from the correctness of an earlier algorithm, which is stated for delayed
reaction. The proof here also goes through delayed reaction, but by slackening the network. For
conditional networks, [CairoCominRizzi2016][CairoCominRizzi2016] reduce ordered to delayed reaction
in the same way (Definition 21 and Theorem 6 of the extended version): they relax every constraint
by a small rational number, for integer constraints. Here the margin is an infinitesimal, links that
can take no time are lengthened as well, and the converse goes through loops.

## References

* [Morris, *A Structural Characterization of Temporal Dynamic Controllability*][Morris2006],
  Sections 2.2, 2.3, 3.1 and 3.2.
* [Cairo, Hunsberger and Rizzi, *Faster Dynamic Controllability Checking for Simple Temporal
  Networks with Uncertainty*][CairoHunsbergerRizzi2018], Section 2.
* [Morris, *Dynamic Controllability and Dispatchability Relationships*][Morris2014], Section 2 and
  Theorem 2.
* [Hunsberger, *Fixing the Semantics for Dynamic Controllability and Providing a More Practical
  Characterization of Dynamic Execution Strategies*][Hunsberger2009].
* [Cairo, Comin and Rizzi, *Instantaneous Reaction-Time in Dynamic-Consistency Checking of
  Conditional Simple Temporal Networks*][CairoCominRizzi2016], Section 3 of the extended version, on
  the order within an instant and the reduction to delayed reaction.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

/-- The network with every requirement relaxed by an infinitesimal. Times are pairs, compared by
their first component and then by their second. -/
@[expose] def slacken (N : STNU V K G) : STNU V K (G ×ₗ ℤ) where
  req i j := (N.req i j).map fun w => toLex (w, 1)
  act := N.act
  tgt := N.tgt
  lower k := rankedDuration (N.lower k)
  upper k := rankedDuration (N.upper k)

variable {N : STNU V K G}

/-- Slackening makes a weakly well-formed network well-formed. -/
theorem WeaklyWellFormed.slacken (hN : N.WeaklyWellFormed) : N.slacken.WellFormed where
  lower_pos k := rankedDuration_pos (hN.lower_nonneg k)
  lower_le_upper k := rankedDuration_mono (hN.lower_le_upper k)
  tgt_injective := hN.tgt_injective

/-! ### Strategies -/

private theorem isSituation_slacken {ω : K → G} (h : N.IsSituation ω) :
    N.slacken.IsSituation fun k => rankedDuration (ω k) :=
  fun k => ⟨rankedDuration_mono (h k).1, rankedDuration_mono (h k).2⟩

/-- A strategy that reacts later in the slackened network is one that reacts in the order of the
ranks. -/
private theorem isCausallyControllable_of_slacken (h : N.slacken.IsDynamicallyControllable) :
    N.IsCausallyControllable := by
  obtain ⟨τ, hv, hd⟩ := h
  refine ⟨fun ω => τ fun k => rankedDuration (ω k), fun ω h => hv.follows _ (isSituation_slacken h),
    fun ω h i j => ?_, fun ω₁ ω₂ h₁ h₂ x hx hist => ?_⟩
  · have := hv.meets _ (isSituation_slacken h) i j
    cases hr : N.req i j with
    | top => simp
    | coe w =>
      simp only [slacken, hr, WithTop.map_coe] at this
      exact_mod_cast Prod.Lex.monotone_fst _ _ (WithTop.coe_le_coe.mp this)
  · refine hd _ _ (isSituation_slacken h₁) (isSituation_slacken h₂) x hx ?_
    ext ⟨j, d⟩
    rw [hv.mem_history (isSituation_slacken h₁), hv.mem_history (isSituation_slacken h₂)]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := (Set.ext_iff.mp hist (j, ω₁ j)).mp ⟨a, rfl⟩
      exact ⟨b, congrArg _ hb⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := (Set.ext_iff.mp hist (j, ω₂ j)).mpr ⟨a, rfl⟩
      exact ⟨b, congrArg _ hb⟩

/-! ### Loops -/

/-- A path back along links of a single duration, from their ends to their activations. These paths
are the only ones without an infinitesimal. -/
private inductive Tight (N : STNU V K G) : V → V → G → Prop
  | refl (u : V) : Tight N u u 0
  | step {k : K} {v : V} {w : G} (h : N.lower k = N.upper k) (p : Tight N (N.act k) v w) :
      Tight N (N.tgt k) v (-N.upper k + w)

omit [LinearOrder G] in
private theorem Tight.trans {u v y : V} {w w' : G} (p : N.Tight u v w) (q : N.Tight v y w') :
    N.Tight u y (w + w') := by
  induction p with
  | refl => simpa using q
  | step h _ ih => rw [add_assoc]; exact .step h (ih q)

private theorem Tight.eq_or_neg [IsOrderedAddMonoid G] (hN : N.WeaklyWellFormed) {u v : V} {w : G}
    (p : N.Tight u v w) : (u = v ∧ w = 0) ∨ w < 0 := by
  induction p with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @step k _ _ _ _ ih =>
    have := hN.upper_pos k
    right
    rcases ih with ⟨_, rfl⟩ | h <;> grind

private theorem Tight.of_tgt (hN : N.WeaklyWellFormed) {k : K} {v : V} {w : G}
    (p : N.Tight (N.tgt k) v w) (hv : N.tgt k ≠ v) :
    N.lower k = N.upper k ∧ ∃ w', N.Tight (N.act k) v w' ∧ w = -N.upper k + w' := by
  generalize hu : N.tgt k = u at p
  cases p with
  | refl => exact absurd hu hv
  | step h p =>
    obtain rfl := hN.tgt_injective hu
    exact ⟨h, _, p, rfl⟩

/-- What holds of the edges generated from the slackened network: only a tight path has no
infinitesimal, followed by an upper-case edge if there is that label. -/
private def Slack (N : STNU V K G) (e : Edge V K (G ×ₗ ℤ)) : Prop :=
  match e.label with
  | .ordinary => 0 < (ofLex e.weight).2 ∨
      (ofLex e.weight).2 = 0 ∧ N.Tight e.src e.dst (ofLex e.weight).1
  | .lower k => e.src = N.act k ∧ e.dst = N.tgt k ∧ e.weight = rankedDuration (N.lower k)
  | .upper k => e.dst = N.act k ∧ (0 < (ofLex e.weight).2 ∨ (ofLex e.weight).2 = 0 ∧
      ∃ w, N.Tight e.src (N.tgt k) w ∧ (ofLex e.weight).1 = w + -N.upper k)

private theorem slack_of_hasEdge (hN : N.WeaklyWellFormed) {e : Edge V K (G ×ₗ ℤ)}
    (h : N.slacken.HasEdge e) : N.Slack e := by
  cases h with
  | requirement h =>
    obtain ⟨w, -, rfl⟩ := WithTop.map_eq_some_iff.mp h
    exact .inl Int.one_pos
  | lower k => exact ⟨rfl, rfl, rfl⟩
  | upper k => exact ⟨rfl, .inr ⟨by simp [slacken, rankedDuration, (hN.upper_pos k).ne'],
      0, .refl _, by simp [slacken, rankedDuration]⟩⟩

private abbrev forget : Edge V K (G ×ₗ ℤ) → Edge V K G :=
  mapEdge (OrderAddMonoidHom.fstₗ G ℤ : G ×ₗ ℤ →+ G)

variable [IsOrderedAddMonoid G]

/-- A rule on the slackened network is a rule for instantaneous reaction once the infinitesimals
are forgotten. -/
private theorem Slack.rule (hN : N.WeaklyWellFormed) {es : List (Edge V K (G ×ₗ ℤ))}
    {e : Edge V K (G ×ₗ ℤ)} (h : N.slacken.Rule .delayed es e) (hes : ∀ e ∈ es, N.Slack e) :
    N.Slack e ∧ N.Rule .instantaneous (es.map forget) (forget e) := by
  have guard {w : G ×ₗ ℤ} (h : w ≤ 0) : (ofLex w).1 < 0 ∨ (ofLex w).1 = 0 ∧ (ofLex w).2 ≤ 0 :=
    Prod.Lex.le_iff.mp h
  cases h with
  | noCase d e f v w =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨h₁, h₂⟩ := hes
    refine ⟨?_, .noCase ..⟩
    simp only [Slack, ofLex_add, Prod.snd_add, Prod.fst_add] at h₁ h₂ ⊢
    rcases h₁ with h₁ | ⟨h₁, p⟩ <;> rcases h₂ with h₂ | ⟨h₂, q⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, p.trans q⟩
  | upperCase d e f v w k _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨h₁, h₂⟩ := hes
    refine ⟨?_, .upperCase _ _ _ _ _ _ nofun⟩
    simp only [Slack, ofLex_add, Prod.snd_add, Prod.fst_add] at h₁ h₂ ⊢
    refine ⟨h₂.1, ?_⟩
    rcases h₁ with h₁ | ⟨h₁, p⟩ <;> rcases h₂.2 with h₂ | ⟨h₂, w', q, hw⟩
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact .inr ⟨by omega, _, p.trans q, by rw [hw, add_assoc]⟩
  | lowerCase a c f v w k hw hf =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨⟨ha, hc, hx⟩, h₂⟩ := hes
    simp only at ha hc hx
    subst ha hc hx
    have hw := guard hw
    simp only [Slack] at h₂
    refine ⟨?_, .lowerCase _ _ _ _ _ _ (?_ : (ofLex w).1 < 0) nofun⟩
    · simp only [Slack, ofLex_add, Prod.snd_add, Prod.fst_add, rankedDuration, ofLex_toLex]
      rcases h₂ with h₂ | ⟨h₂, p⟩
      · exact .inl (by split <;> omega)
      · obtain ⟨he, w', q, hw'⟩ := p.of_tgt hN (hf rfl)
        exact .inr ⟨by simp [h₂, he, (hN.upper_pos k).ne'], by simpa [hw', he] using q⟩
    · rcases h₂ with h₂ | ⟨h₂, p⟩
      · rcases hw with hw | hw
        · exact hw
        · omega
      · exact (p.eq_or_neg hN).resolve_left fun h => hf rfl h.1
  | crossCase a c f v w k j hw hj hf =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hes
    obtain ⟨⟨ha, hc, hx⟩, hg, h₂⟩ := hes
    simp only at ha hc hx hg h₂
    subst ha hc hx hg
    have hw := guard hw
    refine ⟨?_, .crossCase _ _ _ _ _ _ _ (?_ : (ofLex w).1 < 0) hj nofun⟩
    · simp only [Slack, ofLex_add, Prod.snd_add, Prod.fst_add, rankedDuration, ofLex_toLex,
        true_and]
      rcases h₂ with h₂ | ⟨h₂, u, p, hu⟩
      · exact .inl (by split <;> omega)
      · obtain ⟨he, w', q, hw'⟩ := p.of_tgt hN (Ne.symm hj)
        exact .inr ⟨by simp [h₂, he, (hN.upper_pos k).ne'], w', q,
          by rw [hu, hw', he, add_assoc, add_neg_cancel_left]⟩
    · rcases h₂ with h₂ | ⟨h₂, u, p, hu⟩
      · rcases hw with hw | hw
        · exact hw
        · omega
      · have := hN.upper_pos j
        rcases p.eq_or_neg hN with h | h <;> grind
  | labelRemoval d a z k hz =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hes
    obtain ⟨ha, h₂⟩ := hes
    simp only at ha h₂
    subst ha
    have hz' : -N.lower k ≤ (ofLex z).1 := Prod.Lex.monotone_fst _ _ hz
    refine ⟨?_, .labelRemoval _ _ _ _ hz'⟩
    simp only [Slack]
    rcases h₂ with h₂ | ⟨h₂, u, p, hu⟩
    · exact .inl h₂
    · have he : N.lower k = N.upper k := by
        have := hN.lower_le_upper k
        rcases p.eq_or_neg hN with h | h <;> grind
      exact .inr ⟨h₂, by simpa [hu] using p.trans (.step he (.refl _))⟩

/-- Slackening makes no loop that instantaneous reaction does not have. -/
private theorem hasSRNLoop_of_slacken (hN : N.WeaklyWellFormed) (h : N.slacken.HasSRNLoop) :
    N.HasSRNLoop .instantaneous := by
  obtain ⟨u, es, hw, ⟨es', ht, hl⟩, hneg⟩ := h
  have key : (∀ e ∈ es', N.Slack e) ∧
      Relation.ReflTransGen (N.Transforms .instantaneous) (es.map forget) (es'.map forget) := by
    clear hl
    induction ht with
    | refl => exact ⟨fun e he => slack_of_hasEdge hN (hw.mem e he), .refl⟩
    | tail _ h ih =>
      obtain ⟨i₁, i₂⟩ := ih
      refine ⟨h.forall_mem (fun hr hes => (Slack.rule hN hr hes).1) i₁, i₂.tail ?_⟩
      obtain ⟨as, ⟨fs, _⟩, bs, ⟨e, rfl, hr⟩, rfl, rfl⟩ := h
      exact ⟨as.map forget, ⟨fs.map forget, [forget e]⟩, bs.map forget, ⟨_, rfl,
        (Slack.rule hN hr fun e he => i₁ e (by simp [he])).2⟩, by simp, by simp⟩
  obtain ⟨-, ht'⟩ := key
  have hmap : N.slacken.map (OrderAddMonoidHom.fstₗ G ℤ : G ×ₗ ℤ →+ G) = N := by
    obtain ⟨req, _, _, _, _⟩ := N
    simp only [map, slacken, mk.injEq, true_and]
    refine ⟨?_, rfl, rfl⟩
    funext i j
    cases req i j <;> simp
  refine ⟨u, es.map forget, isWalk_map_iff.mpr (hw.mono fun e he => ?_),
    ⟨es'.map forget, ht', ?_⟩, ?_⟩
  · have := hasEdge_map (f := (OrderAddMonoidHom.fstₗ G ℤ : G ×ₗ ℤ →+ G)) (hw.mem e he)
    rwa [hmap] at this
  · intro e he k
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
    exact hl e he' k
  · have hpos : ∀ {es : List (Edge V K (G ×ₗ ℤ))}, (∀ e ∈ es, N.slacken.HasEdge e) →
        0 ≤ (ofLex ((edgeGraph V K (G ×ₗ ℤ)).walkWeight es)).2 := by
      intro es h
      induction es with
      | nil => simp
      | cons e es ih =>
        have h₁ := ih fun e he => h e (.tail _ he)
        have h₂ : 0 ≤ (ofLex e.weight).2 := by
          cases h e (.head _) with
          | requirement hr =>
            obtain ⟨w, -, rfl⟩ := WithTop.map_eq_some_iff.mp hr
            exact Int.one_nonneg
          | lower k =>
            change (0 : ℤ) ≤ if N.lower k = 0 then 1 else 0
            split <;> omega
          | upper k => simp [slacken, rankedDuration, (hN.upper_pos k).ne']
        rw [ArcGraph.walkWeight_cons]
        exact Int.add_nonneg h₂ h₁
    rw [walkWeight_map]
    have := hpos hw.mem
    rcases Prod.Lex.lt_iff.mp hneg with h | ⟨_, h⟩
    · exact h
    · exact absurd h (not_lt.mpr this)

/-! ### The theorems -/

private theorem isDynamicallyControllable_slacken [Finite V] (hN : N.WeaklyWellFormed)
    (h : ¬ N.HasSRNLoop .instantaneous) : N.slacken.IsDynamicallyControllable :=
  (isDynamicallyControllable_iff_not_hasSRNLoop hN.slacken).mpr
    fun h' => h (hasSRNLoop_of_slacken hN h')

private theorem isCausallyControllable_of_not_hasSRNLoop [Finite V] (hN : N.WeaklyWellFormed)
    (h : ¬ N.HasSRNLoop .instantaneous) : N.IsCausallyControllable :=
  isCausallyControllable_of_slacken (isDynamicallyControllable_slacken hN h)

/-- **The fundamental theorem for instantaneous reaction.** A well-formed network with finitely
many time-points is dynamically controllable with instantaneous reaction if and only if it has no
semi-reducible negative loop under the rules for instantaneous reaction. -/
theorem isDynamicallyControllable_instantaneous_iff [Finite V] (hN : N.WellFormed) :
    N.IsDynamicallyControllable .instantaneous ↔ ¬ N.HasSRNLoop .instantaneous :=
  ⟨fun h h' => not_isDynamicallyControllable_of_hasSRNLoop hN h' h, fun h =>
    (isCausallyControllable_of_not_hasSRNLoop hN.weaklyWellFormed h).isDynamicallyControllable
      fun k => (hN.lower_pos k).le⟩

/-- **The fundamental theorem for instantaneous reaction in dense time** also allows least durations
of `0`. The example `overlap` in `BackPropagation` shows that it fails in discrete time. -/
theorem isDynamicallyControllable_instantaneous_iff_of_dense [Finite V] [DenselyOrdered G]
    (hN : N.WeaklyWellFormed) :
    N.IsDynamicallyControllable .instantaneous ↔ ¬ N.HasSRNLoop .instantaneous :=
  ⟨fun h h' => not_isDynamicallyControllable_of_hasSRNLoop_of_dense hN.lower_nonneg
    hN.lower_le_upper hN.upper_pos h' h, fun h =>
    (isCausallyControllable_of_not_hasSRNLoop hN h).isDynamicallyControllable hN.lower_nonneg⟩

/-- **The fundamental theorem for causal strategies**, which allows least durations of `0` in every
time domain. A weakly well-formed network with finitely many time-points is causally controllable if
and only if it has no semi-reducible negative loop under the rules for instantaneous reaction. -/
theorem isCausallyControllable_iff_not_hasSRNLoop [Finite V] (hN : N.WeaklyWellFormed) :
    N.IsCausallyControllable ↔ ¬ N.HasSRNLoop .instantaneous :=
  ⟨fun h h' => not_isCausallyControllable_of_hasSRNLoop hN.lower_nonneg hN.lower_le_upper h' h,
    isCausallyControllable_of_not_hasSRNLoop hN⟩

/-- For positive least durations the two definitions of instantaneous reaction agree. -/
theorem isCausallyControllable_iff_isDynamicallyControllable [Finite V] (hN : N.WellFormed) :
    N.IsCausallyControllable ↔ N.IsDynamicallyControllable .instantaneous :=
  (isCausallyControllable_iff_not_hasSRNLoop hN.weaklyWellFormed).trans
    (isDynamicallyControllable_instantaneous_iff hN).symm

section

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] {f : G →+ H}

/-- Controllability with instantaneous reaction does not depend on the group of times, for positive
least durations. -/
theorem isDynamicallyControllable_instantaneous_map_iff [Finite V] (hf : StrictMono f)
    (hN : N.WellFormed) :
    (N.map f).IsDynamicallyControllable .instantaneous ↔
      N.IsDynamicallyControllable .instantaneous := by
  rw [isDynamicallyControllable_instantaneous_iff hN,
    isDynamicallyControllable_instantaneous_iff (hN.map hf), hasSRNLoop_map_iff hf]

/-- **Causal controllability is dynamic controllability in dense time**: if the bounds are read in a
densely ordered group, such as the reals, a network is dynamically controllable with instantaneous
reaction if and only if it is causally controllable in its own group. Least durations may be `0`. -/
theorem isDynamicallyControllable_instantaneous_map_iff_isCausallyControllable
    [DenselyOrdered H] [Finite V] (hf : StrictMono f)
    (hN : N.WeaklyWellFormed) :
    (N.map f).IsDynamicallyControllable .instantaneous ↔ N.IsCausallyControllable := by
  rw [isDynamicallyControllable_instantaneous_iff_of_dense (hN.map hf),
    isCausallyControllable_iff_not_hasSRNLoop hN, hasSRNLoop_map_iff hf]

end

/-- **Reacting at once is reacting later with infinitesimal slack**: the slackened network is
dynamically controllable if and only if the network is causally controllable. -/
theorem isDynamicallyControllable_slacken_iff_causal [Finite V]
    (hN : N.WeaklyWellFormed) :
    N.slacken.IsDynamicallyControllable ↔ N.IsCausallyControllable :=
  ⟨isCausallyControllable_of_slacken, fun h =>
    isDynamicallyControllable_slacken hN ((isCausallyControllable_iff_not_hasSRNLoop hN).mp h)⟩

/-- For positive least durations, the slackened network is dynamically controllable if and only if
the network is with instantaneous reaction. -/
theorem isDynamicallyControllable_slacken_iff [Finite V] (hN : N.WellFormed) :
    N.slacken.IsDynamicallyControllable ↔ N.IsDynamicallyControllable .instantaneous :=
  (isDynamicallyControllable_slacken_iff_causal hN.weaklyWellFormed).trans
    (isCausallyControllable_iff_isDynamicallyControllable hN)

/-- **The checker for causal strategies**: on the slackened network, `isControllable` answers `true`
exactly when the network is causally controllable. -/
theorem isControllable_slacken_iff_causal {n m : ℕ} {N : STNU (Fin n) (Fin m) G}
    (hN : N.WeaklyWellFormed) : N.slacken.isControllable = true ↔ N.IsCausallyControllable :=
  (isControllable_iff hN.slacken).trans
    (isDynamicallyControllable_slacken_iff_causal hN)

/-- **The checker for instantaneous reaction**: on the slackened network, `isControllable` answers
`true` exactly when the network is dynamically controllable with instantaneous reaction. -/
theorem isControllable_slacken_iff {n m : ℕ} {N : STNU (Fin n) (Fin m) G} (hN : N.WellFormed) :
    N.slacken.isControllable = true ↔ N.IsDynamicallyControllable .instantaneous :=
  (isControllable_slacken_iff_causal hN.weaklyWellFormed).trans
    (isCausallyControllable_iff_isDynamicallyControllable hN)

/-! ### Examples -/

/-- A link from `0` to `1` of duration 1 to 3, and `2` comes exactly `c` after `1`. -/
private def follow (c : ℤ) : STNU (Fin 3) (Fin 1) ℤ where
  req i j := if i = 1 ∧ j = 2 then c else if i = 2 ∧ j = 1 then (-c : ℤ) else ⊤
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := 3

private theorem wellFormed_follow (c : ℤ) : (follow c).WellFormed :=
  ⟨fun _ => by simp [follow], fun _ => by simp [follow], fun _ _ _ => Subsingleton.elim _ _⟩

/-- The end of a link can be met at once. With a later reaction it cannot: see the examples in
`Controllability`. -/
private example : (follow 0).IsDynamicallyControllable .instantaneous := by
  have hv : (follow 0).IsViable fun ω => ![0, ω 0, ω 0] := by
    refine ⟨fun ω _ k => ?_, fun ω _ i j => ?_⟩
    · fin_cases k; simp [follow]
    · fin_cases i <;> fin_cases j <;> simp [follow]
  refine ⟨_, hv, fun ω₁ ω₂ h₁ h₂ x hx hist => ?_⟩
  fin_cases x
  · rfl
  · exact absurd ⟨0, rfl⟩ hx
  · have := hist ▸ (hv.mem_history (k := 0) h₁).mpr ⟨by simp [follow], rfl⟩
    exact ((hv.mem_history h₂).mp this).2.symm

/-- It cannot be anticipated. -/
private example : ¬ (follow (-1)).IsDynamicallyControllable .instantaneous := by
  rw [isDynamicallyControllable_instantaneous_iff (wellFormed_follow _), not_not]
  refine ⟨0, [⟨0, .lower 0, 1, 1⟩, ⟨1, .ordinary, -1, 2⟩, ⟨2, .ordinary, 1, 1⟩,
    ⟨1, .upper 0, -3, 0⟩], ⟨rfl, .lower (N := follow (-1)) 0, rfl, .requirement (by simp [follow]),
      rfl, .requirement (by simp [follow]), rfl, .upper (N := follow (-1)) 0, rfl⟩,
    ⟨[⟨0, .ordinary, 1 + -1, 2⟩, ⟨2, .ordinary, 1, 1⟩, ⟨1, .upper 0, -3, 0⟩],
      .single ⟨[], ⟨[_, _], [_]⟩, [_, _],
        ⟨_, rfl, .lowerCase _ _ _ _ _ _ (by simp [Reaction.Guard]) nofun⟩, rfl, rfl⟩,
      by simp⟩, ?_⟩
  simp [ArcGraph.walkWeight, edgeGraph]

/-- Links from `0` to `1`, of duration 1 or 2, and from `2` to `3`, of duration 0. The time-point
`2` must come one unit before `1`. -/
private def canary : STNU (Fin 4) (Fin 2) ℤ where
  req i j := if i = 1 ∧ j = 2 then (-1 : ℤ) else if i = 2 ∧ j = 1 then (1 : ℤ) else ⊤
  act := ![0, 2]
  tgt := ![1, 3]
  lower := ![1, 0]
  upper := ![2, 0]

/-- **Without an order within an instant, a strategy can anticipate a duration.** This one knows the
duration of the first link in advance: the second link ends as soon as `2` is executed, so that the
two situations already differ in what is known at that time. The network has a semi-reducible
negative loop, and so it is not causally controllable. -/
private example : canary.IsDynamicallyControllable .instantaneous ∧
    canary.HasSRNLoop .instantaneous ∧ ¬ canary.IsCausallyControllable := by
  refine and_assoc.mp (and_iff_left_of_imp (fun h => not_isCausallyControllable_of_hasSRNLoop
    (by decide) (by decide) h.2) |>.mpr ⟨?_, ?_⟩)
  · have hω {ω} (h : canary.IsSituation ω) : (ω 0 = 1 ∨ ω 0 = 2) ∧ ω 1 = 0 := by
      have h₀ := h 0
      have h₁ := h 1
      simp only [canary, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
      omega
    have hv : canary.IsViable fun ω => ![0, ω 0, ω 0 + -1, ω 0 + -1] := by
      refine ⟨fun ω h k => ?_, fun ω h i j => ?_⟩
      · have := (hω h).2
        fin_cases k <;> simp [canary, this]
      · fin_cases i <;> fin_cases j <;> simp [canary]
    refine ⟨_, hv, fun ω₁ ω₂ h₁ h₂ x hx hist => ?_⟩
    fin_cases x
    · rfl
    · exact absurd ⟨0, rfl⟩ hx
    · have e₁ := hω h₁
      have e₂ := hω h₂
      by_contra hne
      have hne : ω₁ 0 ≠ ω₂ 0 := fun h => hne (by simp [h])
      have k₀ := Set.ext_iff.mp hist (0, 1)
      have k₁ := Set.ext_iff.mp hist (1, 0)
      rw [hv.mem_history h₁, hv.mem_history h₂] at k₀ k₁
      simp [canary, e₁.2, e₂.2] at k₀ k₁
      omega
    · exact absurd ⟨1, rfl⟩ hx
  · refine ⟨0, [⟨0, .lower 0, 1, 1⟩, ⟨1, .ordinary, -1, 2⟩, ⟨2, .ordinary, 1, 1⟩,
      ⟨1, .upper 0, -2, 0⟩], ⟨rfl, .lower (N := canary) 0, rfl, .requirement (by simp [canary]),
        rfl, .requirement (by simp [canary]), rfl, .upper (N := canary) 0, rfl⟩,
      ⟨[⟨0, .ordinary, 1 + -1, 2⟩, ⟨2, .ordinary, 1, 1⟩, ⟨1, .upper 0, -2, 0⟩],
        .single ⟨[], ⟨[_, _], [_]⟩, [_, _],
          ⟨_, rfl, .lowerCase _ _ _ _ _ _ (by simp [Reaction.Guard]) nofun⟩, rfl, rfl⟩,
        by simp⟩, ?_⟩
    simp [ArcGraph.walkWeight, edgeGraph]

end Cslib.Algorithms.TemporalNetworks.STNU
