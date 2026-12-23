/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Checker
public import Mathlib.Algebra.Order.Monoid.Lex
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.BaseChange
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

The proof reduces to delayed reaction. `STNU.slacken` relaxes every requirement by an infinitesimal:
times become pairs of a time and an integer, in lexicographic order. This is possible because the
theorem for delayed reaction holds in every linearly ordered commutative group. A strategy for the
slackened network reacts at once when the integers are forgotten, and slackening makes no loop that
is not there for instantaneous reaction. So the program for delayed reaction also decides
controllability with instantaneous reaction.

## Main definitions

* `STNU.slacken`: the network with every requirement relaxed by an infinitesimal.

## Main results

* `STNU.isDynamicallyControllable_instantaneous_iff`: the fundamental theorem for instantaneous
  reaction.
* `STNU.isDynamicallyControllable_slacken_iff`: reacting at once is reacting later in the slackened
  network.
* `STNU.isControllable_slacken_iff`: the checker for instantaneous reaction.

## Relation to the source

The theorem is Theorem 1 of [Morris2006][Morris2006], with the definitions of
[CairoHunsbergerRizzi2018][CairoHunsbergerRizzi2018] (Section 2.1 and Table 1). It differs from
Morris's statement as follows, besides the differences listed in `Basic`.

* Least durations are positive, as in the later paper. Morris takes bounds `0 ≤ x < y` and then
  assumes, without loss of generality, that every least duration is `0`: he splits a link into a
  fixed part and one of least duration `0`. So a link with `0 = x < y` is not covered here.
* A link must not have both bounds `0`. The last example shows that the definition, with `≤` for
  `<`, is then not adequate: the network has a negative loop, but a strategy that anticipates a
  duration passes for dynamic. Morris excludes such links.
* What an action may depend on is defined by its time. This is Hunsberger's correction
  ([Hunsberger2009][Hunsberger2009]), which [Morris2014][Morris2014], Section 2, adopts for
  instantaneous reaction. Morris's statement of 2006 defines it by the time-point.
* The graph has no ordinary edges for the bounds of a contingent link.

Morris derives the theorem from the correctness of an earlier algorithm, which is stated for delayed
reaction. The proof here also goes through delayed reaction, but by slackening the network, which is
not taken from these papers.

## References

* [Morris, *A Structural Characterization of Temporal Dynamic Controllability*][Morris2006],
  Sections 2.2, 2.3, 3.1 and 3.2.
* [Cairo, Hunsberger and Rizzi, *Faster Dynamic Controllability Checking for Simple Temporal
  Networks with Uncertainty*][CairoHunsbergerRizzi2018], Section 2.
* [Morris, *Dynamic Controllability and Dispatchability Relationships*][Morris2014], Section 2.
* [Hunsberger, *Fixing the Semantics for Dynamic Controllability and Providing a More Practical
  Characterization of Dynamic Execution Strategies*][Hunsberger2009].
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
  lower k := toLex (N.lower k, 0)
  upper k := toLex (N.upper k, 0)

variable {N : STNU V K G}

/-- Slackening keeps a network well-formed. -/
theorem WellFormed.slacken (hN : N.WellFormed) : N.slacken.WellFormed where
  lower_pos k := Prod.Lex.toLex_lt_toLex.mpr (.inl (hN.lower_pos k))
  lower_le_upper k := Prod.Lex.toLex_mono ⟨hN.lower_le_upper k, le_rfl⟩
  tgt_injective := hN.tgt_injective

/-! ### Strategies -/

/-- Forgetting the infinitesimals makes a strategy that reacts later one that reacts at once. -/
private theorem isDynamicallyControllable_of_slacken [IsOrderedAddMonoid G] [Finite V]
    (hN : N.WellFormed) (h : N.slacken.IsDynamicallyControllable) :
    N.IsDynamicallyControllable .instantaneous := by
  obtain ⟨τ, hv, hd⟩ := h
  let up : (K → G) → K → G ×ₗ ℤ := fun ω k => toLex (ω k, 0)
  have hup {ω} (h : N.IsSituation ω) : N.slacken.IsSituation (up ω) := fun k =>
    ⟨Prod.Lex.toLex_mono ⟨(h k).1, le_rfl⟩, Prod.Lex.toLex_mono ⟨(h k).2, le_rfl⟩⟩
  have hσ : N.IsViable fun ω v => (ofLex (τ (up ω) v)).1 := by
    refine ⟨fun ω h k => congrArg (fun p => (ofLex p).1) (hv.follows _ (hup h) k),
      fun ω h i j => ?_⟩
    have := hv.meets _ (hup h) i j
    cases hr : N.req i j with
    | top => simp
    | coe w =>
      simp only [slacken, hr, WithTop.map_coe] at this
      exact_mod_cast Prod.Lex.monotone_fst _ _ (WithTop.coe_le_coe.mp this)
  refine ⟨_, hσ, fun ω₁ ω₂ h₁ h₂ x hx hist => ?_⟩
  suffices h : τ (up ω₁) x = τ (up ω₂) x by simp only [h]
  refine hd.eq_of_not_seen hN.slacken hv (hup h₁) (hup h₂) (fun j hj => ?_) le_rfl hx
  have hne : ω₁ j ≠ ω₂ j := fun h => hj (by simp [up, h])
  refine ⟨fun hs => hne ?_, fun hs => hne ?_⟩
  · have := hist ▸ (hσ.mem_history (r := .instantaneous) h₁).mpr
      ⟨Prod.Lex.monotone_fst _ _ (le_of_lt hs), rfl⟩
    exact ((hσ.mem_history h₂).mp this).2.symm
  · have := hist.symm ▸ (hσ.mem_history (r := .instantaneous) h₂).mpr
      ⟨Prod.Lex.monotone_fst _ _ (le_of_lt hs), rfl⟩
    exact ((hσ.mem_history h₁).mp this).2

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

private theorem Tight.eq_or_neg [IsOrderedAddMonoid G] (hN : N.WellFormed) {u v : V} {w : G}
    (p : N.Tight u v w) : (u = v ∧ w = 0) ∨ w < 0 := by
  induction p with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @step k _ _ _ _ ih =>
    have := (hN.lower_pos k).trans_le (hN.lower_le_upper k)
    right
    rcases ih with ⟨_, rfl⟩ | h <;> grind

private theorem Tight.of_tgt (hN : N.WellFormed) {k : K} {v : V} {w : G}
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
  | .lower k => e.src = N.act k ∧ e.dst = N.tgt k ∧ e.weight = toLex (N.lower k, 0)
  | .upper k => e.dst = N.act k ∧ (0 < (ofLex e.weight).2 ∨ (ofLex e.weight).2 = 0 ∧
      ∃ w, N.Tight e.src (N.tgt k) w ∧ (ofLex e.weight).1 = w + -N.upper k)

omit [LinearOrder G] in
private theorem slack_of_hasEdge {e : Edge V K (G ×ₗ ℤ)} (h : N.slacken.HasEdge e) :
    N.Slack e := by
  cases h with
  | requirement h =>
    obtain ⟨w, -, rfl⟩ := WithTop.map_eq_some_iff.mp h
    exact .inl Int.one_pos
  | lower k => exact ⟨rfl, rfl, rfl⟩
  | upper k => exact ⟨rfl, .inr ⟨by simp [slacken], 0, .refl _, by simp [slacken]⟩⟩

private abbrev forget : Edge V K (G ×ₗ ℤ) → Edge V K G :=
  mapEdge (OrderAddMonoidHom.fstₗ G ℤ : G ×ₗ ℤ →+ G)

variable [IsOrderedAddMonoid G]

/-- A rule on the slackened network is a rule for instantaneous reaction once the infinitesimals
are forgotten. -/
private theorem Slack.rule (hN : N.WellFormed) {es : List (Edge V K (G ×ₗ ℤ))}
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
    · simp only [Slack, ofLex_add, Prod.snd_add, Prod.fst_add, ofLex_toLex, zero_add]
      rcases h₂ with h₂ | ⟨h₂, p⟩
      · exact .inl h₂
      · obtain ⟨he, w', q, hw'⟩ := p.of_tgt hN (hf rfl)
        exact .inr ⟨h₂, by simpa [hw', he] using q⟩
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
    · simp only [Slack, ofLex_add, Prod.snd_add, Prod.fst_add, ofLex_toLex, zero_add, true_and]
      rcases h₂ with h₂ | ⟨h₂, u, p, hu⟩
      · exact .inl h₂
      · obtain ⟨he, w', q, hw'⟩ := p.of_tgt hN (Ne.symm hj)
        exact .inr ⟨h₂, w', q, by rw [hu, hw', he, add_assoc, add_neg_cancel_left]⟩
    · rcases h₂ with h₂ | ⟨h₂, u, p, hu⟩
      · rcases hw with hw | hw
        · exact hw
        · omega
      · have := (hN.lower_pos j).trans_le (hN.lower_le_upper j)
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
private theorem hasSRNLoop_of_slacken (hN : N.WellFormed) (h : N.slacken.HasSRNLoop) :
    N.HasSRNLoop .instantaneous := by
  obtain ⟨u, es, hw, ⟨es', ht, hl⟩, hneg⟩ := h
  have key : (∀ e ∈ es', N.Slack e) ∧
      Relation.ReflTransGen (N.Transforms .instantaneous) (es.map forget) (es'.map forget) := by
    clear hl
    induction ht with
    | refl => exact ⟨fun e he => slack_of_hasEdge (hw.mem e he), .refl⟩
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
          | lower k => exact le_rfl
          | upper k => exact le_rfl
        rw [ArcGraph.walkWeight_cons]
        exact Int.add_nonneg h₂ h₁
    rw [walkWeight_map]
    have := hpos hw.mem
    rcases Prod.Lex.lt_iff.mp hneg with h | ⟨_, h⟩
    · exact h
    · exact absurd h (not_lt.mpr this)

/-! ### The theorems -/

/-- **The fundamental theorem for instantaneous reaction.** A well-formed network with finitely
many time-points is dynamically controllable with instantaneous reaction if and only if it has no
semi-reducible negative loop under the rules for instantaneous reaction. -/
theorem isDynamicallyControllable_instantaneous_iff [Finite V] (hN : N.WellFormed) :
    N.IsDynamicallyControllable .instantaneous ↔ ¬ N.HasSRNLoop .instantaneous :=
  ⟨fun h h' => not_isDynamicallyControllable_of_hasSRNLoop hN h' h, fun h =>
    isDynamicallyControllable_of_slacken hN
      ((isDynamicallyControllable_iff_not_hasSRNLoop hN.slacken).mpr
        fun h' => h (hasSRNLoop_of_slacken hN h'))⟩

/-- **Reacting at once is reacting later with infinitesimal slack**: the slackened network is
dynamically controllable if and only if the network is with instantaneous reaction. -/
theorem isDynamicallyControllable_slacken_iff [Finite V] (hN : N.WellFormed) :
    N.slacken.IsDynamicallyControllable ↔ N.IsDynamicallyControllable .instantaneous :=
  ⟨isDynamicallyControllable_of_slacken hN, fun h =>
    (isDynamicallyControllable_iff_not_hasSRNLoop hN.slacken).mpr fun h' =>
      (isDynamicallyControllable_instantaneous_iff hN).mp h (hasSRNLoop_of_slacken hN h')⟩

/-- **The checker for instantaneous reaction**: on the slackened network, `isControllable` answers
`true` exactly when the network is dynamically controllable with instantaneous reaction. -/
theorem isControllable_slacken_iff {n m : ℕ} {N : STNU (Fin n) (Fin m) G} (hN : N.WellFormed) :
    N.slacken.isControllable = true ↔ N.IsDynamicallyControllable .instantaneous :=
  (isControllable_iff hN.slacken).trans (isDynamicallyControllable_slacken_iff hN)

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

/-- **A link must not have both bounds `0`.** The definition accepts a strategy that knows the
duration of the first link in advance: the second link ends as soon as `2` is executed, so that the
two situations already differ in what is known at that time. The network has a negative loop. -/
private example : canary.IsDynamicallyControllable .instantaneous ∧
    canary.HasSRNLoop .instantaneous := by
  constructor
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
