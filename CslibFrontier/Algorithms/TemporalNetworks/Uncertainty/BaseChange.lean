/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Order.Monotone.Defs
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Controllability

/-!
# Controllability does not depend on the group of times

Reading the bounds of a network in a larger ordered group, such as the reals instead of the
integers, does not change whether it is dynamically controllable. If every bound is a whole number
of minutes, planning in whole minutes against durations of whole minutes thus gives the same
answer as planning in real time against real durations. This does not say that an agent who acts
at whole minutes can meet durations that are not.

This is a consequence of the fundamental theorem, since semi-reducible negative loops do not depend
on the group.

## Relation to the literature

The integer case is largely in the literature. [CairoRizzi2017][CairoRizzi2017], Corollary 17, says
that a network with integer bounds has a strategy with integer times when the durations are
integers. Its proof uses their late execution strategy, so the network is understood to be
controllable and to have a fixed time horizon (Definition 7). The converse is not stated there. It
can be derived from their Theorem 12, because their definitions allow the durations to be
restricted to a suitable set (Section 2 and Definition 2), such as the integers. One step of that
theorem, Lemma 11, is given without a full proof.

The theorem here needs no horizon and compares any two linearly ordered commutative groups, one
inside the other.

## Main results

* `STNU.isDynamicallyControllable_map_iff`: controllability is unchanged by a strictly monotone
  homomorphism of the group of times.
* `STNU.hasSRNLoop_map_iff`: semi-reducible negative loops do not depend on the group of times, for
  delayed and for instantaneous reaction. `InstantaneousReaction` has the consequences for the
  latter.

## References

* [Cairo and Rizzi, *Dynamic Controllability Made Simple*][CairoRizzi2017], Sections 2,
  4 and 5: Definitions 2 and 7, Theorem 12 and Corollary 17.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G H : Type*} [AddCommGroup G] [LinearOrder G] [AddCommGroup H] [LinearOrder H]

/-- The network with the same constraints read in another group of times. -/
@[expose] def map (f : G →+ H) (N : STNU V K G) : STNU V K H where
  req i j := (N.req i j).map f
  act := N.act
  tgt := N.tgt
  lower k := f (N.lower k)
  upper k := f (N.upper k)

/-- An edge with its length read in another group of times. -/
@[expose] def mapEdge (f : G →+ H) (e : Edge V K G) : Edge V K H :=
  ⟨e.src, e.label, f e.weight, e.dst⟩

variable {f : G →+ H} {N : STNU V K G} {r : Reaction}

omit [LinearOrder G] [LinearOrder H] in
private theorem mapEdge_injective (hf : Function.Injective f) :
    Function.Injective (mapEdge (V := V) (K := K) f) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  simpa [mapEdge, hf.eq_iff] using h

omit [LinearOrder G] [LinearOrder H] in
/-- The edges of a network, read in another group, are edges of its image. -/
theorem hasEdge_map {e : Edge V K G} (h : N.HasEdge e) :
    (N.map f).HasEdge (mapEdge f e) := by
  cases h with
  | requirement h => exact .requirement (by simp [map, h])
  | lower k => exact .lower (N := N.map f) k
  | upper k => simpa [mapEdge, map] using HasEdge.upper (N := N.map f) k

omit [LinearOrder G] [LinearOrder H] in
private theorem exists_of_hasEdge_map {e' : Edge V K H} (h : (N.map f).HasEdge e') :
    ∃ e, N.HasEdge e ∧ mapEdge f e = e' := by
  cases h with
  | @requirement i j w h =>
    obtain ⟨v, hv, rfl⟩ := WithTop.map_eq_some_iff.mp h
    exact ⟨_, .requirement hv, rfl⟩
  | lower k => exact ⟨_, .lower k, rfl⟩
  | upper k => exact ⟨_, .upper k, by simp [mapEdge, map]⟩

private theorem rule_map (hf : StrictMono f) {es : List (Edge V K G)} {e : Edge V K G}
    (h : N.Rule r es e) : (N.map f).Rule r (es.map (mapEdge f)) (mapEdge f e) := by
  have h0 : ∀ {w}, r.Guard w → r.Guard (f w) := fun h => by
    cases r
    · simpa [Reaction.Guard] using hf.monotone h
    · simpa [Reaction.Guard] using hf h
  cases h with
  | noCase => simpa [mapEdge] using .noCase ..
  | upperCase _ _ _ _ _ _ hd => simpa [mapEdge] using .upperCase _ _ _ _ _ _ hd
  | lowerCase _ _ _ _ _ _ hw hc => simpa [mapEdge] using .lowerCase _ _ _ _ _ _ (h0 hw) hc
  | crossCase _ _ _ _ _ _ _ hw hj hc =>
    simpa [mapEdge] using .crossCase _ _ _ _ _ _ _ (h0 hw) hj hc
  | labelRemoval _ _ _ _ hz =>
    exact .labelRemoval _ _ _ _ (by simpa [map] using hf.monotone hz)

private theorem exists_of_rule_map (hf : StrictMono f) {es : List (Edge V K G)}
    {es' : List (Edge V K H)} {e' : Edge V K H} (h : (N.map f).Rule r es' e')
    (hes : es.map (mapEdge f) = es') : ∃ e, N.Rule r es e ∧ mapEdge f e = e' := by
  have h0 : ∀ {w}, r.Guard (f w) → r.Guard w := fun {w} h => by
    cases r
    · exact hf.le_iff_le.mp (by simpa [Reaction.Guard] using h)
    · exact hf.lt_iff_lt.mp (by simpa [Reaction.Guard] using h)
  cases h <;>
    simp only [List.map_eq_cons_iff, List.map_eq_nil_iff, mapEdge, Edge.mk.injEq] at hes
  case noCase =>
    obtain ⟨⟨_, _, _, _⟩, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _⟩, _, rfl, ⟨h, rfl, rfl, rfl⟩,
      rfl⟩ := hes
    simp only at h
    subst h
    exact ⟨_, .noCase .., by simp [mapEdge]⟩
  case upperCase hd =>
    obtain ⟨⟨_, _, _, _⟩, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _⟩, _, rfl, ⟨h, rfl, rfl, rfl⟩,
      rfl⟩ := hes
    simp only at h
    subst h
    exact ⟨_, .upperCase _ _ _ _ _ _ hd, by simp [mapEdge]⟩
  case lowerCase hw hc =>
    obtain ⟨⟨_, _, _, _⟩, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _⟩, _, rfl, ⟨h, rfl, rfl, rfl⟩,
      rfl⟩ := hes
    simp only at h
    subst h
    exact ⟨_, .lowerCase _ _ _ _ _ _ (h0 hw) hc, by simp [mapEdge]⟩
  case crossCase hw hj hc =>
    obtain ⟨⟨_, _, _, _⟩, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _⟩, _, rfl, ⟨h, rfl, rfl, rfl⟩,
      rfl⟩ := hes
    simp only at h
    subst h
    exact ⟨_, .crossCase _ _ _ _ _ _ _ (h0 hw) hj hc, by simp [mapEdge]⟩
  case labelRemoval hz =>
    obtain ⟨⟨_, _, _, _⟩, _, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hes
    refine ⟨_, .labelRemoval _ _ _ _ (hf.le_iff_le.mp ?_), rfl⟩
    simpa [map] using hz

omit [LinearOrder G] [LinearOrder H] in
/-- A path is a path in another group of times. -/
theorem isWalk_map_iff {p : Edge V K H → Prop} {v : V} :
    ∀ {es : List (Edge V K G)} {u : V},
      (edgeGraph V K H).IsWalk p u v (es.map (mapEdge f)) ↔
      (edgeGraph V K G).IsWalk (fun e => p (mapEdge f e)) u v es
  | [], _ => Iff.rfl
  | _ :: _, _ => and_congr Iff.rfl (and_congr Iff.rfl isWalk_map_iff)

omit [LinearOrder G] [LinearOrder H] in
/-- The length of a path read in another group of times. -/
theorem walkWeight_map (es : List (Edge V K G)) :
    (edgeGraph V K H).walkWeight (es.map (mapEdge f)) = f ((edgeGraph V K G).walkWeight es) := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, ArcGraph.walkWeight_cons, ih, map_add]; rfl

/-- Semi-reducible negative loops do not depend on the group of times. -/
theorem hasSRNLoop_map_iff (hf : StrictMono f) :
    (N.map f).HasSRNLoop r ↔ N.HasSRNLoop r := by
  have hinj := mapEdge_injective (V := V) (K := K) hf.injective
  constructor
  · rintro ⟨u, es', hw, ⟨fs', ht, hl⟩, hneg⟩
    obtain ⟨es, rfl⟩ : ∃ es : List (Edge V K G), es.map (mapEdge f) = es' := by
      have := hw.mem
      clear hw ht hneg
      induction es' with
      | nil => exact ⟨[], rfl⟩
      | cons e es' ih =>
        obtain ⟨es, rfl⟩ := ih fun e he => this e (List.mem_cons_of_mem _ he)
        obtain ⟨e, _, rfl⟩ := exists_of_hasEdge_map (this e List.mem_cons_self)
        exact ⟨e :: es, rfl⟩
    have key : ∃ fs, Relation.ReflTransGen (N.Transforms r) es fs ∧
        fs.map (mapEdge f) = fs' := by
      clear hl
      induction ht with
      | refl => exact ⟨es, .refl, rfl⟩
      | tail _ h ih =>
        obtain ⟨fs, h₁, rfl⟩ := ih
        obtain ⟨⟨_, _⟩, ⟨e', rfl, hr⟩, hd⟩ := PostCorrespondence.rewrites_iff_exists_domino.mp h
        obtain ⟨xs, -, rfl⟩ := List.infix_map_iff.mp
          ((PostCorrespondence.Domino.exists_rewrites_iff_isInfix _ _).mp ⟨_, hd⟩)
        obtain ⟨e, hr', rfl⟩ := exists_of_rule_map hf hr rfl
        obtain ⟨gs, hg, rfl⟩ :=
          (PostCorrespondence.Domino.rewrites_map_iff hinj (d := ⟨xs, [e]⟩)).mp hd
        exact ⟨gs, h₁.tail (PostCorrespondence.rewrites_iff_exists_domino.mpr
          ⟨_, ⟨e, rfl, hr'⟩, hg⟩), rfl⟩
    obtain ⟨fs, h₁, rfl⟩ := key
    refine ⟨u, es, (isWalk_map_iff.mp hw).mono fun e he => ?_, ⟨fs, h₁, fun e he =>
      hl (mapEdge f e) (List.mem_map_of_mem he)⟩, ?_⟩
    · obtain ⟨e₀, h₀, h⟩ := exists_of_hasEdge_map ((isWalk_map_iff.mp hw).mem e he)
      exact hinj h ▸ h₀
    · rw [walkWeight_map, ← map_zero f] at hneg
      exact hf.lt_iff_lt.mp hneg
  · rintro ⟨u, es, hw, ⟨fs, ht, hl⟩, hneg⟩
    refine ⟨u, es.map (mapEdge f),
      isWalk_map_iff.mpr (hw.mono fun e he => hasEdge_map (hw.mem e he)),
      ⟨fs.map (mapEdge f), ?_, ?_⟩, ?_⟩
    · refine Relation.ReflTransGen.lift (List.map (mapEdge f)) ?_ _ _ ht
      intro _ _ h
      obtain ⟨⟨_, _⟩, ⟨e, rfl, hr⟩, hd⟩ := PostCorrespondence.rewrites_iff_exists_domino.mp h
      exact PostCorrespondence.rewrites_iff_exists_domino.mpr
        ⟨_, ⟨mapEdge f e, rfl, rule_map hf hr⟩, hd.map (mapEdge f)⟩
    · intro e he k
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      exact hl e he' k
    · rw [walkWeight_map, ← map_zero f]
      exact hf hneg

/-- A well-formed network is well-formed in another group of times. -/
theorem WellFormed.map (hf : StrictMono f) (hN : N.WellFormed) : (N.map f).WellFormed :=
  ⟨fun k => by simpa [STNU.map] using hf (hN.lower_pos k),
    fun k => hf.monotone (hN.lower_le_upper k), hN.tgt_injective⟩

/-- A weakly well-formed network is weakly well-formed in another group of times. -/
theorem WeaklyWellFormed.map (hf : StrictMono f) (hN : N.WeaklyWellFormed) :
    (N.map f).WeaklyWellFormed :=
  ⟨fun k => by simpa [STNU.map] using hf.monotone (hN.lower_nonneg k),
    fun k => hf.monotone (hN.lower_le_upper k),
    fun k => by simpa [STNU.map] using hf (hN.upper_pos k), hN.tgt_injective⟩

/-- **Controllability does not depend on the group of times**: a well-formed network with finitely
many time-points is dynamically controllable if and only if its image under a strictly monotone
homomorphism is. -/
theorem isDynamicallyControllable_map_iff [IsOrderedAddMonoid G] [IsOrderedAddMonoid H]
    [Finite V] (hf : StrictMono f) (hN : N.WellFormed) :
    (N.map f).IsDynamicallyControllable ↔ N.IsDynamicallyControllable := by
  rw [isDynamicallyControllable_iff_not_hasSRNLoop hN,
    isDynamicallyControllable_iff_not_hasSRNLoop (hN.map hf), hasSRNLoop_map_iff hf]

end Cslib.Algorithms.TemporalNetworks.STNU
