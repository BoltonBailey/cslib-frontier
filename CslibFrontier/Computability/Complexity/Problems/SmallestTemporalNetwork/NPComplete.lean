/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SmallestTemporalNetwork
import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Tactic.PolyTime

/-!
# Finding a smallest part of a temporal network is `NP`-complete

`Problems.SmallestTemporalNetwork` shows that it is `NP`-hard to decide whether `k` constraints of a
simple temporal network are enough for the same schedules, and likewise if they have to form a
dispatchable network. Here both problems are shown to be in `NP`, so they are `NP`-complete
(`equivalentPart_npComplete`, `dispatchablePart_npComplete`). The minimum equivalent digraph problem
reduces to the first one, so it is `NP`-complete as well (`minimumEquivalentDigraph_npComplete`).

## Certificates

A certificate lists the constraints that are kept, and some walks along them. A verifier only has
to add up bounds and compare them. Times do not occur in it, so it is the same for every ordered
ring.

*Same schedules.* For each constraint of the network there is a walk that is no heavier. Then every
schedule of the part meets all constraints. If the part has no schedule, one closed walk of negative
weight shows this instead. Such walks exist because the bounds that all schedules meet are the
weights of walks (`le_of_forall_isFeasiblePotential_of_close_eq_inr`).

*Dispatchable.* By `isDispatchable_iff_hasVeePaths`, any two time-points joined by a walk have to be
joined by a vee-path: a shortest walk with its negative bounds first. The certificate lists one for
each such pair. To check that they are shortest walks, it is enough that each time-point has one to
itself of weight at most `0`, and that a listed walk followed by a kept constraint is never lighter
than some listed walk with the same ends.

Closed walks of nonnegative weight can be left out of a walk. What remains has at most as many
constraints as there are time-points, and is still a vee-path if the walk was one. So certificates
are short.

## Relation to the literature

[Sou2017] shows that the first problem is `NP`-hard, and [KhullerRaghavachariYoung1995] that the
minimum equivalent digraph problem is; see `Problems.SmallestTemporalNetwork` and
`Problems.MinimumEquivalentDigraph`. Neither discusses membership in `NP`. For networks with a
schedule, the condition that every removed constraint has a walk that is no heavier is that of
[Sou2017], Definition 3 and Lemma 4. That the minimum equivalent digraph problem is `NP`-complete is
well known. [Sou2017] does not consider dispatchability.

As in `Problems.SmallestTemporalNetwork`, the number `k` counts entries of the matrix, so several
constraints from one time-point to another count once.

The promise problem `smallestPart` is not covered, as `NP` here consists of decision problems.

## Main results

* `Cslib.Complexity.TemporalNetwork.equivalentPart_npComplete`: it is `NP`-complete to decide
  whether `k` constraints have the same schedules.
* `Cslib.Complexity.TemporalNetwork.dispatchablePart_npComplete`: the same for dispatchable parts.
* `Cslib.Complexity.minimumEquivalentDigraph_npComplete`: the minimum equivalent digraph problem is
  `NP`-complete.

## References

* [K. C. Sou, *Minimum Equivalent Precedence Relation Systems*][Sou2017]
* [S. Khuller, B. Raghavachari and N. Young, *Approximating the Minimum Equivalent
  Digraph*][KhullerRaghavachariYoung1995]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM
open Algorithms.ShortestPaths Algorithms.TemporalNetworks

namespace TemporalNetwork

section Part

variable {V K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
  {E D : V → V → WithTop K}

/-- If all schedules of `E` meet the entries of `D`, and there is one, then for every entry of `D`
some walk in `E` is no heavier. -/
private theorem exists_walk_le [Finite V] [Nontrivial K]
    (hE : ∃ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s)
    (h : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) {i j : V} {w : K}
    (hw : D i j = w) : ∃ p, (distanceGraph E).IsWalk (fun _ => True) i j p ∧
      (distanceGraph E).walkWeight p ≤ w := by
  classical
  have := Fintype.ofFinite V
  by_cases hij : i = j
  · subst hij
    obtain ⟨s, hs⟩ := hE
    have := isFeasiblePotential_distanceGraph_iff.mp (h s hs) i i
    rw [hw] at this
    exact ⟨[], rfl, by simpa using (by exact_mod_cast this : s i ≤ s i + w)⟩
  have hks : ∀ v : V, v ∈ Finset.univ.toList := by simp
  obtain ⟨E', hc⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp hE
  have hle := le_of_forall_isFeasiblePotential_of_close_eq_inr hks hc h hij
  rw [hw] at hle
  obtain ⟨c, hc', hcw⟩ := WithTop.le_coe_iff.mp hle
  obtain ⟨p, hp, rfl⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr hc hc'
  exact ⟨p, hp, hcw⟩

/-- A part has the same schedules if it has a closed walk of negative weight, or for every entry of
the network a walk that is no heavier. -/
private theorem isEquivalentPart_of_walks (hED : ∀ i j, E i j = D i j ∨ E i j = ⊤)
    (h : (∃ i p, (distanceGraph E).IsWalk (fun _ => True) i i p ∧
        (distanceGraph E).walkWeight p < 0) ∨
      ∀ i j w, D i j = (w : K) → ∃ p, (distanceGraph E).IsWalk (fun _ => True) i j p ∧
        (distanceGraph E).walkWeight p ≤ w) : IsEquivalentPart E D := by
  refine ⟨hED, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rcases h with ⟨i, p, hp, hn⟩ | h
    · exact absurd (hs.walkWeight_nonneg hp) hn.not_ge
    · rw [isFeasiblePotential_distanceGraph_iff]
      intro i j
      cases hw : D i j with
      | top => simp
      | coe w =>
        obtain ⟨p, hp, hle⟩ := h i j w hw
        exact_mod_cast (hs.le_add_walkWeight hp).trans (add_le_add_right hle _)
  · rw [isFeasiblePotential_distanceGraph_iff] at hs ⊢
    intro i j
    rcases hED i j with h | h <;> simp [h, hs i j]

end Part

/-! ### The entries of the matrix as constraints -/

/-- The constraints between time-points for which no other constraint on the same two has a smaller
bound. -/
private def least (N : TemporalNetwork) : List TemporalConstraint :=
  N.constraints.filter fun c => decide (c.source ∈ N.points) && (decide (c.target ∈ N.points) &&
    N.constraints.all fun c' => !(decide (c'.source = c.source) && decide (c'.target = c.target)) ||
      decide (c.bound ≤ c'.bound))

private theorem mem_least {N : TemporalNetwork} {c : TemporalConstraint} : c ∈ N.least ↔
    c ∈ N.constraints ∧ c.source ∈ N.points ∧ c.target ∈ N.points ∧
      ∀ c' ∈ N.constraints, c'.source = c.source → c'.target = c.target → c.bound ≤ c'.bound := by
  simp only [least, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  grind

variable {N : TemporalNetwork} {F : List TemporalConstraint} {K : Type*} [Ring K] [LinearOrder K]
  {E : {v // v ∈ N.points} → {v // v ∈ N.points} → WithTop K}

/-- The constraints in `F` are the finite entries of `E`. -/
private structure Lists (F : List TemporalConstraint)
    (E : {v // v ∈ N.points} → {v // v ∈ N.points} → WithTop K) : Prop where
  entry : ∀ c ∈ F, ∃ hs ht, E ⟨c.source, hs⟩ ⟨c.target, ht⟩ = (c.bound : K)
  exists_mem : ∀ i j w, E i j = (w : K) →
    ∃ c ∈ F, c.source = i.val ∧ c.target = j.val ∧ (c.bound : K) = w

private theorem lists_least [IsStrictOrderedRing K] : Lists N.least (N.matrix K) where
  entry c hc := by
    obtain ⟨h, hs, ht, hle⟩ := mem_least.mp hc
    refine ⟨hs, ht, le_antisymm (List.minimum_le_of_mem' ?_) (List.le_minimum_of_forall_le ?_)⟩
    · exact List.mem_map.mpr ⟨c, by simp [h], rfl⟩
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, forall_exists_index, and_imp]
      rintro _ c' hc' h₁ h₂ rfl
      exact_mod_cast hle c' hc' h₁ h₂
  exists_mem i j w hw := by
    have := List.minimum_mem hw
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at this
    obtain ⟨c, ⟨hc, hs, ht⟩, rfl⟩ := this
    refine ⟨c, mem_least.mpr ⟨hc, hs ▸ i.property, ht ▸ j.property, fun c' hc' h₁ h₂ => ?_⟩, hs, ht,
      rfl⟩
    have : N.matrix K i j ≤ (c'.bound : K) := List.minimum_le_of_mem'
      (List.mem_map.mpr ⟨c', by simp [hc', h₁, h₂, hs, ht], rfl⟩)
    rw [hw] at this
    exact_mod_cast this

/-- `l` is a walk from `s` to `t`: the sources, followed by `t`, are `s` followed by the targets. -/
private abbrev Links (s t : ℕ) (l : List TemporalConstraint) : Prop :=
  s :: l.map (·.target) = l.map (·.source) ++ [t]

/-- The bounds of a list of constraints. -/
private abbrev total (l : List TemporalConstraint) : ℤ := (l.map (·.bound)).sum

omit [LinearOrder K] in
private theorem Lists.exists_isWalk (hF : Lists F E) : ∀ {l : List TemporalConstraint} {i j},
    (∀ c ∈ l, c ∈ F) → Links i.val j.val l →
      ∃ p, (distanceGraph E).IsWalk (fun _ => True) i j p ∧
        p.map (distanceGraph E).weight = l.map fun c => (c.bound : K)
  | [], i, j, _, h => ⟨[], Subtype.ext (by simpa [Links] using h), rfl⟩
  | c :: l, i, j, hl, h => by
    simp only [Links, List.map_cons, List.cons_append, List.cons.injEq] at h
    obtain ⟨hs, ht, hc⟩ := hF.entry c (hl c (by simp))
    obtain ⟨p, hp, hw⟩ := hF.exists_isWalk (i := ⟨c.target, ht⟩) (j := j)
      (fun c' h' => hl c' (List.mem_cons_of_mem _ h')) h.2
    refine ⟨⟨(⟨c.source, hs⟩, ⟨c.target, ht⟩), by simp [hc]⟩ :: p,
      ⟨Subtype.ext h.1.symm, trivial, hp⟩, ?_⟩
    rw [List.map_cons, List.map_cons, hw]
    congr 1
    exact WithTop.coe_injective ((coe_distanceGraph_weight _ _).trans hc)

omit [LinearOrder K] in
private theorem Lists.exists_links (hF : Lists F E) {j} : ∀ {p i},
    (distanceGraph E).IsWalk (fun _ => True) i j p → ∃ l : List TemporalConstraint,
      (∀ c ∈ l, c ∈ F) ∧ Links i.val j.val l ∧
        p.map (distanceGraph E).weight = l.map fun c => (c.bound : K)
  | [], i, h => ⟨[], by simp, by simpa [Links] using congrArg Subtype.val h, rfl⟩
  | a :: p, i, ⟨h, _, hp⟩ => by
    obtain ⟨l, hl, hij, hw⟩ := hF.exists_links hp
    obtain ⟨c, hc, hs, ht, hb⟩ := hF.exists_mem _ _ _ (coe_distanceGraph_weight E a).symm
    refine ⟨c :: l, by simpa [hc] using hl, ?_, by rw [List.map_cons, List.map_cons, hw, hb]⟩
    subst h
    simp only [Links, List.map_cons, List.cons_append, List.cons.injEq]
    exact ⟨hs.symm, ht ▸ hij⟩

omit [LinearOrder K] in
private theorem cast_total (l : List TemporalConstraint) :
    ((total l : ℤ) : K) = (l.map fun c => (c.bound : K)).sum := by
  simp [total, Int.cast_list_sum, Function.comp_def]

/-! ### Certificates -/

/-- A walk of constraints, and where it leads. -/
private structure ListedWalk where
  start : ℕ
  finish : ℕ
  arcs : List TemporalConstraint
  deriving DecidableEq

private dec_structure encListedWalk decListedWalk : ListedWalk where
  start : Decoder.nat, finish : Decoder.nat, arcs : (Decoder.list decTemporalConstraint)

/-- The constraints that are kept, and some walks along them. -/
private structure Certificate where
  /-- The constraints that are kept. -/
  kept : List TemporalConstraint
  /-- Walks along kept constraints. -/
  walks : List ListedWalk

private dec_structure encCertificate decCertificate : Certificate where
  kept : (Decoder.list decTemporalConstraint), walks : (Decoder.list decListedWalk)

/-- Not too many constraints are kept, all of them are entries of the matrix, and the walks are
walks along them. -/
private def checkKept (x : PartInstance × Certificate) : Bool :=
  decide (x.2.kept.length ≤ x.1.bound) && ((x.2.kept.all fun c => decide (c ∈ x.1.network.least)) &&
    x.2.walks.all fun p => (p.arcs.all fun c => decide (c ∈ x.2.kept)) &&
      decide (p.start :: p.arcs.map (·.target) = p.arcs.map (·.source) ++ [p.finish]))

/-- For every entry of the matrix there is a walk that is no heavier. -/
private def checkCovered (x : PartInstance × Certificate) : Bool :=
  x.1.network.least.all fun c => x.2.walks.any fun p =>
    decide (p.start = c.source) && (decide (p.finish = c.target) &&
      decide ((p.arcs.map (·.bound)).sum ≤ c.bound))

/-- Some walk is a closed walk of negative weight. -/
private def checkNegative (x : PartInstance × Certificate) : Bool :=
  x.2.walks.any fun p => decide (p.start = p.finish) && decide ((p.arcs.map (·.bound)).sum < 0)

/-- All walks have their negative bounds first. Each time-point has one to itself of weight at most
`0`, and a walk followed by a kept constraint is no lighter than some walk with the same ends. -/
private def checkVees (x : PartInstance × Certificate) : Bool :=
  (x.2.walks.all fun p => decide ((p.arcs.filter fun c => decide (c.bound < 0)) ++
      (p.arcs.filter fun c => !decide (c.bound < 0)) = p.arcs)) &&
    ((x.1.network.points.all fun v => x.2.walks.any fun p =>
      decide (p.start = v) && (decide (p.finish = v) &&
        decide ((p.arcs.map (·.bound)).sum ≤ 0))) &&
    x.2.walks.all fun p => x.2.kept.all fun c => !decide (p.finish = c.source) ||
      x.2.walks.any fun q => decide (q.start = p.start) && (decide (q.finish = c.target) &&
        decide ((q.arcs.map (·.bound)).sum ≤ (p.arcs.map (·.bound)).sum + c.bound)))

/-- The verifier for parts with the same schedules. -/
private def checkEquivalent (x : PartInstance × Certificate) : Bool :=
  checkKept x && (checkNegative x || checkCovered x)

/-- The verifier for dispatchable parts with the same schedules. -/
private def checkDispatchable (x : PartInstance × Certificate) : Bool :=
  checkKept x && (checkVees x && checkCovered x)

attribute [local fun_prop] encTemporalConstraint_source_polyTime
  encTemporalConstraint_target_polyTime encTemporalConstraint_bound_polyTime
  enc_points_polyTime enc_constraints_polyTime encPart_network_polyTime encPart_bound_polyTime
  encCertificate_kept_polyTime encCertificate_walks_polyTime
  encListedWalk_start_polyTime encListedWalk_finish_polyTime encListedWalk_arcs_polyTime

@[local fun_prop]
private theorem least_polyTime :
    ComputableInPolyTime least enc (encList encTemporalConstraint) := by
  unfold least
  fun_prop

private theorem checkKept_polyTime :
    ComputableInPolyTime checkKept (encProd encPart encCertificate) encBool := by
  unfold checkKept
  fun_prop

private theorem checkCovered_polyTime :
    ComputableInPolyTime checkCovered (encProd encPart encCertificate) encBool := by
  unfold checkCovered
  fun_prop

private theorem checkNegative_polyTime :
    ComputableInPolyTime checkNegative (encProd encPart encCertificate) encBool := by
  unfold checkNegative
  fun_prop

private theorem checkVees_polyTime :
    ComputableInPolyTime checkVees (encProd encPart encCertificate) encBool := by
  unfold checkVees
  fun_prop

private theorem checkEquivalent_polyTime :
    ComputableInPolyTime checkEquivalent (encProd encPart encCertificate) encBool := by
  have := checkKept_polyTime
  have := checkNegative_polyTime
  have := checkCovered_polyTime
  unfold checkEquivalent
  fun_prop

private theorem checkDispatchable_polyTime :
    ComputableInPolyTime checkDispatchable (encProd encPart encCertificate) encBool := by
  have := checkKept_polyTime
  have := checkVees_polyTime
  have := checkCovered_polyTime
  unfold checkDispatchable
  fun_prop

/-! ### Accepted certificates prove membership -/

section Sound

variable {I : PartInstance}

private theorem checkKept_iff {L : List ListedWalk} :
    checkKept (I, ⟨F, L⟩) = true ↔ F.length ≤ I.bound ∧
    (∀ c ∈ F, c ∈ I.network.least) ∧
      ∀ p ∈ L, (∀ c ∈ p.arcs, c ∈ F) ∧ Links p.start p.finish p.arcs := by
  simp [checkKept]

private theorem checkCovered_iff {L : List ListedWalk} :
    checkCovered (I, ⟨F, L⟩) = true ↔ ∀ c ∈ I.network.least,
      ∃ p ∈ L, p.start = c.source ∧ p.finish = c.target ∧ total p.arcs ≤ c.bound := by
  simp [checkCovered]

private theorem checkNegative_iff {L : List ListedWalk} : checkNegative (I, ⟨F, L⟩) = true ↔
    ∃ p ∈ L, p.start = p.finish ∧ total p.arcs < 0 := by
  simp [checkNegative]

private theorem checkVees_iff {L : List ListedWalk} : checkVees (I, ⟨F, L⟩) = true ↔
    (∀ p ∈ L, (p.arcs.filter fun c => decide (c.bound < 0)) ++
      (p.arcs.filter fun c => !decide (c.bound < 0)) = p.arcs) ∧
    (∀ v ∈ I.network.points, ∃ p ∈ L, p.start = v ∧ p.finish = v ∧ total p.arcs ≤ 0) ∧
    ∀ p ∈ L, ∀ c ∈ F, p.finish = c.source → ∃ q ∈ L, q.start = p.start ∧ q.finish = c.target ∧
      total q.arcs ≤ total p.arcs + c.bound := by
  simp [checkVees, imp_iff_not_or]

variable (N K) in
/-- The entries of the matrix for the constraints in `F`. -/
private noncomputable def keep (F : List TemporalConstraint) (i j : {v // v ∈ N.points}) :
    WithTop K :=
  open Classical in
    if ∃ c ∈ F, c.source = i.val ∧ c.target = j.val then N.matrix K i j else ⊤

private theorem lists_keep [IsStrictOrderedRing K] (hF : ∀ c ∈ F, c ∈ N.least) :
    Lists F (keep N K F) where
  entry c hc := by
    obtain ⟨hs, ht, h⟩ := lists_least (K := K).entry c (hF c hc)
    exact ⟨hs, ht, by rw [keep, ite_eq_left ⟨c, hc, rfl, rfl⟩, h]⟩
  exists_mem i j w hw := by
    unfold keep at hw
    split_ifs at hw with h
    swap
    · exact absurd hw WithTop.top_ne_coe
    obtain ⟨c, hc, hs, ht⟩ := h
    obtain ⟨hs', ht', h⟩ := lists_least (K := K).entry c (hF c hc)
    refine ⟨c, hc, hs, ht, WithTop.coe_injective ?_⟩
    rw [← h, ← hw]
    congr 1 <;> exact Subtype.ext (by assumption)

private theorem numEntries_keep_le : numEntries (keep N K F) ≤ F.length := by
  classical
  let f : {v // v ∈ N.points} × {v // v ∈ N.points} → ℕ × ℕ := fun e => (e.1, e.2)
  have hf : Function.Injective f := fun a b h =>
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [numEntries, ← Set.ncard_image_of_injective _ hf, ← List.length_map (f := fun c =>
    (c.source, c.target)) (as := F)]
  refine le_trans (Set.ncard_le_ncard (t := ((F.map fun c => (c.source, c.target)).toFinset :
    Set (ℕ × ℕ))) ?_ (Finset.finite_toSet _)) ?_
  · rintro _ ⟨e, he, rfl⟩
    simp only [Set.mem_ofPred_eq, keep, ne_eq, ite_eq_right_iff, not_forall] at he
    obtain ⟨⟨c, hc, hs, ht⟩, -⟩ := he
    simpa [f] using ⟨c, hc, hs, ht⟩
  · rw [Set.ncard_coe_finset]
    exact List.toFinset_card_le _

private theorem keep_eq_or (i j) : keep N K F i j = N.matrix K i j ∨ keep N K F i j = ⊤ := by
  unfold keep
  split_ifs <;> simp

variable [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A listed walk, in the matrix. -/
private theorem Lists.exists_isWalk_total (hF : Lists F E) {l : List TemporalConstraint} {i j}
    (hl : ∀ c ∈ l, c ∈ F) (h : Links i.val j.val l) :
    ∃ p, (distanceGraph E).IsWalk (fun _ => True) i j p ∧
      (distanceGraph E).walkWeight p = (total l : ℤ) ∧
      p.map (distanceGraph E).weight = l.map fun c => (c.bound : K) := by
  obtain ⟨p, hp, hw⟩ := hF.exists_isWalk hl h
  exact ⟨p, hp, by rw [ArcGraph.walkWeight, hw, cast_total], hw⟩

private theorem covered {L : List ListedWalk} (hF : Lists F E)
    (hL : ∀ p ∈ L, (∀ c ∈ p.arcs, c ∈ F) ∧ Links p.start p.finish p.arcs)
    (h : ∀ c ∈ N.least, ∃ p ∈ L, p.start = c.source ∧ p.finish = c.target ∧
      total p.arcs ≤ c.bound) (i j) (w : K) (hw : N.matrix K i j = w) :
    ∃ p, (distanceGraph E).IsWalk (fun _ => True) i j p ∧
      (distanceGraph E).walkWeight p ≤ w := by
  obtain ⟨c, hc, hs, ht, rfl⟩ := lists_least.exists_mem i j w hw
  obtain ⟨p, hp, h₁, h₂, hle⟩ := h c hc
  obtain ⟨q, hq, hqw, -⟩ := hF.exists_isWalk_total (hL p hp).1
    (h₁.trans hs ▸ h₂.trans ht ▸ (hL p hp).2)
  exact ⟨q, hq, by rw [hqw]; exact_mod_cast hle⟩

private theorem sound_equivalent {L : List ListedWalk} (h : checkEquivalent (I, ⟨F, L⟩) = true) :
    ∃ E, IsEquivalentPart E (I.network.matrix K) ∧ numEntries E ≤ I.bound := by
  simp only [checkEquivalent, Bool.and_eq_true, Bool.or_eq_true, checkKept_iff, checkNegative_iff,
    checkCovered_iff] at h
  obtain ⟨⟨hb, hF, hL⟩, h⟩ := h
  have hl := lists_keep (K := K) hF
  refine ⟨_, isEquivalentPart_of_walks (keep_eq_or (F := F)) (h.imp ?_ (covered hl hL)),
    numEntries_keep_le.trans hb⟩
  rintro ⟨p, hp, hsf, hn⟩
  obtain ⟨hp', hlk⟩ := hL p hp
  have hs : p.start ∈ I.network.points := by
    cases ha : p.arcs with
    | nil => simp [ha, total] at hn
    | cons c l =>
      rw [ha] at hlk hp'
      obtain ⟨hs, -⟩ := hl.entry c (hp' c (by simp))
      simp only [Links, List.map_cons, List.cons_append, List.cons.injEq] at hlk
      exact hlk.1 ▸ hs
  obtain ⟨q, hq, hqw, -⟩ := hl.exists_isWalk_total (i := ⟨_, hs⟩) (j := ⟨_, hs⟩) hp'
    (by rw [← hsf] at hlk; exact hlk)
  exact ⟨_, q, hq, by rw [hqw]; exact_mod_cast hn⟩

private theorem hasVeePaths_of_check {L : List ListedWalk} (hF : Lists F E)
    (hL : ∀ p ∈ L, (∀ c ∈ p.arcs, c ∈ F) ∧ Links p.start p.finish p.arcs)
    (h : (∀ p ∈ L, (p.arcs.filter fun c => decide (c.bound < 0)) ++
      (p.arcs.filter fun c => !decide (c.bound < 0)) = p.arcs) ∧
    (∀ v ∈ N.points, ∃ p ∈ L, p.start = v ∧ p.finish = v ∧ total p.arcs ≤ 0) ∧
    ∀ p ∈ L, ∀ c ∈ F, p.finish = c.source → ∃ q ∈ L, q.start = p.start ∧ q.finish = c.target ∧
      total q.arcs ≤ total p.arcs + c.bound) : HasVeePaths E := by
  obtain ⟨hv, h0, hstep⟩ := h
  -- the listed walks are no heavier than any walk
  have key : ∀ (i j : {v // v ∈ N.points}) l, (∀ c ∈ l, c ∈ F) → Links i.val j.val l →
      ∃ q ∈ L, q.start = i.val ∧ q.finish = j.val ∧ total q.arcs ≤ total l := by
    intro i j l hl hlk
    obtain ⟨p, hp, hs, hf, hw⟩ := h0 i i.property
    suffices ∀ (l : List TemporalConstraint) (p : ListedWalk), (∀ c ∈ l, c ∈ F) → p ∈ L →
        Links p.finish j.val l → ∃ q ∈ L, q.start = p.start ∧ q.finish = j.val ∧
          total q.arcs ≤ total p.arcs + total l by
      obtain ⟨q, hq, h₁, h₂, h₃⟩ := this l p hl hp (hf ▸ hlk)
      exact ⟨q, hq, h₁.trans hs, h₂, by linarith⟩
    intro l
    induction l with
    | nil => exact fun p _ hp h => ⟨p, hp, rfl, by simpa [Links] using h, by simp [total]⟩
    | cons c l ih =>
      intro p hl hp h
      simp only [Links, List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨q, hq, h₁, h₂, h₃⟩ := hstep p hp c (hl c (by simp)) h.1
      obtain ⟨r, hr, h₄, h₅, h₆⟩ := ih q (fun c' h' => hl c' (List.mem_cons_of_mem _ h')) hq
        (h₂ ▸ h.2)
      refine ⟨r, hr, h₄.trans h₁, h₅, h₆.trans ?_⟩
      simp only [total, List.map_cons, List.sum_cons] at h₃ ⊢
      linarith
  rintro i j ⟨r, hr⟩
  obtain ⟨l, hl, hlk, -⟩ := hF.exists_links hr
  obtain ⟨q, hq, h₁, h₂, -⟩ := key i j l hl hlk
  obtain ⟨m, hm, hmin⟩ := (L.toFinset.filter fun p => p.start = i.val ∧ p.finish = j.val)
    |>.exists_min_image (fun p => total p.arcs) ⟨q, by simp [hq, h₁, h₂]⟩
  simp only [Finset.mem_filter, List.mem_toFinset, and_imp] at hm hmin
  obtain ⟨hm, hs, hf⟩ := hm
  obtain ⟨p, hp, hpw, hpm⟩ := hF.exists_isWalk_total (hL m hm).1 (hs ▸ hf ▸ (hL m hm).2)
  rw [← hv m hm, List.map_append] at hpm
  obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp hpm
  refine ⟨a, b, hp, fun x hx => ?_, fun x hx => ?_, fun r hr => ?_⟩
  · have := ha ▸ List.mem_map_of_mem (f := (distanceGraph E).weight) hx
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at this
    obtain ⟨c, ⟨-, hc⟩, hcx⟩ := this
    exact hcx ▸ by exact_mod_cast hc
  · have := hb ▸ List.mem_map_of_mem (f := (distanceGraph E).weight) hx
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt] at this
    obtain ⟨c, ⟨-, hc⟩, hcx⟩ := this
    exact hcx ▸ by exact_mod_cast hc
  · obtain ⟨l, hl, hlk, hlw⟩ := hF.exists_links hr
    obtain ⟨q, hq, h₁, h₂, h₃⟩ := key i j l hl hlk
    rw [hpw, ArcGraph.walkWeight, hlw, ← cast_total]
    exact_mod_cast (hmin q hq h₁ h₂).trans h₃

private theorem sound_dispatchable {L : List ListedWalk}
    (h : checkDispatchable (I, ⟨F, L⟩) = true) :
    ∃ E, IsEquivalentPart E (I.network.matrix K) ∧ IsDispatchable E ∧ numEntries E ≤ I.bound := by
  simp only [checkDispatchable, Bool.and_eq_true, checkKept_iff, checkVees_iff,
    checkCovered_iff] at h
  obtain ⟨⟨hb, hF, hL⟩, hv, h⟩ := h
  have hl := lists_keep (K := K) hF
  exact ⟨_, isEquivalentPart_of_walks (keep_eq_or (F := F)) (.inr (covered hl hL h)),
    isDispatchable_iff_hasVeePaths.mpr (hasVeePaths_of_check hl hL hv),
    numEntries_keep_le.trans hb⟩

end Sound

/-! ### Members have short certificates -/

section Complete

/-- The entries of a part are some of the constraints, no more of them than there are entries. -/
private theorem exists_lists_of_part [IsStrictOrderedRing K]
    (hE : ∀ i j, E i j = N.matrix K i j ∨ E i j = ⊤) :
    ∃ F, Lists F E ∧ (∀ c ∈ F, c ∈ N.least) ∧ F.length ≤ numEntries E ∧
      F.length ≤ N.constraints.length := by
  classical
  let F := N.least.dedup.filter fun c => ∃ hs ht, E ⟨c.source, hs⟩ ⟨c.target, ht⟩ ≠ ⊤
  have hF : ∀ c, c ∈ F ↔ c ∈ N.least ∧ ∃ hs ht, E ⟨c.source, hs⟩ ⟨c.target, ht⟩ ≠ ⊤ := by
    simp [F]
  have hl : Lists F E :=
    { entry := fun c hc => by
        obtain ⟨hc, hs, ht, h⟩ := (hF c).mp hc
        obtain ⟨_, _, h'⟩ := lists_least (K := K).entry c hc
        exact ⟨hs, ht, ((hE _ _).resolve_right h).trans h'⟩
      exists_mem := fun i j w hw => by
        have h := (hE i j).resolve_right (hw ▸ WithTop.coe_ne_top)
        obtain ⟨c, hc, hs, ht, hb⟩ := lists_least.exists_mem i j w (h ▸ hw)
        refine ⟨c, (hF c).mpr ⟨hc, hs ▸ i.property, ht ▸ j.property, ?_⟩, hs, ht, hb⟩
        have h₁ : (⟨c.source, hs ▸ i.property⟩ : {v // v ∈ N.points}) = i := Subtype.ext hs
        have h₂ : (⟨c.target, ht ▸ j.property⟩ : {v // v ∈ N.points}) = j := Subtype.ext ht
        rw [h₁, h₂, hw]
        exact WithTop.coe_ne_top }
  refine ⟨F, hl, fun c hc => ((hF c).mp hc).1, ?_, ?_⟩
  · have hnd : F.Nodup := (List.nodup_dedup _).filter _
    rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset, numEntries]
    let f : TemporalConstraint → ℕ × ℕ := fun c => (c.source, c.target)
    let g : {v // v ∈ N.points} × {v // v ∈ N.points} → ℕ × ℕ := fun e => (e.1, e.2)
    have hf : Set.InjOn f (F.toFinset : Set TemporalConstraint) := by
      intro a ha b hb hab
      simp only [List.coe_toFinset, Set.mem_ofPred_eq] at ha hb
      obtain ⟨hs, ht, ha⟩ := hl.entry a ha
      obtain ⟨hs', ht', hb⟩ := hl.entry b hb
      obtain ⟨as, at', ab⟩ := a
      obtain ⟨bs, bt, bb⟩ := b
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hab
      have := WithTop.coe_injective (ha.symm.trans hb)
      simpa [f] using (by exact_mod_cast this : ab = bb)
    rw [← hf.ncard_image]
    refine le_trans (Set.ncard_le_ncard (t := g '' {e | E e.1 e.2 ≠ ⊤}) ?_ (Set.toFinite _))
      (Set.ncard_image_le (Set.toFinite _))
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨-, hs, ht, h⟩ := (hF c).mp (by simpa using hc)
    exact ⟨(⟨_, hs⟩, ⟨_, ht⟩), h, rfl⟩
  · exact (List.length_filter_le _ _).trans
      ((List.dedup_sublist _).length_le.trans (List.length_filter_le _ _))

private theorem card_points_le (N : TemporalNetwork) :
    Fintype.card {v // v ∈ N.points} ≤ N.points.length := by
  rw [Fintype.card_of_subtype N.points.toFinset (by simp)]
  exact List.toFinset_card_le _

/-- One walk for each pair of time-points for which there is a suitable one. -/
private theorem exists_listedWalks
    (R : {v // v ∈ N.points} → {v // v ∈ N.points} → List TemporalConstraint → Prop) :
    ∃ L : List ListedWalk, (∀ p ∈ L, ∃ i j, p.start = i.val ∧ p.finish = j.val ∧ R i j p.arcs) ∧
      (∀ i j, (∃ l, R i j l) → ∃ p ∈ L, p.start = i.val ∧ p.finish = j.val ∧ R i j p.arcs) ∧
      L.length ≤ N.points.length * N.points.length := by
  classical
  have h : ∀ e : {v // v ∈ N.points} × {v // v ∈ N.points}, ∃ l, (∃ l, R e.1 e.2 l) → R e.1 e.2 l :=
    fun e => by
      by_cases h : ∃ l, R e.1 e.2 l
      · exact h.imp fun _ h _ => h
      · exact ⟨[], fun h' => absurd h' h⟩
  choose f hf using h
  let S := Finset.univ.filter fun e : {v // v ∈ N.points} × {v // v ∈ N.points} =>
    ∃ l, R e.1 e.2 l
  have hS : ∀ e, e ∈ S.toList ↔ ∃ l, R e.1 e.2 l := by simp [S]
  refine ⟨S.toList.map fun e => ⟨e.1, e.2, f e⟩, fun p hp => ?_, fun i j h => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact ⟨e.1, e.2, rfl, rfl, hf e ((hS e).mp he)⟩
  · exact ⟨_, List.mem_map.mpr ⟨(i, j), (hS _).mpr h, rfl⟩, rfl, rfl, hf (i, j) h⟩
  · rw [List.length_map, Finset.length_toList]
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (card_points_le N) (card_points_le N)

omit [LinearOrder K] in
/-- A walk of the matrix, as a list. -/
private theorem Lists.exists_links_total (hF : Lists F E) {i j p}
    (hp : (distanceGraph E).IsWalk (fun _ => True) i j p) : ∃ l : List TemporalConstraint,
      (∀ c ∈ l, c ∈ F) ∧ Links i.val j.val l ∧ l.length = p.length ∧
        (distanceGraph E).walkWeight p = (total l : ℤ) ∧
        p.map (distanceGraph E).weight = l.map fun c => (c.bound : K) := by
  obtain ⟨l, hl, h, hw⟩ := hF.exists_links hp
  exact ⟨l, hl, h, by simpa using (congrArg List.length hw).symm,
    by rw [ArcGraph.walkWeight, hw, cast_total], hw⟩

/-- The size of a certificate. -/
private theorem length_encCertificate_le {I : PartInstance} {F : List TemporalConstraint}
    {L : List ListedWalk} (hF : ∀ c ∈ F, c ∈ I.network.least)
    (hFl : F.length ≤ I.network.constraints.length)
    (hL : ∀ p ∈ L, p.start ∈ I.network.points ∧ p.finish ∈ I.network.points ∧
      (∀ c ∈ p.arcs, c ∈ F) ∧ p.arcs.length ≤ I.network.points.length)
    (hLl : L.length ≤ I.network.points.length * I.network.points.length) :
    (encCertificate ⟨F, L⟩).length ≤
      (22 * (Polynomial.X + 1) ^ 4 : Polynomial ℕ).eval (encPart I).length := by
  set m := (encPart I).length with hm
  have hN := encPart_network_length_le I
  have hp := (enc_points_length_le I.network).trans hN
  have hc := (enc_constraints_length_le I.network).trans hN
  have hpl : I.network.points.length ≤ m := (length_le_length_encList _ _).trans hp
  have hcl : I.network.constraints.length ≤ m := (length_le_length_encList _ _).trans hc
  have hv : ∀ v ∈ I.network.points, (encNat v).length ≤ m := fun v h =>
    (length_le_encList_of_mem _ h).trans hp
  have hb : ∀ c ∈ F, (encTemporalConstraint c).length ≤ 1 * (m + 1) ^ 1 := fun c h =>
    ((length_le_encList_of_mem _ (mem_least.mp (hF c h)).1).trans hc).trans
      (by rw [pow_one]; omega)
  have h₁ : (encList encTemporalConstraint F).length ≤ 3 * (m + 1) ^ 2 :=
    length_encList_le_pow encTemporalConstraint (hFl.trans hcl) hb
  have h₂ : ∀ p ∈ L, (encListedWalk p).length ≤ 7 * (m + 1) ^ 2 := fun p h => by
    obtain ⟨hs, hf, ha, hl⟩ := hL p h
    have h₃ : (encList encTemporalConstraint p.arcs).length ≤ 3 * (m + 1) ^ 2 :=
      length_encList_le_pow encTemporalConstraint (hl.trans hpl) fun c h => hb c (ha c h)
    have : (encListedWalk p).length = 2 * (encNat p.start).length + 1 +
        (2 * (encNat p.finish).length + 1 + (encList encTemporalConstraint p.arcs).length) := by
      change (encProd encNat (encProd encNat _) (p.start, p.finish, p.arcs)).length = _
      simp only [length_encProd]
    have := hv _ hs
    have := hv _ hf
    have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by omega) _
    omega
  have h₃ := length_encList_le_mul encListedWalk (hLl.trans (Nat.mul_le_mul hpl hpl)) h₂
  change (encProd _ _ (F, L)).length ≤ _
  rw [length_encProd]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  have h₄ : m * m * (2 * (7 * (m + 1) ^ 2) + 1) ≤ 15 * (m + 1) ^ 4 := by
    have : m * m ≤ (m + 1) ^ 2 := by nlinarith
    calc _ ≤ (m + 1) ^ 2 * (15 * (m + 1) ^ 2) := by gcongr; nlinarith
      _ = _ := by ring
  have h₅ : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h₆ : 1 ≤ (m + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

variable [IsStrictOrderedRing K] {I : PartInstance}

private theorem complete_equivalent
    (h : ∃ E, IsEquivalentPart E (I.network.matrix K) ∧ numEntries E ≤ I.bound) :
    ∃ C, checkEquivalent (I, C) = true ∧ (encCertificate C).length ≤
      (22 * (Polynomial.X + 1) ^ 4 : Polynomial ℕ).eval (encPart I).length := by
  classical
  obtain ⟨E, hE, hn⟩ := h
  obtain ⟨F, hl, hF, hFn, hFl⟩ := exists_lists_of_part hE.eq_or_eq_top
  have hcard := card_points_le I.network
  by_cases hs : ∃ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s
  · obtain ⟨L, h₁, h₂, h₃⟩ := exists_listedWalks (N := I.network) fun i j l =>
      (∀ c ∈ l, c ∈ F) ∧ Links i.val j.val l ∧ l.length ≤ I.network.points.length ∧
        ∀ w : K, I.network.matrix K i j = w → ((total l : ℤ) : K) ≤ w
    refine ⟨⟨F, L⟩, ?_, length_encCertificate_le hF hFl (fun p hp => ?_) h₃⟩
    · simp only [checkEquivalent, Bool.and_eq_true, Bool.or_eq_true, checkKept_iff,
        checkCovered_iff]
      refine ⟨⟨hFn.trans hn, hF, fun p hp => ?_⟩, .inr fun c hc => ?_⟩
      · obtain ⟨i, j, hi, hj, ha, hlk, -⟩ := h₁ p hp
        exact ⟨ha, hi ▸ hj ▸ hlk⟩
      · obtain ⟨hi, hj, hw⟩ := lists_least (K := K).entry c hc
        obtain ⟨p, hp, hle⟩ := exists_walk_le hs (fun s => (hE.isFeasiblePotential_iff s).mp) hw
        obtain ⟨s, hs⟩ := hs
        obtain ⟨q, -, hq, hqp, hql⟩ :=
          hp.exists_sublist_length_lt_card fun _ _ => hs.walkWeight_nonneg
        obtain ⟨l, hl₁, hl₂, hl₃, hl₄, -⟩ := hl.exists_links_total hq
        obtain ⟨p, hp, h₄, h₅, -, -, -, h₆⟩ := h₂ _ _ ⟨l, hl₁, hl₂, hl₃ ▸ hql.le.trans hcard,
          fun w hw' => hl₄ ▸ hqp.trans (hle.trans_eq (WithTop.coe_injective (hw.symm.trans hw')))⟩
        exact ⟨p, hp, h₄, h₅, by exact_mod_cast h₆ _ hw⟩
    · obtain ⟨i, j, hi, hj, ha, -, hll, -⟩ := h₁ p hp
      exact ⟨hi ▸ i.property, hj ▸ j.property, ha, hll⟩
  · have hcyc := not_not.mp ((ArcGraph.exists_isFeasiblePotential_iff_not_exists_negSimpleCycle
      (G := distanceGraph E) (p := fun _ => True) (vs := Finset.univ.toList)
      (arcs := Finset.univ.toList) (by simp) (by simp) (by simp)).not.mp hs)
    obtain ⟨p, hp, hneg⟩ := hcyc
    obtain ⟨a, r, rfl⟩ := List.exists_cons_of_ne_nil hp.ne_nil
    obtain ⟨hw, hnd⟩ := hp
    obtain ⟨l, hl₁, hl₂, hl₃, hl₄, -⟩ := hl.exists_links_total hw
    have hlen : l.length ≤ I.network.points.length := by
      rw [hl₃]
      exact (by simpa using hnd.length_le_card : (a :: r).length ≤ _).trans hcard
    have hi := ((distanceGraph E).src a).property
    refine ⟨⟨F, [⟨((distanceGraph E).src a).val, ((distanceGraph E).src a).val, l⟩]⟩, ?_,
      length_encCertificate_le hF hFl (by simpa using ⟨hi, hl₁, hlen⟩) ?_⟩
    · simp only [checkEquivalent, Bool.and_eq_true, Bool.or_eq_true, checkKept_iff,
        checkNegative_iff]
      refine ⟨⟨hFn.trans hn, hF, by simpa using ⟨hl₁, hl₂⟩⟩, .inl ⟨_, List.mem_singleton.mpr rfl,
        rfl, ?_⟩⟩
      rw [hl₄] at hneg
      exact_mod_cast hneg
    · have := List.length_pos_of_mem hi
      exact Nat.mul_pos this this

private theorem complete_dispatchable (h : ∃ E, IsEquivalentPart E (I.network.matrix K) ∧
      IsDispatchable E ∧ numEntries E ≤ I.bound) :
    ∃ C, checkDispatchable (I, C) = true ∧ (encCertificate C).length ≤
      (22 * (Polynomial.X + 1) ^ 4 : Polynomial ℕ).eval (encPart I).length := by
  classical
  obtain ⟨E, hE, hd, hn⟩ := h
  obtain ⟨F, hl, hF, hFn, hFl⟩ := exists_lists_of_part hE.eq_or_eq_top
  have hcard := card_points_le I.network
  obtain ⟨s, hs⟩ : ∃ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s :=
    hd.exists_schedule.imp fun _ => isFeasiblePotential_distanceGraph_iff.mpr
  let R (i j : {v // v ∈ I.network.points}) (l : List TemporalConstraint) : Prop :=
    (∀ c ∈ l, c ∈ F) ∧ Links i.val j.val l ∧ l.length ≤ I.network.points.length ∧
      ((l.filter fun c => decide (c.bound < 0)) ++
        (l.filter fun c => !decide (c.bound < 0)) = l) ∧
      ∀ r : List TemporalConstraint, (∀ c ∈ r, c ∈ F) → Links i.val j.val r → total l ≤ total r
  have hR : ∀ i j p, (distanceGraph E).IsWalk (fun _ => True) i j p → ∃ l, R i j l := by
    intro i j p hp
    obtain ⟨a, b, hab, ha, hb, hmin⟩ := isDispatchable_iff_hasVeePaths.mp hd i j ⟨p, hp⟩
    obtain ⟨q, hqs, hq, hqp, hql⟩ :=
      hab.exists_sublist_length_lt_card fun _ _ => hs.walkWeight_nonneg
    obtain ⟨a', b', rfl, ha', hb'⟩ := List.sublist_append_iff.mp hqs
    obtain ⟨l, hl₁, hl₂, hl₃, hl₄, hl₅⟩ := hl.exists_links_total hq
    refine ⟨l, hl₁, hl₂, hl₃ ▸ hql.le.trans hcard, ?_, fun r hr₁ hr₂ => ?_⟩
    · rw [List.map_append] at hl₅
      obtain ⟨x, y, rfl, hx, hy⟩ := List.map_eq_append_iff.mp hl₅.symm
      have hx' : ∀ c ∈ x, c.bound < 0 := fun c hc => by
        obtain ⟨e, he, hec⟩ := List.mem_map.mp (hx ▸ List.mem_map_of_mem hc)
        exact_mod_cast hec ▸ ha e (ha'.subset he)
      have hy' : ∀ c ∈ y, ¬ c.bound < 0 := fun c hc => by
        obtain ⟨e, he, hec⟩ := List.mem_map.mp (hy ▸ List.mem_map_of_mem hc)
        exact not_lt.mpr (by exact_mod_cast hec ▸ hb e (hb'.subset he))
      rw [List.filter_append, List.filter_append, List.filter_eq_self.mpr (by simpa using hx'),
        List.filter_eq_nil_iff.mpr (by simpa using hy'), List.filter_eq_nil_iff.mpr
        (by simpa using hx'), List.filter_eq_self.mpr (by simpa using hy'), List.append_nil,
        List.nil_append]
    · obtain ⟨t, ht, htw, -⟩ := hl.exists_isWalk_total hr₁ hr₂
      have := hqp.trans (hmin t ht)
      rw [hl₄, htw] at this
      exact_mod_cast this
  obtain ⟨L, h₁, h₂, h₃⟩ := exists_listedWalks R
  -- the listed walk between two time-points is no heavier than any other
  have key : ∀ (i j : {v // v ∈ I.network.points}) l, (∀ c ∈ l, c ∈ F) → Links i.val j.val l →
      ∃ q ∈ L, q.start = i.val ∧ q.finish = j.val ∧ total q.arcs ≤ total l := by
    intro i j l hl₁ hl₂
    obtain ⟨p, hp, -⟩ := hl.exists_isWalk hl₁ hl₂
    obtain ⟨q, hq, hi, hj, -, -, -, -, hm⟩ := h₂ i j (hR i j p hp)
    exact ⟨q, hq, hi, hj, hm l hl₁ hl₂⟩
  refine ⟨⟨F, L⟩, ?_, length_encCertificate_le hF hFl (fun p hp => ?_) h₃⟩
  · simp only [checkDispatchable, Bool.and_eq_true, checkKept_iff, checkVees_iff,
      checkCovered_iff]
    refine ⟨⟨hFn.trans hn, hF, fun p hp => ?_⟩, ⟨fun p hp => ?_, fun v hv => ?_,
      fun p hp c hc hpc => ?_⟩, fun c hc => ?_⟩
    · obtain ⟨i, j, hi, hj, ha, hlk, -⟩ := h₁ p hp
      exact ⟨ha, hi ▸ hj ▸ hlk⟩
    · obtain ⟨i, j, -, -, -, -, -, hv, -⟩ := h₁ p hp
      exact hv
    · exact key ⟨v, hv⟩ ⟨v, hv⟩ [] (by simp) rfl
    · obtain ⟨i, j, hi, hj, ha, hlk, -⟩ := h₁ p hp
      obtain ⟨-, ht, -⟩ := hl.entry c hc
      obtain ⟨q, hq, h₄, h₅, h₆⟩ := key i ⟨c.target, ht⟩ (p.arcs ++ [c])
        (by simpa [or_imp, forall_and, hc] using ha) (by
          have : i.val :: p.arcs.map (·.target) = p.arcs.map (·.source) ++ [j.val] := hlk
          simp only [Links, List.map_append, List.map_cons, List.map_nil]
          rw [← List.cons_append, this, ← hj, hpc])
      exact ⟨q, hq, h₄.trans hi.symm, h₅, by simpa [total] using h₆⟩
    · obtain ⟨hi, hj, hw⟩ := lists_least (K := K).entry c hc
      obtain ⟨p, hp, hle⟩ :=
        exists_walk_le ⟨s, hs⟩ (fun s => (hE.isFeasiblePotential_iff s).mp) hw
      obtain ⟨l, hl₁, hl₂, -, hl₄, -⟩ := hl.exists_links_total hp
      obtain ⟨q, hq, h₄, h₅, h₆⟩ := key _ _ l hl₁ hl₂
      rw [hl₄] at hle
      exact ⟨q, hq, h₄, h₅, h₆.trans (by exact_mod_cast hle)⟩
  · obtain ⟨i, j, hi, hj, ha, -, hll, -⟩ := h₁ p hp
    exact ⟨hi ▸ i.property, hj ▸ j.property, ha, hll⟩

end Complete

/-! ### Examples -/

/-- `0` and `1` are simultaneous, and a third constraint holds for all times. -/
private def loop : TemporalNetwork := ⟨[0, 1], [⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 5⟩]⟩

/-- Two constraints are enough. The empty walks show that the third one follows, and that nothing
is lighter than the listed walks. -/
private example : checkDispatchable (⟨loop, 2⟩, ⟨[⟨0, 1, 0⟩, ⟨1, 0, 0⟩],
    [⟨0, 0, []⟩, ⟨1, 1, []⟩, ⟨0, 1, [⟨0, 1, 0⟩]⟩, ⟨1, 0, [⟨1, 0, 0⟩]⟩]⟩) = true := by
  simp [checkDispatchable, checkVees, checkCovered, checkKept, least, loop]

/-- A certificate that keeps only one of them is rejected if a walk uses the other. -/
private example : checkEquivalent (⟨loop, 1⟩, ⟨[⟨0, 1, 0⟩],
    [⟨0, 0, []⟩, ⟨0, 1, [⟨0, 1, 0⟩]⟩, ⟨1, 0, [⟨1, 0, 0⟩]⟩]⟩) = false := by
  simp [checkEquivalent, checkKept]

/-- Without schedules, a negative cycle is enough for the first problem. The verifier for the second
one rejects this certificate. -/
private example : (fun x => (checkEquivalent x, checkDispatchable x))
    (⟨⟨[0, 1], [⟨0, 0, -1⟩, ⟨0, 1, 0⟩]⟩, 1⟩, ⟨[⟨0, 0, -1⟩], [⟨0, 0, [⟨0, 0, -1⟩]⟩]⟩) =
      (true, false) := by
  simp [checkEquivalent, checkDispatchable, checkNegative, checkVees, checkKept, least]

/-! ### The problems are `NP`-complete -/

variable (K) [IsStrictOrderedRing K]

/-- **It is `NP`-complete to decide whether at most `k` constraints of a network have the same
schedules.** -/
theorem equivalentPart_npComplete : NPComplete encPart
    {I : PartInstance | ∃ E, IsEquivalentPart E (I.network.matrix K) ∧ numEntries E ≤ I.bound} :=
  ⟨mem_NP_of_check decCertificate checkEquivalent_polyTime (fun _ _ h => sound_equivalent h)
      fun _ h => complete_equivalent h,
    equivalentPart_npHard K⟩

/-- **It is `NP`-complete to decide whether at most `k` constraints of a network form a dispatchable
network with the same schedules.** -/
theorem dispatchablePart_npComplete : NPComplete encPart
    {I : PartInstance | ∃ E, IsEquivalentPart E (I.network.matrix K) ∧ IsDispatchable E ∧
      numEntries E ≤ I.bound} :=
  ⟨mem_NP_of_check decCertificate checkDispatchable_polyTime (fun _ _ h => sound_dispatchable h)
      fun _ h => complete_dispatchable h,
    dispatchablePart_npHard K⟩

end TemporalNetwork

/-- **The minimum equivalent digraph problem is `NP`-complete.** -/
theorem minimumEquivalentDigraph_npComplete :
    NPComplete encMinimumEquivalentDigraph minimumEquivalentDigraph :=
  ⟨(TemporalNetwork.minimumEquivalentDigraph_polyTimeReducible_equivalentPart ℤ).mem_NP
      (TemporalNetwork.equivalentPart_npComplete ℤ).1,
    minimumEquivalentDigraph_npHard⟩

end Cslib.Complexity
