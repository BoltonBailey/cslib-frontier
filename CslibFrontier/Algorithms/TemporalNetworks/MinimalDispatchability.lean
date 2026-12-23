/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Dispatchability
public import Mathlib.Data.Set.Card
import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Minimal dispatchable networks

A dispatchable network can be executed by checks between neighbouring time-points only, and every
entry adds such checks. The closed matrix of a consistent network has an entry for any two
time-points joined by a path. This file removes the entries that execution does not need, by the
triangle rule of [MuscettolaMorrisTsamardinos1998], and proves that no equivalent dispatchable
network has fewer. Time-points at fixed distances are contracted first, as in
[TsamardinosMuscettolaMorris1998].

An entry `D i j` is *dominated* (`IsDominated`) if a shortest path from `i` to `j` goes through a
third time-point `k` and

* both `D i j` and `D k j` are nonnegative: the deadline that `k` gives `j` is at least as strict;
* or both `D i j` and `D i k` are negative: waiting for `k` keeps `i` at least as long.

`removeDominated` removes all these entries at once. For that, no two time-points may be at a fixed
distance from each other: `0 < D i j + D j i` for `i ≠ j` in the closed matrix.

## The proof

*The remaining entries are enough.* They have a vee-path of weight `D i j` for any joined `i` and
`j`, by induction on the number of time-points that lie on a shortest path between them. If `D i j`
is negative and dominated, take the `k` that dominates it with the fewest time-points between `i`
and `k`. Then `D i k` is not dominated, and a vee-path from `k` to `j` continues it. For a
nonnegative entry, the same happens at the other end. There are fewer time-points between `i` and
`k` than between `i` and `j` because no two are at a fixed distance. By
`isDispatchable_iff_hasVeePaths`, the network is dispatchable.

*They are needed.* A dispatchable network with the same schedules has a vee-path of weight `D i j`.
If `D i j` is negative, the path starts with a negative arc, to `k` say. Either `k = j`, and the
network has the entry `D i j`, or `k` dominates it. For a nonnegative entry, look at the last arc.

## Fixed distances

A task of fixed duration puts its start and end at a fixed distance. Then two entries can dominate
each other, and removing both loses a constraint. [TsamardinosMuscettolaMorris1998] contracts the
time-points at fixed distances first. `minimalForm` does the same:

* time-points at a fixed distance from each other form a *component*, and are joined in a two-way
  chain in the order of their times;
* between components, only entries between the earliest time-points are kept, and of these only the
  ones that are not dominated by another earliest time-point.

This needs that no two time-points are forced to be simultaneous: not both `D i j = 0` and
`D j i = 0`. Two time-points that can be simultaneous, but need not be, are allowed.

*It is enough.* The matrix of the earliest time-points has no fixed distances, so the argument above
gives vee-paths between them. From any time-point, the chain leads down to the earliest one by
negative entries, and up again by nonnegative ones. So the vee-paths extend to all time-points.

*Nothing smaller is.* Each entry of the minimal form is charged to an entry of a given equivalent
dispatchable network (`Charged`), and no entry is charged twice. In a component, every time-point
but the earliest needs a negative entry out of it and a nonnegative one into it. Between two
components, an entry that is not dominated needs some entry from the first to the second.

## Differences from the sources

These are about [MuscettolaMorrisTsamardinos1998], *the source*:

* The source has no condition on fixed distances. [Morris2016] (p. 246) gives a network with a fixed
  distance where its algorithm (Figure 5) removes two entries that do not dominate each other, but
  are dominated by others, and the result is not equivalent. The example `rigid` at the end of this
  file is that network with another weight. In the example `late`, the result of `removeDominated`
  is not dispatchable. With fixed distances two entries can also dominate each other. If no third
  entry dominates them, Figure 5 keeps one of the two, and `removeDominated` neither.
* Figure 5 can work with fixed distances, as it does for the source's own example (Figures 1 and 7).
  Here they are covered by `minimalForm`.
* *Minimal* means having the fewest edges, as in the source (p. 448). It is not enough that no
  edge can be removed: with fixed distances, such networks differ in size. For three simultaneous
  time-points there is one with three entries and one with four (`cycle` and `star`).
* Dispatchability is that of [Morris2016], Definition 8. The source defines it by a controller that
  begins with a start time-point at time `0` (Figure 3). That the two agree is not proved here.
* Theorem 4 is about a single edge of a dispatchable network that satisfies the triangle
  inequality: it says exactly when removing the edge changes no execution. It is not stated here,
  and neither is Theorem 2, that the closed matrix is dispatchable. The theorems below are about the
  outcome of removing all dominated entries.
* Domination is defined by the source's triangle rule (Theorem 3), not by comparing bounds in all
  executions (Definition 1). That the two agree is not proved here.
* The proof uses vee-paths, which are from [Morris2016], instead of comparing executions before and
  after removing an edge.
* Times lie in any linearly ordered commutative group. For the lower bound it must be nontrivial: if
  `0` is the only time, then an entry `0` constrains nothing. That the schedules stay the same holds
  in any linearly ordered cancellative commutative monoid.
* The source's algorithm marks edges of the closed matrix, with a choice where two dominate each
  other, and then deletes the marked ones. `removeDominated` has no such choice. It can be computed,
  and there is no claim about its running time.
* The source assumes a connected network (p. 445). Here the network need not be connected, and
  entries of the closed matrix may be `⊤`.

And these about [TsamardinosMuscettolaMorris1998]:

* It joins a component in a doubly-linked chain and does not state the order. Here it is the order
  of the times. With another order the network need not be dispatchable.
* It assumes that no two time-points are simultaneous for its Theorem 8 only, and collapses such
  time-points to one before. Here this is a hypothesis of all theorems on `minimalForm`.
  `SimultaneousTimePoints` covers the collapsing. The last two examples show that the schedules can
  change without it, and that the result can have more entries than needed.
* It says that its result has the minimum number of edges, and refers to
  [MuscettolaMorrisTsamardinos1998]. It has no separate proof for networks with fixed distances.
  The counting argument here is our own.
* `minimalForm` is defined on the closed matrix. The algorithm of [TsamardinosMuscettolaMorris1998]
  works on the input graph and is a variant of Johnson's. That it computes this network is not
  proved, and there is no claim about its running time or its use of space.
* Its method for the smallest maximum outdegree is not covered.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.IsDominated`: the triangle rule.
* `Cslib.Algorithms.TemporalNetworks.removeDominated`: the matrix without its dominated entries.
* `Cslib.Algorithms.TemporalNetworks.AtFixedDistance`,
  `Cslib.Algorithms.TemporalNetworks.IsEarliest` and
  `Cslib.Algorithms.TemporalNetworks.IsAdjacent`: components and the order in them.
* `Cslib.Algorithms.TemporalNetworks.contractFixed`: the entries between earliest time-points.
* `Cslib.Algorithms.TemporalNetworks.minimalForm`: `removeDominated` after contracting fixed
  distances, and the chains.

## Main results

* `Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_removeDominated_iff`: the schedules stay
  the same.
* `Cslib.Algorithms.TemporalNetworks.isDispatchable_removeDominated`: the result is dispatchable.
* `Cslib.Algorithms.TemporalNetworks.eq_removeDominated_of_isDispatchable`: every equivalent
  dispatchable network has all its entries.
* `Cslib.Algorithms.TemporalNetworks.ncard_removeDominated_le`: so none has fewer.
* `Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_minimalForm_iff`,
  `Cslib.Algorithms.TemporalNetworks.isDispatchable_minimalForm` and
  `Cslib.Algorithms.TemporalNetworks.ncard_minimalForm_le`: with fixed distances, `minimalForm`
  keeps the schedules, is dispatchable, and no equivalent dispatchable network has fewer entries.
* `Cslib.Algorithms.TemporalNetworks.minimalForm_eq_removeDominated`: without fixed distances it is
  `removeDominated`.

## References

* [Muscettola, Morris and Tsamardinos, *Reformulating Temporal Plans for Efficient
  Execution*][MuscettolaMorrisTsamardinos1998], Theorems 2-4 and Sections 4 and 5.
* [Tsamardinos, Muscettola and Morris, *Fast Transformation of Temporal Plans for Efficient
  Execution*][TsamardinosMuscettolaMorris1998], Figure 3, Lemma 1 and Theorem 8.
* [Morris, *The Mathematics of Dispatchability Revisited*][Morris2016], p. 246,
  Definition 8 and Theorem 2.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths

variable {V G : Type*} [LinearOrder G]

section Definitions

variable [AddCommMonoid G]

/-- The entry `D i j` of a closed matrix is dominated: it is not `⊤`, a third time-point `k` lies
on a shortest path from `i` to `j`, and its entry of the same sign, into `j` or out of `i`, makes
`D i j` unneeded for execution. This is the triangle rule of [MuscettolaMorrisTsamardinos1998],
Theorem 3 (p. 447). -/
@[expose] def IsDominated (D : V → V → WithTop G) (i j : V) : Prop :=
  D i j ≠ ⊤ ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ D i k + D k j = D i j ∧
    (0 ≤ D i j ∧ 0 ≤ D k j ∨ D i j < 0 ∧ D i k < 0)

instance [Fintype V] [DecidableEq V] (D : V → V → WithTop G) (i j : V) :
    Decidable (IsDominated D i j) :=
  inferInstanceAs (Decidable (D i j ≠ ⊤ ∧ ∃ k, k ≠ i ∧ k ≠ j ∧ D i k + D k j = D i j ∧
    (0 ≤ D i j ∧ 0 ≤ D k j ∨ D i j < 0 ∧ D i k < 0)))

/-- Remove the dominated entries and the diagonal. -/
@[expose] def removeDominated [Fintype V] [DecidableEq V] (D : V → V → WithTop G) :
    V → V → WithTop G :=
  fun i j => if i = j ∨ IsDominated D i j then ⊤ else D i j

end Definitions

/-! ### Walks -/

section Walks

variable [AddCommGroup G] [IsOrderedAddMonoid G] {D E : V → V → WithTop G}

private theorem walkWeight_nonneg_of_forall {q} (h : ∀ a ∈ q, 0 ≤ (distanceGraph D).weight a) :
    0 ≤ (distanceGraph D).walkWeight q :=
  List.sum_nonneg (by simpa using h)

private theorem walkWeight_neg_of_forall : ∀ {p}, p ≠ [] →
    (∀ a ∈ p, (distanceGraph D).weight a < 0) → (distanceGraph D).walkWeight p < 0
  | [a], _, h => by simpa using h a
  | a :: b :: p, _, h => by
    rw [ArcGraph.walkWeight_cons]
    exact add_neg (h a (by simp))
      (walkWeight_neg_of_forall (by simp) fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- Between distinct time-points, no walk of `E` is shorter than an entry of `D`. -/
private theorem le_walkWeight (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hE : ∀ i j, i ≠ j → D i j ≤ E i j) {s : V → G}
    (hs : (distanceGraph E).IsFeasiblePotential (fun _ => True) s) {i j : V} {p}
    (hp : (distanceGraph E).IsWalk (fun _ => True) i j p) (hij : i ≠ j) :
    D i j ≤ ((distanceGraph E).walkWeight p : G) := by
  classical
  have := le_walkWeight_of_triangle (d := fun i j => if i = j then 0 else D i j) (by simp)
    (fun i j => ?_) (triangle_zero_diag tri) hp
  · simpa [hij] using this
  · split_ifs with h
    · subst h
      have := isFeasiblePotential_distanceGraph_iff.mp hs i i
      refine WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := s i)) ?_
      rwa [add_zero]
    · exact hE i j h

end Walks

/-! ### The remaining entries are enough -/

section Enough

variable [AddCommMonoid G] [IsOrderedCancelAddMonoid G] {D : V → V → WithTop G}

/-- The time-points in between on a shortest path from `i` to `j`. -/
private def between (D : V → V → WithTop G) (i j : V) : Set V :=
  {k | k ≠ i ∧ k ≠ j ∧ D i k + D k j = D i j}

private theorem between_ssubset_left (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hr : ∀ i j, i ≠ j → 0 < D i j + D j i) {i j k : V} (hij : D i j ≠ ⊤)
    (hk : k ∈ between D i j) : between D i k ⊂ between D i j := by
  refine ⟨fun l ⟨h₁, _, h₃⟩ => ?_, fun h => (h hk).2.1 rfl⟩
  obtain ⟨-, hkj, hk⟩ := hk
  refine ⟨h₁, ?_, le_antisymm ?_ (tri i j l)⟩
  · rintro rfl
    refine absurd (hr k l hkj) (not_lt.mpr (WithTop.le_of_add_le_add_left hij ?_))
    rw [add_comm (D k l), ← add_assoc, h₃, hk, add_zero]
  · calc D i l + D l j ≤ D i l + (D l k + D k j) := by gcongr; exact tri l j k
      _ = D i j := by rw [← add_assoc, h₃, hk]

private theorem between_ssubset_right (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hr : ∀ i j, i ≠ j → 0 < D i j + D j i) {i j k : V} (hij : D i j ≠ ⊤)
    (hk : k ∈ between D i j) : between D k j ⊂ between D i j := by
  have flip : ∀ a b, between (fun x y => D y x) a b = between D b a := fun a b => by
    ext c
    simp only [between, Set.mem_ofPred_eq, add_comm (D c a)]
    tauto
  rw [← flip, ← flip] at *
  exact between_ssubset_left (D := fun x y => D y x)
    (fun i j k => (tri j i k).trans_eq (add_comm _ _)) (fun i j h => hr j i h.symm) hij hk

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Vee-paths of a network that has all entries that are not dominated, by induction on the
time-points in between. -/
private theorem hasVeePath [Finite V] (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hr : ∀ i j, i ≠ j → 0 < D i j + D j i) {E : V → V → WithTop G}
    (keep : ∀ {i j}, i ≠ j → D i j ≠ ⊤ → ¬ IsDominated D i j → E i j = D i j)
    (i j : V) (hij : i ≠ j) (htop : D i j ≠ ⊤) : HasVeePath E D i j := by
  by_cases hd : IsDominated D i j
  swap
  · have he := keep hij htop hd
    let a : {e : V × V // E e.1 e.2 ≠ ⊤} := ⟨(i, j), he ▸ htop⟩
    have ha := (coe_distanceGraph_weight _ a).trans he
    rcases lt_or_ge (D i j) 0 with h | h
    · exact ⟨[a], [], ⟨rfl, trivial, rfl⟩, by simpa using by exact_mod_cast ha.trans_lt h,
        by simp, by simpa using ha⟩
    · exact ⟨[], [a], ⟨rfl, trivial, rfl⟩, by simp,
        by simpa using by exact_mod_cast h.trans_eq ha.symm, by simpa using ha⟩
  rcases lt_or_ge (D i j) 0 with hneg | hnn
  · obtain ⟨k, ⟨hk, hk0⟩, hmin⟩ := Set.exists_min_image {k | k ∈ between D i j ∧ D i k < 0}
      (fun k => (between D i k).ncard) (Set.toFinite _) (by
        obtain ⟨k, h₁, h₂, h₃, h | h⟩ := hd.2
        · exact absurd h.1 (not_le.mpr hneg)
        · exact ⟨k, ⟨h₁, h₂, h₃⟩, h.2⟩)
    obtain ⟨hik, hkj⟩ := WithTop.add_ne_top.mp (hk.2.2 ▸ htop)
    have he := keep hk.1.symm hik (by
      rintro ⟨-, l, h₁, h₂, h₃, h | h⟩
      · exact absurd h.1 (not_le.mpr hk0)
      · exact absurd (hmin l ⟨(between_ssubset_left tri hr htop hk).1 ⟨h₁, h₂, h₃⟩, h.2⟩)
          (not_le.mpr (Set.ncard_lt_ncard (between_ssubset_left tri hr hik ⟨h₁, h₂, h₃⟩))))
    have := Set.ncard_lt_ncard (between_ssubset_right tri hr htop hk)
    exact .cons (he ▸ hk0) (hasVeePath tri hr keep k j hk.2.1 hkj) (he ▸ hk.2.2)
  · obtain ⟨k, ⟨hk, hk0⟩, hmin⟩ := Set.exists_min_image {k | k ∈ between D i j ∧ 0 ≤ D k j}
      (fun k => (between D k j).ncard) (Set.toFinite _) (by
        obtain ⟨k, h₁, h₂, h₃, h | h⟩ := hd.2
        · exact ⟨k, ⟨h₁, h₂, h₃⟩, h.2⟩
        · exact absurd hnn (not_le.mpr h.1))
    obtain ⟨hik, hkj⟩ := WithTop.add_ne_top.mp (hk.2.2 ▸ htop)
    have he := keep hk.2.1 hkj (by
      rintro ⟨-, l, h₁, h₂, h₃, h | h⟩
      · exact absurd (hmin l ⟨(between_ssubset_right tri hr htop hk).1 ⟨h₁, h₂, h₃⟩, h.2⟩)
          (not_le.mpr (Set.ncard_lt_ncard (between_ssubset_right tri hr hkj ⟨h₁, h₂, h₃⟩)))
      · exact absurd hk0 (not_le.mpr h.1))
    have := Set.ncard_lt_ncard (between_ssubset_left tri hr htop hk)
    exact .concat (he ▸ hkj) (he ▸ hk0) (hasVeePath tri hr keep i k hk.1.symm hik) (he ▸ hk.2.2)
termination_by (between D i j).ncard

omit [IsOrderedCancelAddMonoid G] in
private theorem le_removeDominated (i j : V) : D i j ≤ removeDominated D i j := by
  unfold removeDominated
  split_ifs <;> simp

omit [IsOrderedCancelAddMonoid G] in
private theorem keep_removeDominated {i j : V} (hij : i ≠ j) (_ : D i j ≠ ⊤)
    (h : ¬ IsDominated D i j) : removeDominated D i j = D i j := by
  simp [removeDominated, hij, h]

omit [Fintype V] [DecidableEq V] in
/-- A network with vee-paths for a closed matrix, and no smaller entries, has the same schedules. -/
private theorem isFeasiblePotential_iff_of_hasVeePath {D' E : V → V → WithTop G} {ks : List V}
    (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') (hle : ∀ i j, D' i j ≤ E i j)
    (hv : ∀ i j, i ≠ j → D' i j ≠ ⊤ → HasVeePath E D' i j) {s : V → G} :
    (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  classical
  have tri : ∀ i j k, D' i j ≤ D' i k + D' k j := fun i j k => le_add_of_close_eq_inr h (hks k) i j
  rw [← isFeasiblePotential_iff_of_close_eq_inr h]
  refine ⟨fun hs => isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_, fun hs => ?_⟩
  · cases hw : D' i j with
    | top => simp
    | coe w =>
      by_cases hij : i = j
      · rw [← hw, ← hij]
        exact le_add_of_nonneg_right (zero_le_diag tri i)
      · obtain ⟨p, q, hpq, -, -, hpq'⟩ := hv i j hij (by simp [hw])
        rw [← hw, ← hpq']
        exact_mod_cast hs.le_add_walkWeight hpq
  · rw [isFeasiblePotential_distanceGraph_iff] at hs ⊢
    exact fun i j => (hs i j).trans (add_le_add_right (hle i j) _)

/-- **Removing the dominated entries keeps the schedules**, if no two time-points are at a fixed
distance from each other. -/
theorem isFeasiblePotential_removeDominated_iff {D' : V → V → WithTop G} {ks : List V}
    (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hr : ∀ i j, i ≠ j → 0 < D' i j + D' j i) {s : V → G} :
    (distanceGraph (removeDominated D')).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s :=
  isFeasiblePotential_iff_of_hasVeePath hks h le_removeDominated
    (hasVeePath (fun i j k => le_add_of_close_eq_inr h (hks k) i j) hr keep_removeDominated)

end Enough

section Results

variable [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype V] [DecidableEq V]
  {D D' E : V → V → WithTop G} {ks : List V}

omit [Fintype V] [DecidableEq V] in
private theorem isDispatchable_of_hasVeePath [Finite V] (hks : ∀ v, v ∈ ks)
    (h : close D ks = .inr D') (hle : ∀ i j, D' i j ≤ E i j)
    (hv : ∀ i j, i ≠ j → D' i j ≠ ⊤ → HasVeePath E D' i j) :
    IsDispatchable E := by
  classical
  cases nonempty_fintype V
  have tri : ∀ i j k, D' i j ≤ D' i k + D' k j := fun i j k => le_add_of_close_eq_inr h (hks k) i j
  have hs := (isFeasiblePotential_iff_of_hasVeePath hks h hle hv).mpr
    (isFeasiblePotential_schedule hks h)
  rw [isDispatchable_iff_hasVeePaths]
  rintro i j ⟨r, hr'⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨[], [], rfl, by simp, by simp, fun r hr => by simpa using hs.walkWeight_nonneg hr⟩
  have hle : ∀ {r}, (distanceGraph E).IsWalk (fun _ => True) i j r →
      D' i j ≤ ((distanceGraph E).walkWeight r : G) := fun hr =>
    le_walkWeight tri (fun i j _ => hle i j) hs hr hij
  obtain ⟨p, q, hpq, hp, hq, hw⟩ := hv i j hij (ne_top_of_le_ne_top WithTop.coe_ne_top (hle hr'))
  exact ⟨p, q, hpq, hp, hq, fun r hr => by exact_mod_cast hw.trans_le (hle hr)⟩

/-- **The closed matrix without its dominated entries is dispatchable**, if no two time-points are
at a fixed distance from each other (after [MuscettolaMorrisTsamardinos1998], Theorems 2 and 4). -/
theorem isDispatchable_removeDominated (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hr : ∀ i j, i ≠ j → 0 < D' i j + D' j i) : IsDispatchable (removeDominated D') :=
  isDispatchable_of_hasVeePath hks h le_removeDominated
    (hasVeePath (fun i j k => le_add_of_close_eq_inr h (hks k) i j) hr keep_removeDominated)

omit [Fintype V] [DecidableEq V] in
/-- A vee-path of nonnegative weight ends with the entry itself or with one that dominates it. -/
private theorem eq_or_exists_of_nonneg (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hE : ∀ i j, i ≠ j → D i j ≤ E i j) {s : V → G}
    (hs : (distanceGraph E).IsFeasiblePotential (fun _ => True) s) {i j : V} (hij : i ≠ j)
    (h0 : 0 ≤ D i j) {p}
    (hp : ∀ a ∈ p, (distanceGraph E).weight a < 0) (q)
    (hw : (distanceGraph E).IsWalk (fun _ => True) i j (p ++ q))
    (hq : ∀ a ∈ q, 0 ≤ (distanceGraph E).weight a)
    (hle : ((distanceGraph E).walkWeight (p ++ q) : WithTop G) ≤ D i j) :
    E i j = D i j ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ E k j ≠ ⊤ ∧ D i k + D k j = D i j ∧ 0 ≤ D k j := by
  induction q using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at hw hle
    have hne : p ≠ [] := by
      rintro rfl
      exact hij hw
    have := h0.trans (le_walkWeight tri hE hs hw hij)
    exact absurd (walkWeight_neg_of_forall hne hp) (not_lt.mpr (by exact_mod_cast this))
  | append_singleton q a ih =>
    rw [← List.append_assoc] at hw hle
    obtain ⟨k, hk, ⟨rfl, -, rfl⟩⟩ := ArcGraph.isWalk_append.mp hw
    have ha := hq a (by simp)
    have ha' := coe_distanceGraph_weight E a
    rw [ArcGraph.walkWeight_append, WithTop.coe_add, ArcGraph.walkWeight_cons,
      ArcGraph.walkWeight_nil, add_zero] at hle
    change _ ≤ D i a.val.2 at hle
    change (distanceGraph E).IsWalk _ i a.val.1 _ at hk
    change i ≠ a.val.2 at hij
    change E i a.val.2 = D i a.val.2 ∨ ∃ k, k ≠ i ∧ k ≠ a.val.2 ∧ E k a.val.2 ≠ ⊤ ∧
      D i k + D k a.val.2 = D i a.val.2 ∧ 0 ≤ D k a.val.2
    by_cases h₁ : a.val.1 = a.val.2
    · rw [h₁] at hk
      exact ih hk (fun b hb => hq b (by simp [hb]))
        ((le_add_of_nonneg_right (by exact_mod_cast ha)).trans hle)
    have h₂ := hE _ _ h₁
    by_cases h₃ : i = a.val.1
    · subst h₃
      refine .inl (le_antisymm ?_ h₂)
      rw [← ha']
      exact (le_add_of_nonneg_left (by exact_mod_cast hs.walkWeight_nonneg hk)).trans hle
    · have h₄ := le_walkWeight tri hE hs hk h₃
      have h₅ := tri i a.val.2 a.val.1
      rw [← ha'] at h₂
      refine .inr ⟨a.val.1, Ne.symm h₃, h₁, a.prop,
        le_antisymm ((add_le_add h₄ h₂).trans hle) h₅, ?_⟩
      have := WithTop.le_of_add_le_add_left WithTop.coe_ne_top
        (hle.trans (h₅.trans (add_le_add_left h₄ _)))
      exact le_trans (by exact_mod_cast ha) this

omit [Fintype V] [DecidableEq V] in
/-- A vee-path of negative weight starts with the entry itself or with one that dominates it. -/
private theorem eq_or_exists_of_neg (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hE : ∀ i j, i ≠ j → D i j ≤ E i j) {s : V → G}
    (hs : (distanceGraph E).IsFeasiblePotential (fun _ => True) s) {i j : V}
    (h0 : D i j < 0) {p q}
    (hw : (distanceGraph E).IsWalk (fun _ => True) i j (p ++ q))
    (hp : ∀ a ∈ p, (distanceGraph E).weight a < 0) (hq : ∀ a ∈ q, 0 ≤ (distanceGraph E).weight a)
    (hle : ((distanceGraph E).walkWeight (p ++ q) : WithTop G) ≤ D i j) :
    E i j = D i j ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ E i k ≠ ⊤ ∧ D i k + D k j = D i j ∧ D i k < 0 := by
  obtain _ | ⟨a, p⟩ := p
  · exact absurd (hle.trans_lt h0)
      (not_lt.mpr (by exact_mod_cast walkWeight_nonneg_of_forall hq))
  obtain ⟨rfl, -, hw⟩ := hw
  have ha := hp a (by simp)
  have ha' := coe_distanceGraph_weight E a
  have h₁ : a.val.1 ≠ a.val.2 := fun h => by
    have := hs a trivial
    change s a.val.2 ≤ s a.val.1 + _ at this
    rw [h, le_add_iff_nonneg_right] at this
    exact absurd ha (not_lt.mpr this)
  have h₂ := hE _ _ h₁
  rw [List.cons_append, ArcGraph.walkWeight_cons, WithTop.coe_add] at hle
  change _ ≤ D a.val.1 j at hle
  change (distanceGraph E).IsWalk _ a.val.2 j _ at hw
  change E a.val.1 j = D a.val.1 j ∨ ∃ k, k ≠ a.val.1 ∧ k ≠ j ∧ E a.val.1 k ≠ ⊤ ∧
    D a.val.1 k + D k j = D a.val.1 j ∧ D a.val.1 k < 0
  by_cases h₃ : a.val.2 = j
  · subst h₃
    refine .inl (le_antisymm ?_ h₂)
    rw [← ha']
    exact (le_add_of_nonneg_right (by exact_mod_cast hs.walkWeight_nonneg hw)).trans hle
  · rw [← ha'] at h₂
    exact .inr ⟨a.val.2, h₁.symm, h₃, a.prop, le_antisymm
      ((add_le_add h₂ (le_walkWeight tri hE hs hw h₃)).trans hle) (tri _ _ _),
      h₂.trans_lt (by exact_mod_cast ha)⟩

omit [Fintype V] [DecidableEq V] in
/-- An equivalent dispatchable network has each entry of the closed matrix, or one that dominates
it. -/
private theorem eq_or_exists [Finite V] [Nontrivial G] (hks : ∀ v, v ∈ ks)
    (h : close D ks = .inr D') (hE : IsDispatchable E)
    (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) {i j : V} (hne : i ≠ j)
    (hij : D' i j ≠ ⊤) :
    (D' i j < 0 → E i j = D' i j ∨
      ∃ k, k ≠ i ∧ k ≠ j ∧ E i k ≠ ⊤ ∧ D' i k + D' k j = D' i j ∧ D' i k < 0) ∧
    (0 ≤ D' i j → E i j = D' i j ∨
      ∃ k, k ≠ i ∧ k ≠ j ∧ E k j ≠ ⊤ ∧ D' i k + D' k j = D' i j ∧ 0 ≤ D' k j) := by
  classical
  cases nonempty_fintype V
  have tri : ∀ i j k, D' i j ≤ D' i k + D' k j := fun i j k => le_add_of_close_eq_inr h (hks k) i j
  have hπ := (hs _).mpr (isFeasiblePotential_schedule hks h)
  obtain ⟨E', hE'⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp ⟨_, hπ⟩
  have hle : ∀ i j, i ≠ j → D' i j ≤ E i j := fun i j hij =>
    le_of_forall_isFeasiblePotential_of_close_eq_inr hks h (fun s => (hs s).mpr) hij
  have hle' : E' i j ≤ D' i j := le_of_forall_isFeasiblePotential_of_close_eq_inr hks hE'
    (fun s h' => (isFeasiblePotential_iff_of_close_eq_inr h).mpr ((hs s).mp h')) hne
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top hij hle')
  obtain ⟨r, hr, rfl⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr hE' hw.symm
  obtain ⟨p, q, hpq, hp, hq, hmin⟩ := isDispatchable_iff_hasVeePaths.mp hE i j ⟨r, hr⟩
  have hw : ((distanceGraph E).walkWeight (p ++ q) : WithTop G) ≤ D' i j :=
    le_trans (by exact_mod_cast hmin r hr) (hw.trans_le hle')
  exact ⟨fun h0 => eq_or_exists_of_neg tri hle hπ h0 hpq hp hq hw,
    fun h0 => eq_or_exists_of_nonneg tri hle hπ hne h0 hp q hpq hq hw⟩

/-- **The entries that are not dominated are needed**: every dispatchable network with the same
schedules has them. Fixed distances are allowed here. -/
theorem eq_removeDominated_of_isDispatchable [Nontrivial G] (hks : ∀ v, v ∈ ks)
    (h : close D ks = .inr D') (hE : IsDispatchable E)
    (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) {i j : V}
    (hij : removeDominated D' i j ≠ ⊤) : E i j = removeDominated D' i j := by
  have hc : ¬ (i = j ∨ IsDominated D' i j) := fun hc => hij (by simp [removeDominated, hc])
  have he : removeDominated D' i j = D' i j := by simp [removeDominated, hc]
  rw [he] at hij ⊢
  obtain ⟨hne, hd⟩ := not_or.mp hc
  obtain ⟨hneg, hnn⟩ := eq_or_exists hks h hE hs hne hij
  rcases lt_or_ge (D' i j) 0 with h0 | h0
  · exact (hneg h0).resolve_right fun ⟨k, h₁, h₂, _, h₃, h₄⟩ =>
      hd ⟨hij, k, h₁, h₂, h₃, .inr ⟨h0, h₄⟩⟩
  · exact (hnn h0).resolve_right fun ⟨k, h₁, h₂, _, h₃, h₄⟩ =>
      hd ⟨hij, k, h₁, h₂, h₃, .inl ⟨h0, h₄⟩⟩

/-- **No equivalent dispatchable network has fewer entries** ([MuscettolaMorrisTsamardinos1998],
Section 5, p. 449). -/
theorem ncard_removeDominated_le [Nontrivial G] (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hE : IsDispatchable E) (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    {e : V × V | removeDominated D' e.1 e.2 ≠ ⊤}.ncard ≤ {e : V × V | E e.1 e.2 ≠ ⊤}.ncard :=
  Set.ncard_le_ncard (fun _ he => (eq_removeDominated_of_isDispatchable hks h hE hs he).trans_ne he)
    (Set.toFinite _)

end Results

/-! ### Fixed distances -/

section FixedDefinitions

variable [AddCommMonoid G]

/-- In a closed matrix, `i` and `j` are at a fixed distance from each other. For `i = j` this says
that the diagonal entry is `0`, which closing does not ensure. -/
@[expose] def AtFixedDistance (D : V → V → WithTop G) (i j : V) : Prop := D i j + D j i = 0

/-- No time-point at a fixed distance from `i` comes before it. -/
@[expose] def IsEarliest (D : V → V → WithTop G) (i : V) : Prop :=
  ∀ j, AtFixedDistance D i j → 0 ≤ D i j

/-- `i` and `j` are at a fixed distance, and no time-point at a fixed distance from them comes
strictly between them. -/
@[expose] def IsAdjacent (D : V → V → WithTop G) (i j : V) : Prop :=
  i ≠ j ∧ AtFixedDistance D i j ∧ ∀ k, AtFixedDistance D i k →
    ¬ (D i k < 0 ∧ D k j < 0) ∧ ¬ (D j k < 0 ∧ D k i < 0)

omit [LinearOrder G] in
instance [DecidableEq G] (D : V → V → WithTop G) (i j : V) : Decidable (AtFixedDistance D i j) :=
  inferInstanceAs (Decidable (D i j + D j i = 0))

instance [Fintype V] (D : V → V → WithTop G) (i : V) : Decidable (IsEarliest D i) :=
  inferInstanceAs (Decidable (∀ j, AtFixedDistance D i j → 0 ≤ D i j))

instance [Fintype V] [DecidableEq V] (D : V → V → WithTop G) (i j : V) :
    Decidable (IsAdjacent D i j) :=
  inferInstanceAs (Decidable (i ≠ j ∧ AtFixedDistance D i j ∧ ∀ k, AtFixedDistance D i k →
    ¬ (D i k < 0 ∧ D k j < 0) ∧ ¬ (D j k < 0 ∧ D k i < 0)))

/-- Keep only the entries between time-points that are the earliest of their component. -/
@[expose] def contractFixed [Fintype V] (D : V → V → WithTop G) : V → V → WithTop G :=
  fun i j => if IsEarliest D i ∧ IsEarliest D j then D i j else ⊤

/-- Join the time-points at fixed distances in a two-way chain, in the order of their times, and
keep the entries between the earliest ones that are not dominated. -/
@[expose] def minimalForm [Fintype V] [DecidableEq V] (D : V → V → WithTop G) :
    V → V → WithTop G :=
  fun i j => if IsAdjacent D i j then D i j else removeDominated (contractFixed D) i j

end FixedDefinitions

section FixedLemmas

variable [AddCommMonoid G] [IsOrderedCancelAddMonoid G] {D : V → V → WithTop G} {i j k l : V}

omit [LinearOrder G] [IsOrderedCancelAddMonoid G] in
private theorem AtFixedDistance.symm (h : AtFixedDistance D i j) : AtFixedDistance D j i :=
  (add_comm _ _).trans h

omit [LinearOrder G] [IsOrderedCancelAddMonoid G] in
private theorem AtFixedDistance.ne_top (h : AtFixedDistance D i j) : D i j ≠ ⊤ :=
  (WithTop.add_ne_top.mp (h.trans_ne WithTop.zero_ne_top)).1

private theorem AtFixedDistance.of_le (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : D i j + D j i ≤ 0) : AtFixedDistance D i j :=
  le_antisymm h ((zero_le_diag tri i).trans (tri i i j))

/-- A time-point at a fixed distance from `i` is on a shortest path out of `i`. -/
private theorem AtFixedDistance.add_eq (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : AtFixedDistance D i j) (k : V) : D i j + D j k = D i k := by
  refine le_antisymm ?_ (tri i k j)
  calc D i j + D j k ≤ D i j + (D j i + D i k) := by gcongr; exact tri j k i
    _ = D i k := by rw [← add_assoc, h, zero_add]

/-- A time-point at a fixed distance from `j` is on a shortest path into `j`. -/
private theorem AtFixedDistance.add_eq' (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : AtFixedDistance D i j) (k : V) : D k i + D i j = D k j := by
  refine le_antisymm ?_ (tri k j i)
  calc D k i + D i j ≤ (D k j + D j i) + D i j := by gcongr; exact tri k i j
    _ = D k j := by rw [add_assoc, h.symm, add_zero]

private theorem AtFixedDistance.trans (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : AtFixedDistance D i j) (h' : AtFixedDistance D j k) : AtFixedDistance D i k :=
  .of_le tri <| le_of_eq <| by
    rw [← h.add_eq tri k, add_assoc, h'.add_eq tri i, h]

/-- What lies on a shortest path between `i` and `j` is at a fixed distance as well. -/
private theorem AtFixedDistance.of_between (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : AtFixedDistance D i j) (hk : D i k + D k j = D i j) : AtFixedDistance D i k :=
  .of_le tri <| calc
    D i k + D k i ≤ D i k + (D k j + D j i) := by gcongr; exact tri k i j
    _ = 0 := by rw [← add_assoc, hk, h]

omit [IsOrderedCancelAddMonoid G] in
private theorem AtFixedDistance.nonneg_of_neg [IsOrderedAddMonoid G]
    (h : AtFixedDistance D i j) (h0 : D i j < 0) :
    0 ≤ D j i := by
  by_contra! h1
  exact absurd h ((add_le_of_nonpos_right h1.le).trans_lt h0).ne

private theorem AtFixedDistance.neg_of_nonneg (hz : ∀ i j, i ≠ j → D i j = 0 → D j i ≠ 0)
    (h : AtFixedDistance D i j) (hij : i ≠ j) (h0 : 0 ≤ D i j) : D j i < 0 := by
  have h1 : D j i ≤ 0 := (le_add_of_nonneg_left h0).trans_eq h
  refine h1.lt_of_ne fun h2 => hz j i hij.symm h2 ?_
  rw [AtFixedDistance, h2, add_zero] at h
  exact h

private theorem IsAdjacent.symm (h : IsAdjacent D i j) (tri : ∀ i j k, D i j ≤ D i k + D k j) :
    IsAdjacent D j i :=
  ⟨h.1.symm, h.2.1.symm, fun k hk => (h.2.2 k (h.2.1.trans tri hk)).symm⟩

/-- Two time-points next to `i` on the same side are equal. -/
private theorem IsAdjacent.unique (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hz : ∀ i j, i ≠ j → D i j = 0 → D j i ≠ 0) (h : IsAdjacent D i j) (h' : IsAdjacent D i k)
    (hj : D i j < 0) (hk : D i k < 0) : j = k := by
  by_contra hjk
  have hf := h.2.1.symm.trans tri h'.2.1
  rcases lt_or_ge (D j k) 0 with h0 | h0
  · exact (h'.2.2 j h.2.1).1 ⟨hj, h0⟩
  · exact (h.2.2 k h'.2.1).1 ⟨hk, hf.neg_of_nonneg hz hjk h0⟩

private theorem exists_isEarliest [Finite V] (tri : ∀ i j k, D i j ≤ D i k + D k j) (i : V) :
    ∃ l, IsEarliest D l ∧ (i = l ∨ AtFixedDistance D i l ∧ D i l < 0) := by
  have htrans : ∀ {a b c}, AtFixedDistance D a b ∧ D a b < 0 → AtFixedDistance D b c ∧ D b c < 0 →
      AtFixedDistance D a c ∧ D a c < 0 := fun h h' =>
    ⟨h.1.trans tri h'.1, (h.1.add_eq tri _).symm.trans_lt
      ((add_le_of_nonpos_right h'.2.le).trans_lt h.2)⟩
  have wf : WellFounded fun b a => AtFixedDistance D a b ∧ D a b < 0 :=
    @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ h h' => htrans h' h⟩
      ⟨fun a h => absurd h.2 (not_lt.mpr (zero_le_diag tri a))⟩
  induction i using wf.induction with
  | _ i ih =>
    by_cases hi : IsEarliest D i
    · exact ⟨i, hi, .inl rfl⟩
    · simp only [IsEarliest, not_forall, not_le] at hi
      obtain ⟨j, hj, h0⟩ := hi
      obtain ⟨l, hl, rfl | h⟩ := ih j ⟨hj, h0⟩
      · exact ⟨j, hl, .inr ⟨hj, h0⟩⟩
      · exact ⟨l, hl, .inr (htrans ⟨hj, h0⟩ h)⟩

private theorem not_atFixedDistance (hz : ∀ i j, i ≠ j → D i j = 0 → D j i ≠ 0)
    (hi : IsEarliest D i) (hj : IsEarliest D j) (hij : i ≠ j) : ¬ AtFixedDistance D i j :=
  fun h => absurd (h.neg_of_nonneg hz hij (hi j h)) (not_lt.mpr (hj i h.symm))

/-- `i` and `j` are in the same component: equal, or at a fixed distance. -/
private def SameComponent (D : V → V → WithTop G) (i j : V) : Prop :=
  i = j ∨ AtFixedDistance D i j

omit [LinearOrder G] [IsOrderedCancelAddMonoid G] in
private theorem SameComponent.symm (h : SameComponent D i j) : SameComponent D j i :=
  h.imp Eq.symm AtFixedDistance.symm

private theorem SameComponent.trans (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : SameComponent D i j) (h' : SameComponent D j k) : SameComponent D i k := by
  rcases h with rfl | h
  · exact h'
  · rcases h' with rfl | h'
    · exact .inr h
    · exact .inr (h.trans tri h')

private theorem SameComponent.eq_of_isEarliest (hz : ∀ i j, i ≠ j → D i j = 0 → D j i ≠ 0)
    (h : SameComponent D i j) (hi : IsEarliest D i) (hj : IsEarliest D j) : i = j :=
  by_contra fun hij => not_atFixedDistance hz hi hj hij (h.resolve_left hij)

variable [Fintype V]

omit [IsOrderedCancelAddMonoid G] in
private theorem contractFixed_of_isEarliest (hi : IsEarliest D i) (hj : IsEarliest D j) :
    contractFixed D i j = D i j := ite_eq_left ⟨hi, hj⟩

variable [DecidableEq V]

omit [IsOrderedCancelAddMonoid G] in
private theorem le_minimalForm (i j : V) : D i j ≤ minimalForm D i j := by
  unfold minimalForm
  split_ifs
  · rfl
  · refine le_trans ?_ (le_removeDominated i j)
    unfold contractFixed
    split_ifs <;> simp

omit [IsOrderedCancelAddMonoid G] in
/-- Without fixed distances, the minimal form is the matrix without its dominated entries. -/
theorem minimalForm_eq_removeDominated [IsOrderedAddMonoid G]
    (hr : ∀ i j, i ≠ j → ¬ AtFixedDistance D i j) : minimalForm D = removeDominated D := by
  have earliest : ∀ i, IsEarliest D i := fun i j h => by
    by_cases hij : i = j
    · subst hij
      exact le_of_not_gt fun h0 => absurd h0 (not_lt.mpr (h.nonneg_of_neg h0))
    · exact absurd h (hr i j hij)
  have hc : contractFixed D = D :=
    funext₂ fun i j => contractFixed_of_isEarliest (earliest i) (earliest j)
  funext i j
  rw [minimalForm, hc, ite_eq_right fun h => hr i j h.1 h.2.1]

/-- A vee-path can be extended to a later time-point at a fixed distance, at either end. -/
private theorem hasVeePath_extend (tri : ∀ i j k, D i j ≤ D i k + D k j) (i l : V)
    (h : AtFixedDistance D i l) (h0 : D i l < 0) :
    (∀ y, HasVeePath (minimalForm D) D l y → HasVeePath (minimalForm D) D i y) ∧
      ∀ x, HasVeePath (minimalForm D) D x l → HasVeePath (minimalForm D) D x i := by
  have hil : i ≠ l := by
    rintro rfl
    exact absurd h0 (not_lt.mpr (zero_le_diag tri i))
  by_cases ha : IsAdjacent D i l
  · have h₁ : minimalForm D i l = D i l := ite_eq_left ha
    have h₂ : minimalForm D l i = D l i := ite_eq_left (ha.symm tri)
    exact ⟨fun y hy => .cons (h₁ ▸ h0) hy (h₁ ▸ h.add_eq tri y),
      fun x hx => .concat (h₂ ▸ h.symm.ne_top) (h₂ ▸ h.nonneg_of_neg h0) hx
        (h₂ ▸ h.symm.add_eq' tri x)⟩
  · obtain ⟨k, hk, hik, hkl⟩ : ∃ k, AtFixedDistance D i k ∧ D i k < 0 ∧ D k l < 0 := by
      by_contra! hc
      refine ha ⟨hil, h, fun k hk => ⟨fun h' => absurd h'.2 (not_lt.mpr (hc k hk h'.1)),
        fun h' => ?_⟩⟩
      have := h.symm.trans tri hk
      refine absurd ((this.add_eq tri i).symm.trans_lt
        ((add_le_of_nonpos_right h'.2.le).trans_lt h'.1)) (not_lt.mpr (h.nonneg_of_neg h0))
    have hkl' := hk.symm.trans tri h
    have hlt₁ : {m | AtFixedDistance D i m ∧ D i m < 0 ∧ D m k < 0}.ncard <
        {m | AtFixedDistance D i m ∧ D i m < 0 ∧ D m l < 0}.ncard :=
      Set.ncard_lt_ncard ⟨fun m hm => ⟨hm.1, hm.2.1,
        ((hm.1.symm.trans tri hk).add_eq tri l).symm.trans_lt
          ((add_le_of_nonpos_right hkl.le).trans_lt hm.2.2)⟩,
        fun hs => absurd (hs (show k ∈ _ from ⟨hk, hik, hkl⟩)).2.2
          (not_lt.mpr (zero_le_diag tri k))⟩
    have hlt₂ : {m | AtFixedDistance D k m ∧ D k m < 0 ∧ D m l < 0}.ncard <
        {m | AtFixedDistance D i m ∧ D i m < 0 ∧ D m l < 0}.ncard :=
      Set.ncard_lt_ncard ⟨fun m hm => ⟨hk.trans tri hm.1, (hk.add_eq tri m).symm.trans_lt
        ((add_le_of_nonpos_right hm.2.1.le).trans_lt hik), hm.2.2⟩,
        fun hs => absurd (hs (show k ∈ _ from ⟨hk, hik, hkl⟩)).2.1
          (not_lt.mpr (zero_le_diag tri k))⟩
    have h₁ := hasVeePath_extend tri i k hk hik
    have h₂ := hasVeePath_extend tri k l hkl' hkl
    exact ⟨fun y hy => h₁.1 y (h₂.1 y hy), fun x hx => h₁.2 x (h₂.2 x hx)⟩
termination_by {m | AtFixedDistance D i m ∧ D i m < 0 ∧ D m l < 0}.ncard

private theorem hasVeePath_minimalForm (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hz : ∀ i j, i ≠ j → D i j = 0 → D j i ≠ 0) (i j : V) (hij : i ≠ j) (htop : D i j ≠ ⊤) :
    HasVeePath (minimalForm D) D i j := by
  by_cases h : AtFixedDistance D i j
  · have self : ∀ {a b}, AtFixedDistance D a b → HasVeePath (minimalForm D) D a a := fun h =>
      ⟨[], [], rfl, by simp, by simp,
        by simpa using le_antisymm (zero_le_diag tri _) ((tri _ _ _).trans_eq h)⟩
    rcases lt_or_ge (D i j) 0 with h0 | h0
    · exact (hasVeePath_extend tri i j h h0).1 j (self h.symm)
    · exact (hasVeePath_extend tri j i h.symm (h.neg_of_nonneg hz hij h0)).2 i (self h)
  obtain ⟨a, ha, hia⟩ := exists_isEarliest tri i
  obtain ⟨b, hb, hjb⟩ := exists_isEarliest tri j
  have hab : a ≠ b := by
    rintro rfl
    have : SameComponent D i j :=
      .trans tri (hia.imp_right And.left) (.symm (hjb.imp_right And.left))
    exact this.elim hij h
  have key : D a b ≠ ⊤ := by
    have h₁ : D a j ≠ ⊤ := by
      rcases hia with rfl | hia
      · exact htop
      · exact (hia.1.symm.add_eq tri j).symm ▸ WithTop.add_ne_top.mpr ⟨hia.1.symm.ne_top, htop⟩
    rcases hjb with rfl | hjb
    · exact h₁
    · exact (hjb.1.add_eq' tri a).symm ▸ WithTop.add_ne_top.mpr ⟨h₁, hjb.1.ne_top⟩
  have hC := contractFixed_of_isEarliest ha hb
  have hv : HasVeePath (minimalForm D) D a b := by
    have := hasVeePath (D := contractFixed D) (E := minimalForm D) ?_ ?_ ?_ a b hab (hC ▸ key)
    · simpa only [HasVeePath, hC] using this
    · intro i j k
      unfold contractFixed
      split_ifs <;> simp_all
    · intro i j hij
      unfold contractFixed
      split_ifs with h₁ h₂ h₂
      · exact ((zero_le_diag tri i).trans (tri i i j)).lt_of_ne
          (Ne.symm (not_atFixedDistance hz h₁.1 h₁.2 hij))
      all_goals simp_all
    · intro i j hij htop hd
      have : IsEarliest D i ∧ IsEarliest D j := by
        by_contra hc
        exact htop (ite_eq_right hc)
      unfold minimalForm
      split_ifs
      · exact (contractFixed_of_isEarliest this.1 this.2).symm
      · exact keep_removeDominated hij htop hd
  have hv' : HasVeePath (minimalForm D) D i b := by
    rcases hia with rfl | hia
    · exact hv
    · exact (hasVeePath_extend tri i a hia.1 hia.2).1 b hv
  rcases hjb with rfl | hjb
  · exact hv'
  · exact (hasVeePath_extend tri j b hjb.1 hjb.2).2 i hv'

/-- **The minimal form keeps the schedules**, if no two time-points are forced to be
simultaneous. -/
theorem isFeasiblePotential_minimalForm_iff {D' : V → V → WithTop G} {ks : List V}
    (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hz : ∀ i j, i ≠ j → D' i j = 0 → D' j i ≠ 0) {s : V → G} :
    (distanceGraph (minimalForm D')).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s :=
  isFeasiblePotential_iff_of_hasVeePath hks h le_minimalForm
    (hasVeePath_minimalForm (fun i j k => le_add_of_close_eq_inr h (hks k) i j) hz)

end FixedLemmas

section FixedResults

variable [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype V] [DecidableEq V]
  {D D' E : V → V → WithTop G} {ks : List V}

/-- **The minimal form is dispatchable**, if no two time-points are forced to be simultaneous (after
[TsamardinosMuscettolaMorris1998], Figure 3 and Theorem 8). -/
theorem isDispatchable_minimalForm (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hz : ∀ i j, i ≠ j → D' i j = 0 → D' j i ≠ 0) : IsDispatchable (minimalForm D') :=
  isDispatchable_of_hasVeePath hks h le_minimalForm
    (hasVeePath_minimalForm (fun i j k => le_add_of_close_eq_inr h (hks k) i j) hz)

omit [Fintype V] [DecidableEq V] in
/-- Going through `l` instead of `k` costs the same if they are at a fixed distance. -/
private theorem between_congr (tri : ∀ i j k, D i j ≤ D i k + D k j) {k l : V}
    (h : AtFixedDistance D k l) (i j : V) : D i l + D l j = D i k + D k j := by
  rw [← h.add_eq' tri i, add_assoc, h.add_eq tri j]

/-- The entry of an equivalent dispatchable network that is charged for `e`: inside the component
for an entry of the chain, and between the two components otherwise. -/
private def Charged (D : V → V → WithTop G) (e f : V × V) : Prop :=
  (IsAdjacent D e.1 e.2 ∧ D e.1 e.2 < 0 ∧ f.1 = e.1 ∧ AtFixedDistance D f.1 f.2 ∧ D f.1 f.2 < 0) ∨
  (IsAdjacent D e.1 e.2 ∧ 0 ≤ D e.1 e.2 ∧ f.2 = e.2 ∧ AtFixedDistance D f.1 f.2 ∧
    0 ≤ D f.1 f.2) ∨
  (e.1 ≠ e.2 ∧ IsEarliest D e.1 ∧ IsEarliest D e.2 ∧
    SameComponent D e.1 f.1 ∧ SameComponent D e.2 f.2)

omit [Fintype V] [DecidableEq V] in
private theorem Charged.unique (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hz : ∀ i j, i ≠ j → D i j = 0 → D j i ≠ 0) {e e' f : V × V} (h : Charged D e f)
    (h' : Charged D e' f) : e = e' := by
  have not_fixed : ∀ {e : V × V}, e.1 ≠ e.2 → IsEarliest D e.1 → IsEarliest D e.2 →
      SameComponent D e.1 f.1 → SameComponent D e.2 f.2 → ¬ AtFixedDistance D f.1 f.2 :=
    fun hne h₁ h₂ h₃ h₄ hf =>
      hne (((h₃.trans tri (.inr hf)).trans tri h₄.symm).eq_of_isEarliest hz h₁ h₂)
  obtain ⟨i, j⟩ := e
  obtain ⟨i', j'⟩ := e'
  rcases h with ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩ <;>
    rcases h' with ⟨k₁, k₂, k₃, k₄, k₅⟩ | ⟨k₁, k₂, k₃, k₄, k₅⟩ | ⟨k₁, k₂, k₃, k₄, k₅⟩
  · obtain rfl : i = i' := h₃.symm.trans k₃
    exact congrArg _ (h₁.unique tri hz k₁ h₂ k₂)
  · exact absurd h₅ (not_lt.mpr k₅)
  · exact absurd h₄ (not_fixed k₁ k₂ k₃ k₄ k₅)
  · exact absurd k₅ (not_lt.mpr h₅)
  · obtain rfl : j = j' := h₃.symm.trans k₃
    exact congrArg (·, j) ((h₁.symm tri).unique tri hz (k₁.symm tri)
      (h₁.2.1.neg_of_nonneg hz h₁.1 h₂) (k₁.2.1.neg_of_nonneg hz k₁.1 k₂))
  · exact absurd h₄ (not_fixed k₁ k₂ k₃ k₄ k₅)
  · exact absurd k₄ (not_fixed h₁ h₂ h₃ h₄ h₅)
  · exact absurd k₄ (not_fixed h₁ h₂ h₃ h₄ h₅)
  · exact Prod.ext ((h₄.trans tri k₄.symm).eq_of_isEarliest hz h₂ k₂)
      ((h₅.trans tri k₅.symm).eq_of_isEarliest hz h₃ k₃)

private theorem exists_charged [Nontrivial G] (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hz : ∀ i j, i ≠ j → D' i j = 0 → D' j i ≠ 0) (hE : IsDispatchable E)
    (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) {i j : V}
    (hij : minimalForm D' i j ≠ ⊤) : ∃ f : V × V, E f.1 f.2 ≠ ⊤ ∧ Charged D' (i, j) f := by
  have tri : ∀ i j k, D' i j ≤ D' i k + D' k j := fun i j k => le_add_of_close_eq_inr h (hks k) i j
  by_cases ha : IsAdjacent D' i j
  · have hf := ha.2.1
    obtain ⟨hneg, hnn⟩ := eq_or_exists hks h hE hs ha.1 hf.ne_top
    rcases lt_or_ge (D' i j) 0 with h0 | h0
    · rcases hneg h0 with he | ⟨k, -, -, hk, hb, hk0⟩
      · exact ⟨(i, j), he ▸ hf.ne_top, .inl ⟨ha, h0, rfl, hf, h0⟩⟩
      · exact ⟨(i, k), hk, .inl ⟨ha, h0, rfl, hf.of_between tri hb, hk0⟩⟩
    · rcases hnn h0 with he | ⟨k, -, -, hk, hb, hk0⟩
      · exact ⟨(i, j), he ▸ hf.ne_top, .inr (.inl ⟨ha, h0, rfl, hf, h0⟩)⟩
      · exact ⟨(k, j), hk, .inr (.inl ⟨ha, h0, rfl,
          (hf.of_between tri hb).symm.trans tri hf, hk0⟩)⟩
  rw [minimalForm, ite_eq_right ha] at hij
  have hc : ¬ (i = j ∨ IsDominated (contractFixed D') i j) :=
    fun hc => hij (by simp [removeDominated, hc])
  rw [removeDominated, ite_eq_right hc] at hij
  obtain ⟨hne, hd⟩ := not_or.mp hc
  obtain ⟨hi, hj⟩ : IsEarliest D' i ∧ IsEarliest D' j := by
    by_contra hc
    exact hij (ite_eq_right hc)
  rw [contractFixed_of_isEarliest hi hj] at hij
  obtain ⟨hneg, hnn⟩ := eq_or_exists hks h hE hs hne hij
  -- the earliest time-point of another component would dominate the entry
  have other : ∀ k, D' i k + D' k j = D' i j → ¬ SameComponent D' i k →
      ¬ SameComponent D' j k →
      ¬ (0 ≤ D' i j ∧ 0 ≤ D' k j ∨ D' i j < 0 ∧ D' i k < 0) := by
    intro k hb hik hjk hsign
    obtain ⟨l, hl, hkl⟩ := exists_isEarliest tri k
    have hkl' : SameComponent D' k l := hkl.imp_right And.left
    have hli : l ≠ i := by
      rintro rfl
      exact hik hkl'.symm
    have hlj : l ≠ j := by
      rintro rfl
      exact hjk hkl'.symm
    refine hd ⟨contractFixed_of_isEarliest hi hj ▸ hij, l, hli, hlj, ?_⟩
    rw [contractFixed_of_isEarliest hi hj, contractFixed_of_isEarliest hi hl,
      contractFixed_of_isEarliest hl hj]
    rcases hkl with rfl | ⟨hkl, h0⟩
    · exact ⟨hb, hsign⟩
    · refine ⟨(between_congr tri hkl i j).trans hb, hsign.imp (And.imp_right fun h1 => ?_)
        (And.imp_right fun h1 => ?_)⟩
      · rw [← hkl.symm.add_eq tri j]
        exact add_nonneg (hkl.nonneg_of_neg h0) h1
      · rw [← hkl.add_eq' tri i]
        exact (add_le_of_nonpos_right h0.le).trans_lt h1
  rcases lt_or_ge (D' i j) 0 with h0 | h0
  · rcases hneg h0 with he | ⟨k, hki, -, hk, hb, hk0⟩
    · exact ⟨(i, j), he ▸ hij, .inr (.inr ⟨hne, hi, hj, .inl rfl, .inl rfl⟩)⟩
    · refine ⟨(i, k), hk, .inr (.inr ⟨hne, hi, hj, .inl rfl, ?_⟩)⟩
      by_contra hjk
      refine other k hb (fun h => h.elim hki.symm fun h => ?_) hjk (.inr ⟨h0, hk0⟩)
      exact absurd hk0 (not_lt.mpr (hi k h))
  · rcases hnn h0 with he | ⟨k, -, hkj, hk, hb, hk0⟩
    · exact ⟨(i, j), he ▸ hij, .inr (.inr ⟨hne, hi, hj, .inl rfl, .inl rfl⟩)⟩
    · refine ⟨(k, j), hk, .inr (.inr ⟨hne, hi, hj, ?_, .inl rfl⟩)⟩
      by_contra hik
      refine other k hb hik (fun h => h.elim hkj.symm fun h => ?_) (.inl ⟨h0, hk0⟩)
      exact absurd (h.symm.neg_of_nonneg hz hkj hk0) (not_lt.mpr (hj k h))

/-- **No equivalent dispatchable network has fewer entries than the minimal form**, if no two
time-points are forced to be simultaneous. -/
theorem ncard_minimalForm_le [Nontrivial G] (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hz : ∀ i j, i ≠ j → D' i j = 0 → D' j i ≠ 0) (hE : IsDispatchable E)
    (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    {e : V × V | minimalForm D' e.1 e.2 ≠ ⊤}.ncard ≤ {e : V × V | E e.1 e.2 ≠ ⊤}.ncard := by
  have tri : ∀ i j k, D' i j ≤ D' i k + D' k j := fun i j k => le_add_of_close_eq_inr h (hks k) i j
  choose! f hf hc using fun (e : V × V) (he : minimalForm D' e.1 e.2 ≠ ⊤) =>
    exists_charged hks h hz hE hs he
  exact Set.ncard_le_ncard_of_injOn f hf
    (fun e he e' he' hee => (hc e he).unique tri hz (hee ▸ hc e' he')) (Set.toFinite _)

end FixedResults

/-! ### Examples -/

/-- `1` comes between `1` and `5` after `0`, and `2` between `1` and `3` after `1`. -/
private def chain : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![⊤, (5 : ℤ), ⊤], ![(-1 : ℤ), ⊤, (3 : ℤ)], ![⊤, (-1 : ℤ), ⊤]]

/-- Its closed matrix. -/
private def chainClosed : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![(4 : ℤ), (5 : ℤ), (8 : ℤ)], ![(-1 : ℤ), (2 : ℤ), (3 : ℤ)], ![(-2 : ℤ), (-1 : ℤ), (2 : ℤ)]]

/-- Closing adds entries between `0` and `2`. Both are dominated because of `1`, and removing them
gives the original network back. -/
private example : close chain [0, 1, 2] = .inr chainClosed ∧
    (∀ i j, i ≠ j → 0 < chainClosed i j + chainClosed j i) ∧
    removeDominated chainClosed = chain :=
  ⟨Sum.getRight?_eq_some_iff.mp (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- A missing entry is not dominated. -/
private example : ¬ IsDominated (fun _ _ => ⊤ : Fin 3 → Fin 3 → WithTop ℤ) 0 1 := by decide

/-- Time-points `1` and `2` are simultaneous, and at most `1` after `0`. -/
private def rigid : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![0, (1 : ℤ), (1 : ℤ)], ![⊤, 0, 0], ![⊤, 0, 0]]

/-- **With a fixed distance, the schedules need not stay the same.** The entries from `0`
are dominated by those between `1` and `2`. Without them, `1` and `2` can come `5` after `0`. This
is the example of [Morris2016], p. 246, with `1` in place of `10`. -/
private example : close rigid [0, 1, 2] = .inr rigid ∧
    (distanceGraph (removeDominated rigid)).IsFeasiblePotential (fun _ => True) ![0, 5, 5] ∧
    ¬ (distanceGraph rigid).IsFeasiblePotential (fun _ => True) ![0, 5, 5] := by
  simp only [isFeasiblePotential_distanceGraph_iff]
  exact ⟨Sum.getRight?_eq_some_iff.mp (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- A closed matrix in which `0` and `1` are at a fixed distance. -/
private def late : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![0, (3 : ℤ), ⊤, ⊤], ![(-3 : ℤ), 0, ⊤, ⊤], ![(-1 : ℤ), (2 : ℤ), (2 : ℤ), ⊤],
    ![(-5 : ℤ), (-2 : ℤ), (3 : ℤ), ⊤]]

/-- What remains of it. -/
private def lateRest : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, (3 : ℤ), ⊤, ⊤], ![(-3 : ℤ), ⊤, ⊤, ⊤], ![(-1 : ℤ), ⊤, ⊤, ⊤], ![⊤, ⊤, (3 : ℤ), ⊤]]

/-- **With a fixed distance, the result need not be dispatchable.** Nothing keeps `3` from being
executed first, but `2` is due at most `3` later and has to wait for `0`, which has no deadline. -/
private example : close late [0, 1, 2, 3] = .inr late ∧ removeDominated late = lateRest ∧
    ¬ IsDispatchable lateRest := by
  refine ⟨Sum.getRight?_eq_some_iff.mp (by decide +kernel), by decide +kernel, fun h => ?_⟩
  obtain ⟨p, q, hw, hp, hq, -⟩ := isDispatchable_iff_hasVeePaths.mp h 3 0
    ⟨[⟨(3, 2), by decide⟩, ⟨(2, 0), by decide⟩], rfl, trivial, rfl, trivial, rfl⟩
  have key : ∀ a : {e : Fin 4 × Fin 4 // lateRest e.1 e.2 ≠ ⊤},
      (a.val.1 = 3 → a.val.2 = 2 ∧ 0 ≤ (distanceGraph lateRest).weight a) ∧
        (a.val.1 = 2 → (distanceGraph lateRest).weight a < 0) := by decide +kernel
  rcases p with _ | ⟨a, p⟩
  · rcases q with _ | ⟨a, _ | ⟨b, q⟩⟩
    · exact absurd hw (by decide)
    · obtain ⟨ha, -, ha'⟩ := hw
      exact absurd (((key a).1 ha).1.symm.trans ha') (by decide)
    · obtain ⟨ha, -, hb, -⟩ := hw
      exact absurd (hq b (by simp)) (not_le.mpr ((key b).2 (hb.trans ((key a).1 ha).1)))
  · exact absurd (hp a (by simp)) (not_lt.mpr ((key a).1 hw.1).2)

/-- Three simultaneous time-points, by constraints around a cycle. -/
private def cycle : Fin 3 → Fin 3 → WithTop ℤ := ![![⊤, 0, ⊤], ![⊤, ⊤, 0], ![0, ⊤, ⊤]]

/-- Three simultaneous time-points, by constraints between `0` and the others. -/
private def star : Fin 3 → Fin 3 → WithTop ℤ := ![![⊤, 0, 0], ![0, ⊤, ⊤], ![0, ⊤, ⊤]]

/-- `D` without its entry at `i`, `j`. -/
private def erase (D : Fin 3 → Fin 3 → WithTop ℤ) (i j : Fin 3) : Fin 3 → Fin 3 → WithTop ℤ :=
  fun x y => if x = i ∧ y = j then ⊤ else D x y

/-- **With fixed distances, networks from which nothing can be removed differ in size.**
Both `cycle` and `star` are dispatchable, with the same schedules, and without any one of their
entries they allow a schedule that is not simultaneous. -/
private example : IsDispatchable cycle ∧ IsDispatchable star ∧
    (∀ s, (distanceGraph cycle).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph star).IsFeasiblePotential (fun _ => True) s) ∧
    ∀ D ∈ [cycle, star], ∀ i j, D i j ≠ ⊤ → ∃ s : Fin 3 → Fin 2,
      (distanceGraph (erase D i j)).IsFeasiblePotential (fun _ => True) (fun k => (s k : ℤ)) ∧
      ¬ (distanceGraph D).IsFeasiblePotential (fun _ => True) (fun k => (s k : ℤ)) := by
  have nonneg : ∀ D ∈ [cycle, star], ∀ i j, 0 ≤ D i j := by decide
  have dispatchable : ∀ D ∈ [cycle, star], IsDispatchable D := fun D hD =>
    isDispatchable_iff_hasVeePaths.mpr <| hasVeePaths_of_merge (rank := fun _ => 0)
      (fun u v h => absurd h (not_lt.mpr (nonneg D hD u v)))
      (fun _ v x _ e _ he _ h => absurd h (not_lt.mpr (by exact_mod_cast he ▸ nonneg D hD v x)))
  refine ⟨dispatchable _ (by simp), dispatchable _ (by simp), fun s => ?_, ?_⟩
  · simp only [isFeasiblePotential_distanceGraph_iff, Fin.forall_fin_succ, cycle, star]
    simp
    omega
  · simp only [isFeasiblePotential_distanceGraph_iff]
    decide

/-- The plan of [TsamardinosMuscettolaMorris1998], Figure 1: tasks from `1` to `3` and from `2` to
`3` take exactly `1` and `2`, and start at most `10` after `0`. -/
private def tasks : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, (10 : ℤ), (10 : ℤ), ⊤], ![0, ⊤, ⊤, (1 : ℤ)], ![0, ⊤, ⊤, (2 : ℤ)],
    ![⊤, (-1 : ℤ), (-2 : ℤ), ⊤]]

/-- Its closed matrix. -/
private def tasksClosed : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![(9 : ℤ), (10 : ℤ), (9 : ℤ), (11 : ℤ)], ![(-1 : ℤ), 0, (-1 : ℤ), (1 : ℤ)],
    ![0, (1 : ℤ), 0, (2 : ℤ)], ![(-2 : ℤ), (-1 : ℤ), (-2 : ℤ), 0]]

/-- The chain `2`, `1`, `3`, and the entries between `0` and `2`. This is Figure 7 of
[MuscettolaMorrisTsamardinos1998]. -/
private def tasksMinimal : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, ⊤, (9 : ℤ), ⊤], ![⊤, ⊤, (-1 : ℤ), (1 : ℤ)], ![0, (1 : ℤ), ⊤, ⊤], ![⊤, (-1 : ℤ), ⊤, ⊤]]

/-- With tasks of fixed duration, six entries are enough instead of eight. No two time-points are
forced to be simultaneous. -/
private example : close tasks [0, 1, 2, 3] = .inr tasksClosed ∧
    (∀ i j, i ≠ j → tasksClosed i j = 0 → tasksClosed j i ≠ 0) ∧
    minimalForm tasksClosed = tasksMinimal :=
  ⟨Sum.getRight?_eq_some_iff.mp (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- **With simultaneous time-points, the minimal form can lose a constraint.** In `rigid`, both `1`
and `2` are earliest, and their entries from `0` dominate each other. -/
private example :
    (distanceGraph (minimalForm rigid)).IsFeasiblePotential (fun _ => True) ![0, 5, 5] ∧
    ¬ (distanceGraph rigid).IsFeasiblePotential (fun _ => True) ![0, 5, 5] := by
  simp only [isFeasiblePotential_distanceGraph_iff]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- **With simultaneous time-points, the minimal form can be too large.** It has six entries for
the closed matrix of `cycle`, which is dispatchable with three. -/
private example : close cycle [0, 1, 2] = .inr (fun _ _ => 0) ∧
    (Finset.univ.filter fun e : Fin 3 × Fin 3 =>
      minimalForm (fun _ _ => (0 : WithTop ℤ)) e.1 e.2 ≠ ⊤).card = 6 ∧
    (Finset.univ.filter fun e : Fin 3 × Fin 3 => cycle e.1 e.2 ≠ ⊤).card = 3 :=
  ⟨Sum.getRight?_eq_some_iff.mp (by decide +kernel), by decide +kernel, by decide +kernel⟩

end Cslib.Algorithms.TemporalNetworks
