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
network has fewer.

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

## Differences from the source

* The source has no condition on fixed distances. [Morris2016] (p. 246) gives a network with a fixed
  distance where its algorithm (Figure 5) removes two entries that do not dominate each other, but
  are dominated by others, and the result is not equivalent. The example `rigid` at the end of this
  file is that network with another weight. In the example `late`, the result of `removeDominated`
  is not dispatchable. With fixed distances two entries can also dominate each other. If no third
  entry dominates them, Figure 5 keeps one of the two, and `removeDominated` neither.
* So tasks of fixed duration are not covered, although Figure 5 can work for them, as it does for
  the source's own example (Figures 1 and 7). A later algorithm of the same authors first contracts
  the time-points at fixed distances, as [Morris2016] reports.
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

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.IsDominated`: the triangle rule.
* `Cslib.Algorithms.TemporalNetworks.removeDominated`: the matrix without its dominated entries.

## Main results

* `Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_removeDominated_iff`: the schedules stay
  the same.
* `Cslib.Algorithms.TemporalNetworks.isDispatchable_removeDominated`: the result is dispatchable.
* `Cslib.Algorithms.TemporalNetworks.eq_removeDominated_of_isDispatchable`: every equivalent
  dispatchable network has all its entries.
* `Cslib.Algorithms.TemporalNetworks.ncard_removeDominated_le`: so none has fewer.

## References

* [Muscettola, Morris and Tsamardinos, *Reformulating Temporal Plans for Efficient
  Execution*][MuscettolaMorrisTsamardinos1998], Theorems 2-4 and Sections 4 and 5.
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

/-- Vee-paths of the remaining entries, by induction on the time-points in between. -/
private theorem hasVeePath (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hr : ∀ i j, i ≠ j → 0 < D i j + D j i) (i j : V) (hij : i ≠ j) (htop : D i j ≠ ⊤) :
    HasVeePath (removeDominated D) D i j := by
  have keep : ∀ {i j}, i ≠ j → ¬ IsDominated D i j → removeDominated D i j = D i j :=
    fun h h' => by simp [removeDominated, h, h']
  by_cases hd : IsDominated D i j
  swap
  · have he := keep hij hd
    let a : {e : V × V // removeDominated D e.1 e.2 ≠ ⊤} := ⟨(i, j), he ▸ htop⟩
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
    have he := keep hk.1.symm (by
      rintro ⟨-, l, h₁, h₂, h₃, h | h⟩
      · exact absurd h.1 (not_le.mpr hk0)
      · exact absurd (hmin l ⟨(between_ssubset_left tri hr htop hk).1 ⟨h₁, h₂, h₃⟩, h.2⟩)
          (not_le.mpr (Set.ncard_lt_ncard (between_ssubset_left tri hr hik ⟨h₁, h₂, h₃⟩))))
    have := Set.ncard_lt_ncard (between_ssubset_right tri hr htop hk)
    exact .cons (he ▸ hk0) (hasVeePath tri hr k j hk.2.1 hkj) (he ▸ hk.2.2)
  · obtain ⟨k, ⟨hk, hk0⟩, hmin⟩ := Set.exists_min_image {k | k ∈ between D i j ∧ 0 ≤ D k j}
      (fun k => (between D k j).ncard) (Set.toFinite _) (by
        obtain ⟨k, h₁, h₂, h₃, h | h⟩ := hd.2
        · exact ⟨k, ⟨h₁, h₂, h₃⟩, h.2⟩
        · exact absurd hnn (not_le.mpr h.1))
    obtain ⟨hik, hkj⟩ := WithTop.add_ne_top.mp (hk.2.2 ▸ htop)
    have he := keep hk.2.1 (by
      rintro ⟨-, l, h₁, h₂, h₃, h | h⟩
      · exact absurd (hmin l ⟨(between_ssubset_right tri hr htop hk).1 ⟨h₁, h₂, h₃⟩, h.2⟩)
          (not_le.mpr (Set.ncard_lt_ncard (between_ssubset_right tri hr hkj ⟨h₁, h₂, h₃⟩)))
      · exact absurd hk0 (not_le.mpr h.1))
    have := Set.ncard_lt_ncard (between_ssubset_left tri hr htop hk)
    exact .concat (he ▸ hkj) (he ▸ hk0) (hasVeePath tri hr i k hk.1.symm hik) (he ▸ hk.2.2)
termination_by (between D i j).ncard

omit [IsOrderedCancelAddMonoid G] in
private theorem le_removeDominated (i j : V) : D i j ≤ removeDominated D i j := by
  unfold removeDominated
  split_ifs <;> simp

/-- **Removing the dominated entries keeps the schedules**, if no two time-points are at a fixed
distance from each other. -/
theorem isFeasiblePotential_removeDominated_iff {D' : V → V → WithTop G} {ks : List V}
    (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hr : ∀ i j, i ≠ j → 0 < D' i j + D' j i) {s : V → G} :
    (distanceGraph (removeDominated D')).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  have tri : ∀ i j k, D' i j ≤ D' i k + D' k j := fun i j k => le_add_of_close_eq_inr h (hks k) i j
  rw [← isFeasiblePotential_iff_of_close_eq_inr h]
  refine ⟨fun hs => isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_, fun hs => ?_⟩
  · cases hw : D' i j with
    | top => simp
    | coe w =>
      by_cases hij : i = j
      · rw [← hw, ← hij]
        exact le_add_of_nonneg_right (zero_le_diag tri i)
      · obtain ⟨p, q, hpq, -, -, hpq'⟩ := hasVeePath tri hr i j hij (by simp [hw])
        rw [← hw, ← hpq']
        exact_mod_cast hs.le_add_walkWeight hpq
  · rw [isFeasiblePotential_distanceGraph_iff] at hs ⊢
    exact fun i j => (hs i j).trans (add_le_add_right (le_removeDominated i j) _)

end Enough

section Results

variable [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype V] [DecidableEq V]
  {D D' E : V → V → WithTop G} {ks : List V}

/-- **The closed matrix without its dominated entries is dispatchable**, if no two time-points are
at a fixed distance from each other (after [MuscettolaMorrisTsamardinos1998], Theorems 2 and 4). -/
theorem isDispatchable_removeDominated (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hr : ∀ i j, i ≠ j → 0 < D' i j + D' j i) : IsDispatchable (removeDominated D') := by
  have tri : ∀ i j k, D' i j ≤ D' i k + D' k j := fun i j k => le_add_of_close_eq_inr h (hks k) i j
  have hs := (isFeasiblePotential_removeDominated_iff hks h hr).mpr
    (isFeasiblePotential_schedule hks h)
  rw [isDispatchable_iff_hasVeePaths]
  rintro i j ⟨r, hr'⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨[], [], rfl, by simp, by simp, fun r hr => by simpa using hs.walkWeight_nonneg hr⟩
  have hle : ∀ {r}, (distanceGraph (removeDominated D')).IsWalk (fun _ => True) i j r →
      D' i j ≤ ((distanceGraph (removeDominated D')).walkWeight r : G) := fun hr =>
    le_walkWeight tri (fun i j _ => le_removeDominated i j) hs hr hij
  obtain ⟨p, q, hpq, hp, hq, hw⟩ :=
    hasVeePath tri hr i j hij (ne_top_of_le_ne_top WithTop.coe_ne_top (hle hr'))
  exact ⟨p, q, hpq, hp, hq, fun r hr => by exact_mod_cast hw.trans_le (hle hr)⟩

omit [Fintype V] [DecidableEq V] in
/-- A vee-path of nonnegative weight ends with the entry itself or with one that dominates it. -/
private theorem eq_of_nonneg (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hE : ∀ i j, i ≠ j → D i j ≤ E i j) {s : V → G}
    (hs : (distanceGraph E).IsFeasiblePotential (fun _ => True) s) {i j : V} (hij : i ≠ j)
    (htop : D i j ≠ ⊤) (hd : ¬ IsDominated D i j) (h0 : 0 ≤ D i j) {p}
    (hp : ∀ a ∈ p, (distanceGraph E).weight a < 0) (q)
    (hw : (distanceGraph E).IsWalk (fun _ => True) i j (p ++ q))
    (hq : ∀ a ∈ q, 0 ≤ (distanceGraph E).weight a)
    (hle : ((distanceGraph E).walkWeight (p ++ q) : WithTop G) ≤ D i j) : E i j = D i j := by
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
    change E i a.val.2 = D i a.val.2
    by_cases h₁ : a.val.1 = a.val.2
    · rw [h₁] at hk
      exact ih hk (fun b hb => hq b (by simp [hb]))
        ((le_add_of_nonneg_right (by exact_mod_cast ha)).trans hle)
    have h₂ := hE _ _ h₁
    by_cases h₃ : i = a.val.1
    · subst h₃
      refine le_antisymm ?_ h₂
      rw [← ha']
      exact (le_add_of_nonneg_left (by exact_mod_cast hs.walkWeight_nonneg hk)).trans hle
    · have h₄ := le_walkWeight tri hE hs hk h₃
      have h₅ := tri i a.val.2 a.val.1
      rw [← ha'] at h₂
      refine absurd ⟨htop, a.val.1, Ne.symm h₃, h₁, le_antisymm ((add_le_add h₄ h₂).trans hle) h₅,
        .inl ⟨h0, ?_⟩⟩ hd
      have := WithTop.le_of_add_le_add_left WithTop.coe_ne_top
        (hle.trans (h₅.trans (add_le_add_left h₄ _)))
      exact le_trans (by exact_mod_cast ha) this

omit [Fintype V] [DecidableEq V] in
/-- A vee-path of negative weight starts with the entry itself or with one that dominates it. -/
private theorem eq_of_neg (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (hE : ∀ i j, i ≠ j → D i j ≤ E i j) {s : V → G}
    (hs : (distanceGraph E).IsFeasiblePotential (fun _ => True) s) {i j : V}
    (hd : ¬ IsDominated D i j) (h0 : D i j < 0) {p q}
    (hw : (distanceGraph E).IsWalk (fun _ => True) i j (p ++ q))
    (hp : ∀ a ∈ p, (distanceGraph E).weight a < 0) (hq : ∀ a ∈ q, 0 ≤ (distanceGraph E).weight a)
    (hle : ((distanceGraph E).walkWeight (p ++ q) : WithTop G) ≤ D i j) : E i j = D i j := by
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
  change E a.val.1 j = D a.val.1 j
  by_cases h₃ : a.val.2 = j
  · subst h₃
    refine le_antisymm ?_ h₂
    rw [← ha']
    exact (le_add_of_nonneg_right (by exact_mod_cast hs.walkWeight_nonneg hw)).trans hle
  · rw [← ha'] at h₂
    exact absurd ⟨h0.ne_top, a.val.2, h₁.symm, h₃, le_antisymm
      ((add_le_add h₂ (le_walkWeight tri hE hs hw h₃)).trans hle) (tri _ _ _),
      .inr ⟨h0, h₂.trans_lt (by exact_mod_cast ha)⟩⟩ hd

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
  rcases lt_or_ge (D' i j) 0 with h0 | h0
  · exact eq_of_neg tri hle hπ hd h0 hpq hp hq hw
  · exact eq_of_nonneg tri hle hπ hne hij hd h0 hp q hpq hq hw

/-- **No equivalent dispatchable network has fewer entries** ([MuscettolaMorrisTsamardinos1998],
Section 5, p. 449). -/
theorem ncard_removeDominated_le [Nontrivial G] (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hE : IsDispatchable E) (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    {e : V × V | removeDominated D' e.1 e.2 ≠ ⊤}.ncard ≤ {e : V × V | E e.1 e.2 ≠ ⊤}.ncard :=
  Set.ncard_le_ncard (fun _ he => (eq_removeDominated_of_isDispatchable hks h hE hs he).trans_ne he)
    (Set.toFinite _)

end Results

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

end Cslib.Algorithms.TemporalNetworks
