/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module

-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.Antisymmetrization

/-!
# The smallest graphs with given distances

The *transitive reduction* of a directed graph is a graph with as few arcs as possible and the same
reachability. This file proves the corresponding results for weighted graphs, where the shortest
distances have to stay the same. Reachability is the case of weights that are all `0`. New arcs may
be used.

Let `d` be a matrix of distances. An arc from `i` to `j` is needed directly if no point strictly
between them is on a shortest path (`IsLink`).

* *No closed walks of weight `0` between different points.* A graph has the distances `d` if and
  only if it contains all links with their distances, and no arc shorter than the distance
  (`isShortestDistanceMatrix_iff_of_forall_eq`). So the links alone are the one smallest graph, and
  every other graph with these distances contains it (`isGreatest_linkMatrix`).
* *The general case.* Points at a fixed distance from each other form classes. The fewest arcs are
  one for each point that is not alone in its class, which join each class to a cycle, and one for
  each pair of linked classes (`isLeast_ncard_isShortestDistanceMatrix`). The graphs with the fewest
  arcs are exactly the graphs of this form (`isShortestDistanceMatrix_and_ncard_le_iff`). There can
  be several, since any cycle through a class will do, and any points of linked classes can be
  joined.

For reachability, the first result says that the covering pairs of a finite partial order are the
smallest set that generates it (`isLeast_covBy_reflTransGen_iff_le`). For a finite preorder,
`isLeast_ncard_reflTransGen_iff_le` counts the fewest pairs that generate it, and
`reflTransGen_iff_le_and_ncard_le_iff` describes the sets with the fewest pairs.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.IsLink`: a finite distance without points strictly between.
* `Cslib.Algorithms.ShortestPaths.linkMatrix`: the graph of all links.
* `Cslib.Algorithms.ShortestPaths.fixedSetoid`: the classes of points at fixed distances.
* `Cslib.Algorithms.ShortestPaths.classLinks`: the pairs of linked classes.
* `Cslib.Algorithms.ShortestPaths.IsCyclicExpansion`: a cycle through each class, and one arc for
  each pair of linked classes, with the distances as weights.

## Relation to the sources

* [AhoGareyUllman1972] treats directed graphs without weights. Theorem 1 there is the case without
  cycles. Theorem 2 describes all smallest graphs in the general case, and the proof of Lemma 5
  gives their number of arcs. Paths there have at least one arc, so
  a loop at a point that is alone in its class has to be kept. Here each point reaches itself, and
  loops are never needed. The numbers differ by the number of these loops.
* [Sou2017] treats weighted graphs, as systems of inequalities. Theorem 1 there finds the smallest
  part of a given graph without closed walks of weight `0`, and Theorem 4 describes all smallest
  graphs in the general case. `isGreatest_linkMatrix` also covers graphs with new arcs. In Theorem 4
  the arcs between classes are given by representatives and a reduced graph on the classes. Here
  linked classes are defined by the distances alone. Systems are equivalent there if they have the
  same solutions, which is the version in
  `CslibFrontier.Algorithms.TemporalNetworks.SmallestNetwork`.
* Nothing is said about running times. If arcs can only be removed, then the general case is a
  different problem.

## References

* [A. V. Aho, M. R. Garey and J. D. Ullman, *The Transitive Reduction of a Directed Graph*]
  [AhoGareyUllman1972], Section 2, Theorems 1 and 2 and Lemma 5.
* [K. C. Sou, *Minimum Equivalent Precedence Relation Systems*][Sou2017], Theorems 1 and 4
  (numbers of arXiv:1503.04753v1).
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V G : Type*} [AddCommMonoid G] {B d : V → V → WithTop G} {i j k u v : V}

/-! ### Links -/

/-- The distance from `i` to `j` is finite, they are not at a fixed distance from each other, and
every point on a shortest path between them is at a fixed distance from one of them. -/
structure IsLink (d : V → V → WithTop G) (i j : V) : Prop where
  not_atFixedDistance : ¬ AtFixedDistance d i j
  ne_top : d i j ≠ ⊤
  or_of_eq : ∀ k, d i k + d k j = d i j → AtFixedDistance d k i ∨ AtFixedDistance d k j

open Classical in
/-- The graph of all links, each with its distance as weight. -/
@[expose] noncomputable def linkMatrix (d : V → V → WithTop G) (i j : V) : WithTop G :=
  if IsLink d i j then d i j else ⊤

/-- Some walk from `i` to `j` has the distance as its weight. -/
private def IsTight (B d : V → V → WithTop G) (i j : V) : Prop :=
  ∃ p, (distanceGraph B).IsWalk (fun _ => True) i j p ∧
    ((distanceGraph B).walkWeight p : WithTop G) = d i j

private theorem IsTight.trans (h : IsTight B d i k) (h' : IsTight B d k j)
    (hk : d i k + d k j = d i j) : IsTight B d i j := by
  obtain ⟨p, hp, hpw⟩ := h
  obtain ⟨q, hq, hqw⟩ := h'
  exact ⟨p ++ q, hp.append hq, by rw [ArcGraph.walkWeight_append, WithTop.coe_add, hpw, hqw, hk]⟩

private theorem IsTight.single (h : B i j = d i j) (ht : d i j ≠ ⊤) : IsTight B d i j :=
  ⟨[⟨(i, j), by simpa [h] using ht⟩], ⟨rfl, trivial, rfl⟩, by simp [distanceGraph, h]⟩

variable [LinearOrder G]

private theorem isTight_self (hd : IsDistanceMatrix d) (i : V) : IsTight B d i i :=
  ⟨[], rfl, by simp [hd.self]⟩

private theorem isShortestDistanceMatrix_iff (hd : IsDistanceMatrix d) :
    IsShortestDistanceMatrix B d ↔
      (∀ i j, d i j ≤ B i j) ∧ ∀ i j, d i j ≠ ⊤ → IsTight B d i j := by
  refine ⟨fun h => ⟨h.le, fun i j hij => ?_⟩, fun ⟨hle, h⟩ => ⟨hd, hle, fun i j w hw => ?_⟩⟩
  · obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hij
    obtain ⟨p, hp, hpw⟩ := h.walk i j w hw.symm
    exact ⟨p, hp, by rw [hpw, hw]⟩
  · obtain ⟨p, hp, hpw⟩ := h i j (by simp [hw])
    exact ⟨p, hp, by exact_mod_cast hpw.trans hw⟩

variable [IsOrderedCancelAddMonoid G]

/-- Points at fixed distances from linked points are linked. -/
private theorem IsLink.congr (hd : IsDistanceMatrix d) (h : IsLink d i j)
    (hu : AtFixedDistance d u i) (hv : AtFixedDistance d j v) : IsLink d u v := by
  have e : ∀ k, d u k + d k v = d u i + (d i k + d k j) + d j v := fun k => by
    rw [← hu.add_eq hd.tri k, ← hv.add_eq' hd.tri k]
    simp only [add_assoc]
  have e' : d u v = d u i + d i j + d j v := by rw [hu.add_eq hd.tri, hv.add_eq' hd.tri]
  refine ⟨fun h' => h.not_atFixedDistance ((hu.symm.trans hd.tri h').trans hd.tri hv.symm), ?_,
    fun k hk => ?_⟩
  · rw [e']
    exact WithTop.add_ne_top.mpr ⟨WithTop.add_ne_top.mpr ⟨hu.ne_top, h.ne_top⟩, hv.ne_top⟩
  · rw [e, e'] at hk
    have := WithTop.add_left_cancel hu.ne_top (WithTop.add_right_cancel hv.ne_top hk)
    exact (h.or_of_eq k this).imp (·.trans hd.tri hu.symm) (·.trans hd.tri hv)

/-! ### Which arcs are needed -/

/-- Induction along a walk whose weight is the distance: each arc has its distance as weight, and is
on a shortest path to the end. -/
private theorem IsTight.head_induction (hd : IsDistanceMatrix d) (le : ∀ i j, d i j ≤ B i j)
    {P : V → Prop} (h0 : P j)
    (h1 : ∀ i m, B i m = d i m → d i m + d m j = d i j → P m → P i) (h : IsTight B d i j) :
    P i := by
  obtain ⟨p, hp, hw⟩ := h
  induction p generalizing i with
  | nil => obtain rfl : i = j := hp; exact h0
  | cons a p ih =>
    obtain ⟨ha, _, hp⟩ := hp
    have hc := coe_distanceGraph_weight B a
    have h₁ := (le a.val.1 a.val.2).trans_eq hc.symm
    have h₂ := hd.le_walkWeight le hp
    change a.val.1 = i at ha
    change d a.val.2 j ≤ _ at h₂
    rw [ha] at h₁ hc
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add] at hw
    have heq : d i a.val.2 + d a.val.2 j = d i j :=
      le_antisymm ((add_le_add h₁ h₂).trans_eq hw) (hd.tri _ _ _)
    have hs := heq.trans hw.symm
    have t := WithTop.add_ne_top.mp (hs.trans_ne (by simp))
    have e₂ : ((distanceGraph B).walkWeight p : WithTop G) = d a.val.2 j :=
      le_antisymm (WithTop.le_of_add_le_add_left t.1
        ((add_le_add_left h₁ _).trans_eq hs.symm)) h₂
    have e₁ : B i a.val.2 = d i a.val.2 := by
      rw [← hc]
      exact le_antisymm (WithTop.le_of_add_le_add_right t.2
        ((add_le_add_right h₂ _).trans_eq hs.symm)) h₁
    exact h1 i _ e₁ heq (ih hp e₂)

/-- Between linked classes there is an arc. -/
private theorem IsLink.exists_arc (hd : IsDistanceMatrix d) (le : ∀ i j, d i j ≤ B i j)
    (h : IsLink d i j) (ht : IsTight B d i j) :
    ∃ u v, AtFixedDistance d u i ∧ AtFixedDistance d j v ∧ B u v = d u v := by
  refine ht.head_induction (P := fun x => AtFixedDistance d x i → _) hd le
    (fun hj => absurd hj.symm h.not_atFixedDistance) (fun x m hB hm ih hxi => ?_)
    (hd.atFixedDistance_self i)
  rcases (h.congr hd hxi (hd.atFixedDistance_self j)).or_of_eq m hm with hf | hf
  · exact ih (hf.trans hd.tri hxi)
  · exact ⟨x, m, hxi, hf.symm, hB⟩

/-- A point that is not alone in its class has an arc within it. -/
private theorem exists_arc_of_atFixedDistance (hd : IsDistanceMatrix d)
    (le : ∀ i j, d i j ≤ B i j) (h : AtFixedDistance d i j) (hij : i ≠ j) (ht : IsTight B d i j) :
    ∃ m ≠ i, AtFixedDistance d i m ∧ B i m = d i m := by
  refine ht.head_induction (P := fun x => x = i → _) hd le (fun hj => absurd hj.symm hij)
    (fun x m hB hm ih hxi => ?_) rfl
  subst hxi
  by_cases hmx : m = x
  · exact ih hmx
  · exact ⟨m, hmx, h.of_between hd.tri hm, hB⟩

/-! ### Which arcs are enough -/

private theorem ncard_lt (hd : IsDistanceMatrix d) [Finite V] (ht : d i j ≠ ⊤)
    (h : d i k + d k j = d i j) (hj : ¬ AtFixedDistance d k j) :
    {m | d i m + d m k = d i k}.ncard < {m | d i m + d m j = d i j}.ncard := by
  refine Set.ncard_lt_ncard ⟨fun m (hm : _ = _) => le_antisymm ?_ (hd.tri i j m), fun hs => hj ?_⟩
    (Set.toFinite _)
  · rw [← h, ← hm, add_assoc]
    exact add_le_add_right (hd.tri m j k) _
  · have : d i j + d j k = d i k := hs (show d i j + d j j = d i j by simp [hd.self])
    rw [← this, add_assoc] at h
    exact AtFixedDistance.symm (WithTop.add_left_cancel ht (by simpa using h))

/-- Walks within the classes, and an arc between linked ones, are enough. -/
private theorem isTight_of_ne_top [Finite V] (hd : IsDistanceMatrix d)
    (h₁ : ∀ i j, AtFixedDistance d i j → IsTight B d i j)
    (h₂ : ∀ i j, IsLink d i j →
      ∃ u v, AtFixedDistance d u i ∧ AtFixedDistance d j v ∧ B u v = d u v)
    (hij : d i j ≠ ⊤) : IsTight B d i j := by
  induction hn : {m | d i m + d m j = d i j}.ncard using Nat.strong_induction_on
    generalizing i j with
  | _ n ih =>
    subst hn
    by_cases hf : AtFixedDistance d i j
    · exact h₁ i j hf
    by_cases hl : IsLink d i j
    · obtain ⟨u, v, hu, hv, hB⟩ := h₂ i j hl
      exact (h₁ i u hu.symm).trans ((IsTight.single hB (hl.congr hd hu hv).ne_top).trans
        (h₁ v j hv.symm) (hv.symm.add_eq' hd.tri u)) (hu.symm.add_eq hd.tri j)
    · obtain ⟨k, hk, hki, hkj⟩ :
          ∃ k, d i k + d k j = d i j ∧ ¬ AtFixedDistance d k i ∧ ¬ AtFixedDistance d k j := by
        by_contra! hn
        exact hl ⟨hf, hij, fun k hk => by by_contra! h; exact h.2 (hn k hk h.1)⟩
      have t := WithTop.add_ne_top.mp (hk.trans_ne hij)
      have s := ncard_lt hd.flip hij ((add_comm _ _).trans hk) fun h => hki h.symm
      simp only [add_comm (d _ j)] at s
      exact (ih _ (ncard_lt hd hij hk hkj) t.1 rfl).trans (ih _ s t.2 rfl) hk

/-! ### Without closed walks of weight zero -/

/-- **Without closed walks of weight `0` between different points, the links are what is needed**
(compare [AhoGareyUllman1972], Theorem 1, and [Sou2017], Theorem 1): a graph has the distances `d`
if and only if no arc is shorter than the distance, and all links are arcs with their distance as
weight. -/
theorem isShortestDistanceMatrix_iff_of_forall_eq [Finite V] (hd : IsDistanceMatrix d)
    (h0 : ∀ i j, AtFixedDistance d i j → i = j) :
    IsShortestDistanceMatrix B d ↔
      (∀ i j, d i j ≤ B i j) ∧ ∀ i j, IsLink d i j → B i j = d i j := by
  rw [isShortestDistanceMatrix_iff hd]
  refine and_congr_right fun hle => ⟨fun h i j hl => ?_, fun h i j =>
    isTight_of_ne_top hd (fun i j h => h0 i j h ▸ isTight_self hd i) fun i j hl =>
      ⟨i, j, hd.atFixedDistance_self i, hd.atFixedDistance_self j, h i j hl⟩⟩
  obtain ⟨u, v, hu, hv, hB⟩ := hl.exists_arc hd hle (h i j hl.ne_top)
  rwa [h0 _ _ hu, ← h0 _ _ hv] at hB

/-- **The smallest graph is unique without closed walks of weight `0` between different points.**
The graph of all links has the distances `d`, and its entries are the greatest: every graph with
these distances has all of its arcs, with the same weights. -/
theorem isGreatest_linkMatrix [Finite V] (hd : IsDistanceMatrix d)
    (h0 : ∀ i j, AtFixedDistance d i j → i = j) :
    IsGreatest {B | IsShortestDistanceMatrix B d} (linkMatrix d) := by
  refine ⟨(isShortestDistanceMatrix_iff_of_forall_eq hd h0).mpr
    ⟨fun i j => ?_, fun i j h => ite_eq_left h⟩, fun B hB i j => ?_⟩
  · unfold linkMatrix
    split_ifs
    exacts [le_rfl, le_top]
  · unfold linkMatrix
    split_ifs with h
    exacts [(((isShortestDistanceMatrix_iff_of_forall_eq hd h0).mp hB).2 i j h).le, le_top]

/-! ### The general case -/

/-- The classes of points at fixed distances from each other. -/
@[expose] def fixedSetoid (hd : IsDistanceMatrix d) : Setoid V :=
  ⟨AtFixedDistance d, hd.atFixedDistance_self, .symm, .trans hd.tri⟩

/-- The pairs of classes with linked points. -/
@[expose] def classLinks (hd : IsDistanceMatrix d) :
    Set (Quotient (fixedSetoid hd) × Quotient (fixedSetoid hd)) :=
  {e | ∃ i j, IsLink d i j ∧ e = (Quotient.mk _ i, Quotient.mk _ j)}

/-- The arcs that every graph with the distances `d` has: one from each point that is not alone in
its class to another point `f i` of the class, and one for each pair of linked classes. If there are
no more arcs than that, these are all. -/
private theorem exists_arcs [Finite V] (hd : IsDistanceMatrix d)
    (h : IsShortestDistanceMatrix B d) :
    ∃ (f : {i | ∃ j ≠ i, AtFixedDistance d i j} → V) (a : classLinks hd → V × V),
      (∀ i, f i ≠ i ∧ AtFixedDistance d i (f i) ∧ B i (f i) = d i (f i)) ∧
      (∀ e, IsLink d (a e).1 (a e).2 ∧ (Quotient.mk _ (a e).1, Quotient.mk _ (a e).2) = e.val ∧
        B (a e).1 (a e).2 = d (a e).1 (a e).2) ∧
      {i | ∃ j ≠ i, AtFixedDistance d i j}.ncard + (classLinks hd).ncard ≤
        {e : V × V | B e.1 e.2 ≠ ⊤}.ncard ∧
      ({e : V × V | B e.1 e.2 ≠ ⊤}.ncard ≤
          {i | ∃ j ≠ i, AtFixedDistance d i j}.ncard + (classLinks hd).ncard →
        ∀ e : V × V, B e.1 e.2 ≠ ⊤ → (∃ i, e = (i.val, f i)) ∨ ∃ l, e = a l) := by
  obtain ⟨hle, ht⟩ := (isShortestDistanceMatrix_iff hd).mp h
  have h₁ : ∀ i : {i | ∃ j ≠ i, AtFixedDistance d i j},
      ∃ m : V, m ≠ i ∧ AtFixedDistance d i m ∧ B i m = d i m := fun ⟨i, j, hj, hij⟩ =>
    exists_arc_of_atFixedDistance hd hle hij hj.symm (ht i j hij.ne_top)
  choose f hf using h₁
  have h₂ : ∀ e : classLinks hd, ∃ a : V × V, IsLink d a.1 a.2 ∧
      (Quotient.mk _ a.1, Quotient.mk _ a.2) = e.val ∧ B a.1 a.2 = d a.1 a.2 := by
    rintro ⟨_, i, j, hl, rfl⟩
    obtain ⟨u, v, hu, hv, hB⟩ := hl.exists_arc hd hle (ht i j hl.ne_top)
    exact ⟨(u, v), hl.congr hd hu hv,
      Prod.ext (Quotient.sound hu) (Quotient.sound hv.symm), hB⟩
  choose a ha using h₂
  let g : {i | ∃ j ≠ i, AtFixedDistance d i j} ⊕ classLinks hd →
      {e : V × V | B e.1 e.2 ≠ ⊤} := Sum.elim
    (fun i => ⟨(i, f i), by simpa [(hf i).2.2] using (hf i).2.1.ne_top⟩)
    (fun e => ⟨a e, by simpa [(ha e).2.2] using (ha e).1.ne_top⟩)
  have hg : g.Injective := by
    rintro (i | e) (i' | e') hg <;> have hg := congrArg Subtype.val hg <;>
      dsimp only [g, Sum.elim_inl, Sum.elim_inr] at hg
    · exact congrArg Sum.inl (Subtype.ext (congrArg Prod.fst hg))
    · exact absurd (hg ▸ (hf i).2.1) (ha e').1.not_atFixedDistance
    · exact absurd (hg ▸ (hf i').2.1) (ha e).1.not_atFixedDistance
    · exact congrArg Sum.inr (Subtype.ext (by rw [← (ha e).2.1, ← (ha e').2.1, hg]))
  have hc := Nat.card_sum (α := {i | ∃ j ≠ i, AtFixedDistance d i j}) (β := classLinks hd)
  simp only [Nat.card_coe_set_eq] at hc
  refine ⟨f, a, hf, ha, ?_, fun hn e he => ?_⟩
  · rw [← hc]
    exact (Nat.card_le_card_of_injective g hg).trans_eq (Nat.card_coe_set_eq _)
  · have hb := (Nat.bijective_iff_injective_and_card g).mpr ⟨hg, le_antisymm
      (Nat.card_le_card_of_injective g hg) (by rwa [hc, Nat.card_coe_set_eq])⟩
    obtain ⟨i | l, h⟩ := hb.2 ⟨e, he⟩
    exacts [.inl ⟨i, (congrArg Subtype.val h).symm⟩, .inr ⟨l, (congrArg Subtype.val h).symm⟩]

/-- A graph for the distances `d` as described in [AhoGareyUllman1972] (there a *cyclic expansion*)
and [Sou2017]:

* each arc has the distance as its weight;
* the arcs within a class form one cycle through all of its points, and there are none in a class
  with one point;
* there is exactly one arc for each pair of linked classes, and none between other classes.

The cycles are given as a permutation, whose cycles are the classes. -/
structure IsCyclicExpansion (hd : IsDistanceMatrix d) (B : V → V → WithTop G) : Prop where
  eq_of_ne_top : ∀ i j, B i j ≠ ⊤ → B i j = d i j
  exists_sameCycle_iff : ∃ σ : Equiv.Perm V, (∀ i j, σ.SameCycle i j ↔ AtFixedDistance d i j) ∧
    ∀ i j, AtFixedDistance d i j → (B i j ≠ ⊤ ↔ i ≠ j ∧ σ i = j)
  bijOn_classLinks : Set.BijOn
    (fun e : V × V => (Quotient.mk (fixedSetoid hd) e.1, Quotient.mk _ e.2))
    {e | B e.1 e.2 ≠ ⊤ ∧ ¬ AtFixedDistance d e.1 e.2} (classLinks hd)

private theorem exists_perm [Finite V] (hd : IsDistanceMatrix d) {f : V → V}
    (h₁ : ∀ i, AtFixedDistance d i (f i))
    (h₂ : ∀ i j, AtFixedDistance d i j → ∃ n, f^[n] i = j) :
    ∃ σ : Equiv.Perm V, ⇑σ = f ∧ ∀ i j, σ.SameCycle i j ↔ AtFixedDistance d i j := by
  have hs : f.Surjective := fun i => by
    obtain ⟨n, hn⟩ := h₂ _ _ (h₁ i).symm
    exact ⟨f^[n] i, by rwa [← Function.iterate_succ_apply' f, Function.iterate_succ_apply]⟩
  let σ := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hσ : ∀ n i, (σ ^ n) i = f^[n] i := fun n i => by
    rw [← Equiv.Perm.iterate_eq_pow]; rfl
  refine ⟨σ, rfl, fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    rw [hσ]
    induction n with
    | zero => exact hd.atFixedDistance_self i
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (ih ⟨n, rfl⟩).trans hd.tri (h₁ _)
  · obtain ⟨n, rfl⟩ := h₂ i j h
    exact ⟨n, by rw [zpow_natCast, hσ]⟩

private theorem IsCyclicExpansion.isShortestDistanceMatrix [Finite V] {hd : IsDistanceMatrix d}
    (h : IsCyclicExpansion hd B) : IsShortestDistanceMatrix B d := by
  obtain ⟨σ, hσ, hB⟩ := h.exists_sameCycle_iff
  refine (isShortestDistanceMatrix_iff hd).mpr ⟨fun i j => ?_, fun i j =>
    isTight_of_ne_top hd (fun i j hij => ?_) fun i j hl => ?_⟩
  · by_cases hij : B i j = ⊤
    exacts [hij ▸ le_top, (h.eq_of_ne_top i j hij).ge]
  · obtain ⟨n, rfl⟩ := ((hσ i j).mpr hij).exists_nat_pow_eq
    clear hij
    induction n with
    | zero => exact isTight_self hd i
    | succ n ih =>
      have h₁ : AtFixedDistance d i ((σ ^ n) i) := (hσ _ _).mp ⟨n, by simp⟩
      have h₂ : AtFixedDistance d ((σ ^ n) i) (σ ((σ ^ n) i)) := (hσ _ _).mp ⟨1, by simp⟩
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ih.trans ?_ (h₁.add_eq hd.tri _)
      by_cases hn : (σ ^ n) i = σ ((σ ^ n) i)
      · rw [← hn]
        exact isTight_self hd _
      · exact .single (h.eq_of_ne_top _ _ ((hB _ _ h₂).mpr ⟨hn, rfl⟩)) h₂.ne_top
  · obtain ⟨⟨u, v⟩, ⟨hu, -⟩, he⟩ := h.bijOn_classLinks.surjOn ⟨i, j, hl, rfl⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact ⟨u, v, Quotient.exact h₁, AtFixedDistance.symm (Quotient.exact h₂),
      h.eq_of_ne_top _ _ hu⟩

private theorem IsCyclicExpansion.ncard_le [Finite V] {hd : IsDistanceMatrix d}
    (h : IsCyclicExpansion hd B) : {e : V × V | B e.1 e.2 ≠ ⊤}.ncard ≤
      {i | ∃ j ≠ i, AtFixedDistance d i j}.ncard + (classLinks hd).ncard := by
  obtain ⟨σ, -, hB⟩ := h.exists_sameCycle_iff
  rw [← h.bijOn_classLinks.image_eq, h.bijOn_classLinks.injOn.ncard_image]
  refine (Set.ncard_le_ncard (t := (fun i => (i, σ i)) '' {i | ∃ j ≠ i, AtFixedDistance d i j} ∪ _)
    (fun e he => ?_) (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
      (add_le_add_left (Set.ncard_image_le (Set.toFinite _)) _))
  by_cases hf : AtFixedDistance d e.1 e.2
  · obtain ⟨hn, hs⟩ := (hB _ _ hf).mp he
    exact .inl ⟨e.1, ⟨e.2, hn.symm, hf⟩, Prod.ext rfl hs⟩
  · exact .inr ⟨he, hf⟩

/-- Each class can be joined to a cycle. -/
private theorem exists_sameCycle_iff [Finite V] (hd : IsDistanceMatrix d) : ∃ σ : Equiv.Perm V,
    ∀ i j, σ.SameCycle i j ↔ AtFixedDistance d i j := by
  classical
  let q := Quotient.mk (fixedSetoid hd)
  have hq : ∀ {i j}, q i = q j ↔ AtFixedDistance d i j := Quotient.eq
  choose f hf using fun c => (Set.toFinite {i | q i = c}).countable.exists_cycleOn
  have hm : ∀ i, q (f (q i) i) = q i := fun i => (hf (q i)).1.1.mapsTo (show q i = q i from rfl)
  have hn : ∀ (n : ℕ) i, (fun i => f (q i) i)^[n] i = (f (q i) ^ n) i := fun n i => by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, hm, pow_succ, Equiv.Perm.mul_apply]
  obtain ⟨σ, -, hσ⟩ := exists_perm hd (f := fun i => f (q i) i) (fun i => hq.mp (hm i).symm)
    fun i j hij => by
      obtain ⟨n, h⟩ := ((hf (q i)).1.2 (show q i = q i from rfl)
        (show q j = q i from (hq.mpr hij).symm)).exists_nat_pow_eq
      exact ⟨n, (hn n i).trans h⟩
  exact ⟨σ, hσ⟩

open Classical in
private theorem exists_isCyclicExpansion [Finite V] (hd : IsDistanceMatrix d) :
    ∃ B, IsCyclicExpansion hd B := by
  obtain ⟨σ, hσ⟩ := exists_sameCycle_iff hd
  have hf : ∀ i, AtFixedDistance d i (σ i) := fun i => (hσ i _).mp ⟨1, rfl⟩
  let q := Quotient.mk (fixedSetoid hd)
  have hq : ∀ {i j}, q i = q j ↔ AtFixedDistance d i j := Quotient.eq
  let P : V → V → Prop := fun i j =>
    (i ≠ j ∧ σ i = j) ∨ ((q i, q j) ∈ classLinks hd ∧ (q i).out = i ∧ (q j).out = j)
  have hl : ∀ {i j}, (q i, q j) ∈ classLinks hd → IsLink d i j := by
    rintro i j ⟨u, v, h, he⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    exact h.congr hd (hq.mp h₁) (hq.mp h₂.symm)
  have hB : ∀ {i j}, (if P i j then d i j else ⊤) ≠ ⊤ ↔ P i j := fun {i j} => by
    refine ite_ne_right_iff.trans (and_iff_left_of_imp ?_)
    rintro (⟨-, rfl⟩ | ⟨h, -⟩)
    exacts [(hf i).ne_top, (hl h).ne_top]
  refine ⟨fun i j => if P i j then d i j else ⊤, fun i j h => ite_eq_left (hB.mp h),
    ⟨σ, hσ, fun i j hij => hB.trans (or_iff_left fun h => (hl h.1).not_atFixedDistance hij)⟩,
    fun e he => ?_, fun e he e' he' h => ?_, ?_⟩
  · rcases hB.mp he.1 with h | h
    exacts [absurd (h.2 ▸ hf _) he.2, h.1]
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rcases hB.mp he.1 with h | ⟨-, h₃, h₄⟩
    · exact absurd (h.2 ▸ hf _) he.2
    rcases hB.mp he'.1 with h | ⟨-, h₅, h₆⟩
    · exact absurd (h.2 ▸ hf _) he'.2
    exact Prod.ext (h₃.symm.trans ((congrArg Quotient.out h₁).trans h₅))
      (h₄.symm.trans ((congrArg Quotient.out h₂).trans h₆))
  · rintro ⟨p, p'⟩ hp
    have h : (q p.out, q p'.out) = (p, p') := Prod.ext (Quotient.out_eq _) (Quotient.out_eq _)
    have hp' : (q p.out, q p'.out) ∈ classLinks hd := h ▸ hp
    exact ⟨(p.out, p'.out), ⟨hB.mpr (.inr ⟨hp', congrArg Quotient.out (Quotient.out_eq _),
      congrArg Quotient.out (Quotient.out_eq _)⟩), (hl hp').not_atFixedDistance⟩, h⟩

/-- **The fewest arcs with given distances** (compare [AhoGareyUllman1972], Lemma 5, and
[Sou2017], Theorem 4): one for each point that is at a fixed distance from another one, and one for
each pair of linked classes. -/
theorem isLeast_ncard_isShortestDistanceMatrix [Finite V] (hd : IsDistanceMatrix d) :
    IsLeast ((fun B : V → V → WithTop G => {e : V × V | B e.1 e.2 ≠ ⊤}.ncard) ''
        {B | IsShortestDistanceMatrix B d})
      ({i | ∃ j ≠ i, AtFixedDistance d i j}.ncard + (classLinks hd).ncard) := by
  have hle : ∀ B, IsShortestDistanceMatrix B d → _ ≤ {e : V × V | B e.1 e.2 ≠ ⊤}.ncard :=
    fun B hB => let ⟨_, _, _, _, h, _⟩ := exists_arcs hd hB; h
  obtain ⟨B, hB⟩ := exists_isCyclicExpansion hd
  exact ⟨⟨B, hB.isShortestDistanceMatrix, hB.ncard_le.antisymm (hle B hB.isShortestDistanceMatrix)⟩,
    by rintro _ ⟨B, hB, rfl⟩; exact hle B hB⟩

/-- **All smallest graphs with given distances** (compare [AhoGareyUllman1972], Theorem 2, and
[Sou2017], Theorem 4): a graph has the distances `d`, and the fewest arcs among all graphs that do,
if and only if it is a cyclic expansion. -/
theorem isShortestDistanceMatrix_and_ncard_le_iff [Finite V] (hd : IsDistanceMatrix d) :
    (IsShortestDistanceMatrix B d ∧ ∀ B' : V → V → WithTop G, IsShortestDistanceMatrix B' d →
      {e : V × V | B e.1 e.2 ≠ ⊤}.ncard ≤ {e : V × V | B' e.1 e.2 ≠ ⊤}.ncard) ↔
      IsCyclicExpansion hd B := by
  have hleast := isLeast_ncard_isShortestDistanceMatrix hd
  refine ⟨fun ⟨h, hmin⟩ => ?_, fun h => ⟨h.isShortestDistanceMatrix, fun B' hB' =>
    h.ncard_le.trans (hleast.2 ⟨B', hB', rfl⟩)⟩⟩
  obtain ⟨B₀, hB₀, hn⟩ := hleast.1
  obtain ⟨f, a, hf, ha, -, hall⟩ := exists_arcs hd h
  replace hall := hall ((hmin B₀ hB₀).trans_eq hn)
  classical
  let g : V → V := fun i => if hi : ∃ j ≠ i, AtFixedDistance d i j then f ⟨i, hi⟩ else i
  have hg : ∀ i, AtFixedDistance d i (g i) := fun i => by
    unfold g
    split_ifs with hi
    exacts [(hf ⟨i, hi⟩).2.1, hd.atFixedDistance_self i]
  have hBg : ∀ i j, AtFixedDistance d i j → (B i j ≠ ⊤ ↔ i ≠ j ∧ g i = j) := fun i j hij => by
    constructor
    · intro hB
      rcases hall (i, j) hB with ⟨⟨k, hk⟩, he⟩ | ⟨l, he⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨(hf ⟨i, hk⟩).1.symm, dite_eq_left hk⟩
      · exact absurd (he ▸ hij) (ha l).1.not_atFixedDistance
    · rintro ⟨hn, rfl⟩
      have hi : ∃ j ≠ i, AtFixedDistance d i j := ⟨_, hn.symm, hij⟩
      rw [show g i = f ⟨i, hi⟩ from dite_eq_left hi, (hf ⟨i, hi⟩).2.2]
      exact (hf ⟨i, hi⟩).2.1.ne_top
  obtain ⟨hle, ht⟩ := (isShortestDistanceMatrix_iff hd).mp h
  obtain ⟨σ, hσ, hσ'⟩ := exists_perm hd hg fun i j hij => by
    refine (ht i j hij.ne_top).head_induction (P := fun x => AtFixedDistance d x j →
      ∃ n, g^[n] x = j) hd hle (fun _ => ⟨0, rfl⟩) (fun x m hB hm ih hx => ?_) hij
    have hxm := hx.of_between hd.tri hm
    obtain ⟨n, hn⟩ := ih (hxm.symm.trans hd.tri hx)
    by_cases hne : x = m
    · exact ⟨n, hne ▸ hn⟩
    · exact ⟨n + 1, by rwa [Function.iterate_succ_apply,
        ((hBg x m hxm).mp (hB ▸ hxm.ne_top)).2]⟩
  have hout : ∀ e : V × V, B e.1 e.2 ≠ ⊤ → ¬ AtFixedDistance d e.1 e.2 → ∃ l, e = a l :=
    fun e he hn => (hall e he).resolve_left fun ⟨i, hi⟩ => hn (hi ▸ (hf i).2.1)
  refine ⟨fun i j hB => ?_, ⟨σ, hσ', hσ ▸ hBg⟩, fun e he => ?_, fun e he e' he' hee => ?_,
    fun l hl => ⟨a ⟨l, hl⟩, ⟨?_, (ha ⟨l, hl⟩).1.not_atFixedDistance⟩, (ha ⟨l, hl⟩).2.1⟩⟩
  · rcases hall (i, j) hB with ⟨k, he⟩ | ⟨l, he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (hf k).2.2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact (ha l).2.2
  · obtain ⟨l, rfl⟩ := hout e he.1 he.2
    exact Set.mem_of_eq_of_mem (ha l).2.1 l.property
  · obtain ⟨l, rfl⟩ := hout e he.1 he.2
    obtain ⟨l', rfl⟩ := hout e' he'.1 he'.2
    exact congrArg a (Subtype.ext ((ha l).2.1.symm.trans (hee.trans (ha l').2.1)))
  · rw [(ha ⟨l, hl⟩).2.2]
    exact (ha ⟨l, hl⟩).1.ne_top

/-! ### Reachability -/

section Preorder

open Relation

omit [AddCommMonoid G] [LinearOrder G] [IsOrderedCancelAddMonoid G] in
/-- A walk is a sequence of arcs. -/
private theorem reflTransGen_of_isWalk : ∀ {i j : V} {p},
    (distanceGraph B).IsWalk (fun _ => True) i j p → ReflTransGen (fun i j => B i j ≠ ⊤) i j
  | _, _, [], h => by obtain rfl := h; rfl
  | _, _, a :: _, ⟨h, _, hp⟩ => by subst h; exact (reflTransGen_of_isWalk hp).head a.property

variable [Preorder V]

open Classical in
/-- The matrix of a preorder: `0` for related points. -/
private noncomputable def orderMatrix (V : Type*) [Preorder V] (i j : V) : WithTop ℕ :=
  if i ≤ j then 0 else ⊤

private theorem orderMatrix_ne_top {i j : V} : orderMatrix V i j ≠ ⊤ ↔ i ≤ j := by
  simp [orderMatrix]

private theorem orderMatrix_eq_zero {i j : V} : orderMatrix V i j = 0 ↔ i ≤ j := by
  simp [orderMatrix]

private theorem isDistanceMatrix_orderMatrix : IsDistanceMatrix (orderMatrix V) where
  self i := orderMatrix_eq_zero.mpr le_rfl
  tri i j k := by
    by_cases h : i ≤ k ∧ k ≤ j
    · rw [orderMatrix_eq_zero.mpr (h.1.trans h.2)]
      exact zero_le
    · rw [← orderMatrix_ne_top, ← orderMatrix_ne_top, ← WithTop.add_ne_top, not_not] at h
      exact h ▸ le_top

private theorem atFixedDistance_orderMatrix {i j : V} :
    AtFixedDistance (orderMatrix V) i j ↔ AntisymmRel (· ≤ ·) i j := by
  rw [AtFixedDistance, add_eq_zero, orderMatrix_eq_zero, orderMatrix_eq_zero, AntisymmRel]

private theorem isLink_orderMatrix {i j : V} : IsLink (orderMatrix V) i j ↔
    toAntisymmetrization (· ≤ ·) i ⋖ toAntisymmetrization (· ≤ ·) j := by
  have key : ∀ k, i ≤ j → (orderMatrix V i k + orderMatrix V k j = orderMatrix V i j ↔
      i ≤ k ∧ k ≤ j) := fun k h => by
    rw [orderMatrix_eq_zero.mpr h, add_eq_zero, orderMatrix_eq_zero, orderMatrix_eq_zero]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    rw [orderMatrix_ne_top] at h₂
    rw [atFixedDistance_orderMatrix] at h₁
    refine ⟨toAntisymmetrization_lt_toAntisymmetrization_iff.mpr
      (lt_of_le_not_ge h₂ fun h => h₁ ⟨h₂, h⟩), fun q => ?_⟩
    induction q using Quotient.inductionOn with | _ k
    intro hk hk'
    replace hk : i < k := toAntisymmetrization_lt_toAntisymmetrization_iff.mp hk
    replace hk' : k < j := toAntisymmetrization_lt_toAntisymmetrization_iff.mp hk'
    rcases h₃ k ((key k h₂).mpr ⟨hk.le, hk'.le⟩) with h | h <;>
      rw [atFixedDistance_orderMatrix] at h
    exacts [hk.not_ge h.1, hk'.not_ge h.2]
  · rintro ⟨h₁, h₂⟩
    rw [toAntisymmetrization_lt_toAntisymmetrization_iff] at h₁
    refine ⟨fun h => h₁.not_ge (atFixedDistance_orderMatrix.mp h).2, orderMatrix_ne_top.mpr h₁.le,
      fun k hk => ?_⟩
    obtain ⟨h, h'⟩ := (key k h₁.le).mp hk
    simp only [atFixedDistance_orderMatrix]
    by_contra! hn
    exact h₂ (toAntisymmetrization_lt_toAntisymmetrization_iff.mpr
        (lt_of_le_not_ge h fun hk => hn.1 ⟨hk, h⟩))
      (toAntisymmetrization_lt_toAntisymmetrization_iff.mpr
        (lt_of_le_not_ge h' fun hk => hn.2 ⟨h', hk⟩))

private theorem mem_classLinks_orderMatrix {i j : V} :
    (Quotient.mk _ i, Quotient.mk _ j) ∈ classLinks (isDistanceMatrix_orderMatrix (V := V)) ↔
      toAntisymmetrization (· ≤ ·) i ⋖ toAntisymmetrization (· ≤ ·) j := by
  rw [← isLink_orderMatrix]
  refine ⟨fun ⟨u, v, h, he⟩ => ?_, fun h => ⟨i, j, h, rfl⟩⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
  exact h.congr isDistanceMatrix_orderMatrix (Quotient.exact h₁) (Quotient.exact h₂.symm)

/-- The classes at fixed distances are those of the preorder. -/
private noncomputable def classEquiv :
    Quotient (fixedSetoid (isDistanceMatrix_orderMatrix (V := V))) ≃
      Antisymmetrization V (· ≤ ·) :=
  Quotient.congrRight fun _ _ => atFixedDistance_orderMatrix

private theorem classLinks_orderMatrix :
    Prod.map classEquiv classEquiv '' classLinks (isDistanceMatrix_orderMatrix (V := V)) =
      {e : Antisymmetrization V (· ≤ ·) × Antisymmetrization V (· ≤ ·) | e.1 ⋖ e.2} := by
  ext ⟨p, q⟩
  induction p using Quotient.inductionOn with | _ i
  induction q using Quotient.inductionOn with | _ j
  refine ⟨?_, fun h => ⟨_, mem_classLinks_orderMatrix.mpr h, rfl⟩⟩
  rintro ⟨_, ⟨u, v, h, rfl⟩, he⟩
  exact he ▸ isLink_orderMatrix.mp h

open Classical in
/-- The matrix of a set of pairs: `0` for its members. -/
private noncomputable def pairMatrix (E : Set (V × V)) (i j : V) : WithTop ℕ :=
  if (i, j) ∈ E then 0 else ⊤

omit [Preorder V] in
private theorem pairMatrix_ne_top {E : Set (V × V)} {i j : V} :
    pairMatrix E i j ≠ ⊤ ↔ (i, j) ∈ E := by
  simp [pairMatrix]

private theorem reflTransGen_iff_le_of_isShortestDistanceMatrix {B : V → V → WithTop ℕ}
    (hB : IsShortestDistanceMatrix B (orderMatrix V)) (i j : V) :
    ReflTransGen (fun i j => (i, j) ∈ {e : V × V | B e.1 e.2 ≠ ⊤}) i j ↔ i ≤ j := by
  refine ⟨fun hij => ?_, fun hij => ?_⟩
  · induction hij with
    | refl => rfl
    | tail _ h ih => exact ih.trans (orderMatrix_ne_top.mp (ne_top_of_le_ne_top h (hB.le _ _)))
  · obtain ⟨p, hp, -⟩ := hB.walk i j 0 (orderMatrix_eq_zero.mpr hij)
    exact reflTransGen_of_isWalk hp

private theorem isShortestDistanceMatrix_pairMatrix {E : Set (V × V)} :
    IsShortestDistanceMatrix (pairMatrix E) (orderMatrix V) ↔
      ∀ i j, ReflTransGen (fun i j => (i, j) ∈ E) i j ↔ i ≤ j := by
  refine ⟨fun h => ?_, fun hE => (isShortestDistanceMatrix_iff
    isDistanceMatrix_orderMatrix).mpr ⟨fun i j => ?_, fun i j hij => ?_⟩⟩
  · simpa only [Set.mem_ofPred_eq, pairMatrix_ne_top] using
      reflTransGen_iff_le_of_isShortestDistanceMatrix h
  · unfold pairMatrix
    split_ifs with h
    · exact (orderMatrix_eq_zero.mpr ((hE i j).mp (.single h))).le
    · exact le_top
  · rw [orderMatrix_ne_top, ← hE] at hij
    induction hij with
    | refl => exact isTight_self isDistanceMatrix_orderMatrix i
    | tail h h' ih =>
      have h₁ := orderMatrix_eq_zero.mpr ((hE _ _).mp h)
      have h₂ := orderMatrix_eq_zero.mpr ((hE _ _).mp (.single h'))
      have h₃ := orderMatrix_eq_zero.mpr ((hE _ _).mp (h.tail h'))
      exact ih.trans (.single (by simp [pairMatrix, h', h₂]) (by simp [h₂])) (by simp [h₁, h₂, h₃])

/-- **The transitive reduction of an acyclic graph** (compare [AhoGareyUllman1972], Theorem 1): the
covering pairs generate a finite partial order, and are contained in every other set of pairs that
does. The partial order is the reachability of the graph, where each point reaches itself. In the
source, loops present in the graph are kept as well. -/
theorem isLeast_covBy_reflTransGen_iff_le {V : Type*} [PartialOrder V] [Finite V] :
    IsLeast {E : Set (V × V) | ∀ i j, ReflTransGen (fun i j => (i, j) ∈ E) i j ↔ i ≤ j}
      {e | e.1 ⋖ e.2} := by
  classical
  have := Fintype.ofFinite V
  let _ : LocallyFiniteOrder V := Fintype.toLocallyFiniteOrder
  refine ⟨fun i j => le_iff_reflTransGen_covBy.symm, fun E hE e h => ?_⟩
  obtain ⟨i, j⟩ := e
  change i ⋖ j at h
  suffices ∀ k, ReflTransGen (fun i j => (i, j) ∈ E) k j → k = i → (i, j) ∈ E from
    this i ((hE i j).mpr h.le) rfl
  intro k hk
  induction hk using ReflTransGen.head_induction_on with
  | refl => exact fun hj => absurd hj.symm h.ne
  | head hkm hmj ih =>
    rintro rfl
    rcases h.eq_or_eq ((hE _ _).mp (.single hkm)) ((hE _ _).mp hmj) with hm | rfl
    exacts [ih hm, hkm]

/-- **The number of arcs in a transitive reduction** (compare [AhoGareyUllman1972], Theorem 2 and
Lemma 5): the fewest pairs that generate a finite preorder are one for each point that is equivalent
to another one, and one for each covering pair of classes. The preorder is the reachability of the
graph, where each point reaches itself. In the source, loops at points that are alone in their class
are counted as well. -/
theorem isLeast_ncard_reflTransGen_iff_le [Finite V] :
    IsLeast (Set.ncard '' {E : Set (V × V) |
        ∀ i j, ReflTransGen (fun i j => (i, j) ∈ E) i j ↔ i ≤ j})
      ({i : V | ∃ j ≠ i, AntisymmRel (· ≤ ·) i j}.ncard +
        {e : Antisymmetrization V (· ≤ ·) × Antisymmetrization V (· ≤ ·) | e.1 ⋖ e.2}.ncard) := by
  have h := isLeast_ncard_isShortestDistanceMatrix (isDistanceMatrix_orderMatrix (V := V))
  rw [← classLinks_orderMatrix, Set.ncard_image_of_injective _
    (classEquiv.injective.prodMap classEquiv.injective)]
  simp only [atFixedDistance_orderMatrix] at h
  constructor
  · obtain ⟨B, hB, hn⟩ := h.1
    exact ⟨_, reflTransGen_iff_le_of_isShortestDistanceMatrix hB, hn⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact h.2 ⟨_, isShortestDistanceMatrix_pairMatrix.mpr hE, by simp [pairMatrix_ne_top]⟩

/-- **All transitive reductions** (compare [AhoGareyUllman1972], Theorem 2): a set of pairs
generates a finite preorder, and has the fewest pairs among all sets that do, if and only if

* its pairs within the classes of equivalent points form one cycle through each class with several
  points, given as a permutation whose cycles are the classes, and
* it has exactly one pair for each covering pair of classes, and no pairs between other classes.

Each point reaches itself here. In the source, loops at points that are alone in their class are
part of the graph if they are part of the given one. -/
theorem reflTransGen_iff_le_and_ncard_le_iff [Finite V] {E : Set (V × V)} :
    ((∀ i j, ReflTransGen (fun i j => (i, j) ∈ E) i j ↔ i ≤ j) ∧ ∀ E' : Set (V × V),
        (∀ i j, ReflTransGen (fun i j => (i, j) ∈ E') i j ↔ i ≤ j) → E.ncard ≤ E'.ncard) ↔
      (∃ σ : Equiv.Perm V, (∀ i j, σ.SameCycle i j ↔ AntisymmRel (· ≤ ·) i j) ∧
        ∀ i j, AntisymmRel (· ≤ ·) i j → ((i, j) ∈ E ↔ i ≠ j ∧ σ i = j)) ∧
      Set.BijOn (Prod.map (toAntisymmetrization (· ≤ ·)) (toAntisymmetrization (· ≤ ·)))
        {e ∈ E | ¬ AntisymmRel (· ≤ ·) e.1 e.2} {e | e.1 ⋖ e.2} := by
  have h := isShortestDistanceMatrix_and_ncard_le_iff (B := pairMatrix E)
    (isDistanceMatrix_orderMatrix (V := V))
  have hs : {e : V × V | pairMatrix E e.1 e.2 ≠ ⊤ ∧
      ¬ AtFixedDistance (orderMatrix V) e.1 e.2} =
      {e ∈ E | ¬ AntisymmRel (· ≤ ·) e.1 e.2} := by
    simp only [pairMatrix_ne_top, atFixedDistance_orderMatrix]
  have hinj := (classEquiv (V := V)).injective.prodMap (classEquiv (V := V)).injective
  simp only [isShortestDistanceMatrix_pairMatrix, pairMatrix_ne_top] at h
  refine Iff.trans (and_congr_right fun _ => ⟨fun hm B hB => ?_, fun hm E' hE' => ?_⟩)
    (h.trans ⟨fun ⟨_, hσ, hb⟩ => ⟨?_, ?_⟩, fun ⟨hσ, hb⟩ => ⟨fun i j hij => ?_, ?_, ?_⟩⟩)
  · exact hm _ (reflTransGen_iff_le_of_isShortestDistanceMatrix hB)
  · simpa [pairMatrix_ne_top] using hm _ (isShortestDistanceMatrix_pairMatrix.mpr hE')
  · simpa only [atFixedDistance_orderMatrix, pairMatrix_ne_top] using hσ
  · rw [← hs, ← classLinks_orderMatrix]
    exact (hinj.injOn.bijOn_image).comp hb
  · have hE := pairMatrix_ne_top.mp hij
    have hle : i ≤ j := by
      by_cases hr : AntisymmRel (· ≤ ·) i j
      · exact hr.1
      · exact (toAntisymmetrization_lt_toAntisymmetrization_iff.mp
          (hb.mapsTo (x := (i, j)) ⟨hE, hr⟩).lt).le
    rw [orderMatrix_eq_zero.mpr hle, pairMatrix, ite_eq_left hE]
  · simpa only [atFixedDistance_orderMatrix, pairMatrix_ne_top] using hσ
  · rw [← hs, ← classLinks_orderMatrix] at hb
    exact ((Equiv.prodCongr classEquiv classEquiv).bijOn_symm_image.comp hb).congr
      fun e _ => (Equiv.prodCongr classEquiv classEquiv).symm_apply_apply
        (Quotient.mk _ e.1, Quotient.mk _ e.2)

end Preorder

end Cslib.Algorithms.ShortestPaths
