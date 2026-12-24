/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module

-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antisymmetrization
import Mathlib.GroupTheory.Perm.Cycle.Basic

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
  each pair of linked classes (`isLeast_ncard_isShortestDistanceMatrix`). There can be several such
  graphs.

For reachability, the first result says that the covering pairs of a finite partial order are the
smallest set that generates it (`isLeast_covBy_reflTransGen_iff_le`). The second one counts the
fewest pairs that generate a finite preorder (`isLeast_ncard_reflTransGen_iff_le`).

## Main definitions

* `Cslib.Algorithms.ShortestPaths.IsLink`: a finite distance without points strictly between.
* `Cslib.Algorithms.ShortestPaths.linkMatrix`: the graph of all links.
* `Cslib.Algorithms.ShortestPaths.fixedSetoid`: the classes of points at fixed distances.
* `Cslib.Algorithms.ShortestPaths.classLinks`: the pairs of linked classes.

## Relation to the sources

* [AhoGareyUllman1972] treats directed graphs without weights. Theorem 1 there is the case without
  cycles. Theorem 2 describes all smallest graphs in the general case, and the proof of Lemma 5
  gives their number of arcs. Only this number is proved here. Paths there have at least one arc, so
  a loop at a point that is alone in its class has to be kept. Here each point reaches itself, and
  loops are never needed. The numbers differ by the number of these loops.
* [Sou2017] treats weighted graphs, as systems of inequalities. Theorem 1 there finds the smallest
  part of a given graph without closed walks of weight `0`, and Theorem 4 describes all smallest
  graphs in the general case. `isGreatest_linkMatrix` also covers graphs with new arcs. In the
  general case only the number of arcs is proved here, and not the description of all solutions.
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
    ∃ m, AtFixedDistance d i m ∧ B i m = d i m := by
  refine ht.head_induction (P := fun x => x = i → _) hd le (fun hj => absurd hj.symm hij)
    (fun x m hB hm ih hxi => ?_) rfl
  subst hxi
  exact ⟨m, h.of_between hd.tri hm, hB⟩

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

private theorem le_ncard [Finite V] (hd : IsDistanceMatrix d) (h : IsShortestDistanceMatrix B d) :
    {i | ∃ j ≠ i, AtFixedDistance d i j}.ncard + (classLinks hd).ncard ≤
      {e : V × V | B e.1 e.2 ≠ ⊤}.ncard := by
  obtain ⟨hle, ht⟩ := (isShortestDistanceMatrix_iff hd).mp h
  have h₁ : ∀ i : {i | ∃ j ≠ i, AtFixedDistance d i j},
      ∃ m, AtFixedDistance d i m ∧ B i m = d i m := fun ⟨i, j, hj, hij⟩ =>
    exists_arc_of_atFixedDistance hd hle hij hj.symm (ht i j hij.ne_top)
  choose f hf hfB using h₁
  have h₂ : ∀ e : classLinks hd, ∃ u v, IsLink d u v ∧
      e.val = (Quotient.mk _ u, Quotient.mk _ v) ∧ B u v = d u v := by
    rintro ⟨_, i, j, hl, rfl⟩
    obtain ⟨u, v, hu, hv, hB⟩ := hl.exists_arc hd hle (ht i j hl.ne_top)
    exact ⟨u, v, hl.congr hd hu hv,
      Prod.ext (Quotient.sound hu.symm) (Quotient.sound hv), hB⟩
  choose a b hab he hB using h₂
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_sum]
  let g : {i | ∃ j ≠ i, AtFixedDistance d i j} ⊕ classLinks hd →
      {e : V × V | B e.1 e.2 ≠ ⊤} := Sum.elim
    (fun i => ⟨(i, f i), by simpa [hfB] using (hf i).ne_top⟩)
    (fun e => ⟨(a e, b e), by simpa [hB] using (hab e).ne_top⟩)
  refine (Nat.card_le_card_of_injective g ?_).trans_eq (Nat.card_coe_set_eq _)
  rintro (i | e) (i' | e') hg <;> obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val hg)
  all_goals dsimp only [g, Sum.elim_inl, Sum.elim_inr] at h1 h2
  · exact congrArg Sum.inl (Subtype.ext h1)
  · exact absurd (h1 ▸ h2 ▸ hf i) (hab e').not_atFixedDistance
  · exact absurd (h1 ▸ h2 ▸ hf i') (hab e).not_atFixedDistance
  · exact congrArg Sum.inr (Subtype.ext (by rw [he, he, h1, h2]))

/-- Each class can be joined to a cycle: `σ` moves within the classes, and passes through all points
of a class. -/
private theorem exists_succ [Finite V] (hd : IsDistanceMatrix d) : ∃ σ : V → V,
    (∀ i, AtFixedDistance d i (σ i)) ∧ ∀ i j, AtFixedDistance d i j → ∃ n, σ^[n] i = j := by
  classical
  have := Fintype.ofFinite V
  let c : Quotient (fixedSetoid hd) → Finset V := fun q => {i | Quotient.mk _ i = q}
  have hc : ∀ i j, j ∈ c (Quotient.mk _ i) ↔ AtFixedDistance d i j := fun i j => by
    simp only [c, Finset.mem_filter_univ]
    exact Quotient.eq.trans ⟨AtFixedDistance.symm, AtFixedDistance.symm⟩
  choose f hf _ using fun q => Finset.exists_cycleOn (c q)
  have hs : ∀ i, i ∈ c (Quotient.mk _ i) := fun i => (hc i i).mpr (hd.atFixedDistance_self i)
  have hσ : ∀ i, AtFixedDistance d i (f (Quotient.mk _ i) i) := fun i =>
    (hc i _).mp ((hf _).apply_mem_iff.mpr (hs i))
  refine ⟨fun i => f (Quotient.mk _ i) i, hσ, fun i j hij => ?_⟩
  obtain ⟨n, -, hn⟩ := (hf _).exists_pow_eq (hs i) ((hc i j).mpr hij)
  have : ∀ n, (fun i => f (Quotient.mk _ i) i)^[n] i = (f (Quotient.mk _ i) ^ n) i ∧
      Quotient.mk (fixedSetoid hd) ((f (Quotient.mk _ i) ^ n) i) = Quotient.mk _ i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := Quotient.sound (s := fixedSetoid hd) (hσ ((f (Quotient.mk _ i) ^ n) i))
      rw [ih.2] at h
      rw [Function.iterate_succ_apply', ih.1, pow_succ', Equiv.Perm.mul_apply, ih.2]
      exact ⟨rfl, h.symm⟩
  exact ⟨n, (this n).1.trans hn⟩

open Classical in
/-- An arc from each point to the next one in its class, and one for each pair of linked classes. -/
private noncomputable def reduction (hd : IsDistanceMatrix d) (σ : V → V) (i j : V) : WithTop G :=
  if (i ≠ j ∧ j = σ i) ∨
      ((Quotient.mk (fixedSetoid hd) i, Quotient.mk (fixedSetoid hd) j) ∈ classLinks hd ∧
        (Quotient.mk (fixedSetoid hd) i).out = i ∧ (Quotient.mk (fixedSetoid hd) j).out = j)
  then d i j else ⊤

private theorem exists_ncard_le [Finite V] (hd : IsDistanceMatrix d) :
    ∃ B, IsShortestDistanceMatrix B d ∧ {e : V × V | B e.1 e.2 ≠ ⊤}.ncard ≤
      {i | ∃ j ≠ i, AtFixedDistance d i j}.ncard + (classLinks hd).ncard := by
  classical
  obtain ⟨σ, hσ, hσ'⟩ := exists_succ hd
  refine ⟨reduction hd σ, (isShortestDistanceMatrix_iff hd).mpr ⟨fun i j => ?_, fun i j =>
    isTight_of_ne_top hd (fun i j hij => ?_) fun i j hl => ?_⟩, ?_⟩
  · unfold reduction
    split_ifs
    exacts [le_rfl, le_top]
  · obtain ⟨n, rfl⟩ := hσ' i j hij
    clear hij
    suffices AtFixedDistance d i (σ^[n] i) ∧ IsTight (reduction hd σ) d i (σ^[n] i) from this.2
    induction n with
    | zero => exact ⟨hd.atFixedDistance_self i, isTight_self hd i⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.trans hd.tri (hσ _), ih.2.trans ?_ (ih.1.add_eq hd.tri _)⟩
      by_cases h : σ^[n] i = σ (σ^[n] i)
      · rw [← h]
        exact isTight_self hd _
      · exact .single (ite_eq_left (.inl ⟨h, rfl⟩)) (hσ _).ne_top
  · refine ⟨(Quotient.mk (fixedSetoid hd) i).out, (Quotient.mk (fixedSetoid hd) j).out,
      Quotient.exact (s := fixedSetoid hd) (Quotient.out_eq _),
      AtFixedDistance.symm (Quotient.exact (s := fixedSetoid hd) (Quotient.out_eq _)),
      ite_eq_left (.inr ?_)⟩
    simp only [Quotient.out_eq, and_true]
    exact ⟨i, j, hl, rfl⟩
  · have hsub : {e : V × V | reduction hd σ e.1 e.2 ≠ ⊤} ⊆
        (fun i => (i, σ i)) '' {i | ∃ j ≠ i, AtFixedDistance d i j} ∪
          (fun e => (e.1.out, e.2.out)) '' classLinks hd := by
      rintro ⟨i, j⟩ hij
      rcases (ite_ne_right_iff.mp hij).1 with ⟨h, h'⟩ | ⟨h, h₁, h₂⟩
      · obtain rfl : j = σ i := h'
        exact .inl ⟨i, ⟨_, Ne.symm h, hσ i⟩, rfl⟩
      · exact .inr ⟨_, h, Prod.ext h₁ h₂⟩
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
      (add_le_add (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))))

/-- **The fewest arcs with given distances** (compare [AhoGareyUllman1972], Lemma 5, and
[Sou2017], Theorem 4): one for each point that is at a fixed distance from another one, and one for
each pair of linked classes. -/
theorem isLeast_ncard_isShortestDistanceMatrix [Finite V] (hd : IsDistanceMatrix d) :
    IsLeast ((fun B : V → V → WithTop G => {e : V × V | B e.1 e.2 ≠ ⊤}.ncard) ''
        {B | IsShortestDistanceMatrix B d})
      ({i | ∃ j ≠ i, AtFixedDistance d i j}.ncard + (classLinks hd).ncard) := by
  obtain ⟨B, hB, h⟩ := exists_ncard_le hd
  exact ⟨⟨B, hB, h.antisymm (le_ncard hd hB)⟩, by rintro _ ⟨B, hB, rfl⟩; exact le_ncard hd hB⟩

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

private theorem ncard_classLinks_orderMatrix :
    (classLinks (isDistanceMatrix_orderMatrix (V := V))).ncard =
      {e : Antisymmetrization V (· ≤ ·) × Antisymmetrization V (· ≤ ·) | e.1 ⋖ e.2}.ncard := by
  have hs : fixedSetoid (isDistanceMatrix_orderMatrix (V := V)) = AntisymmRel.setoid V (· ≤ ·) :=
    Setoid.ext fun _ _ => atFixedDistance_orderMatrix
  have hc : ∀ s t : Setoid V, s = t →
      {e : Quotient s × Quotient s | ∃ i j, IsLink (orderMatrix V) i j ∧
        e = (Quotient.mk _ i, Quotient.mk _ j)}.ncard =
      {e : Quotient t × Quotient t | ∃ i j, IsLink (orderMatrix V) i j ∧
        e = (Quotient.mk _ i, Quotient.mk _ j)}.ncard := by rintro s _ rfl; rfl
  refine (hc _ _ hs).trans (congrArg Set.ncard (Set.ext fun ⟨p, q⟩ => ?_))
  constructor
  · rintro ⟨i, j, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact isLink_orderMatrix.mp h
  · induction p using Quotient.inductionOn with | _ i
    induction q using Quotient.inductionOn with | _ j
    exact fun h => ⟨i, j, isLink_orderMatrix.mpr h, rfl⟩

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
are counted as well. The description of all smallest graphs in Theorem 2 is not proved here. -/
theorem isLeast_ncard_reflTransGen_iff_le [Finite V] :
    IsLeast (Set.ncard '' {E : Set (V × V) |
        ∀ i j, ReflTransGen (fun i j => (i, j) ∈ E) i j ↔ i ≤ j})
      ({i : V | ∃ j ≠ i, AntisymmRel (· ≤ ·) i j}.ncard +
        {e : Antisymmetrization V (· ≤ ·) × Antisymmetrization V (· ≤ ·) | e.1 ⋖ e.2}.ncard) := by
  classical
  have h := isLeast_ncard_isShortestDistanceMatrix (isDistanceMatrix_orderMatrix (V := V))
  simp only [ncard_classLinks_orderMatrix, atFixedDistance_orderMatrix] at h
  constructor
  · obtain ⟨B, hB : IsShortestDistanceMatrix B _, hn⟩ := h.1
    refine ⟨_, fun i j => ⟨fun hij => ?_, fun hij => ?_⟩, hn⟩
    · induction hij with
      | refl => rfl
      | tail _ h ih => exact ih.trans (orderMatrix_ne_top.mp (ne_top_of_le_ne_top h (hB.le _ _)))
    · obtain ⟨p, hp, -⟩ := hB.walk i j 0 (orderMatrix_eq_zero.mpr hij)
      exact reflTransGen_of_isWalk hp
  · rintro _ ⟨E, hE, rfl⟩
    refine h.2 ⟨fun i j => if (i, j) ∈ E then 0 else ⊤, (isShortestDistanceMatrix_iff
      isDistanceMatrix_orderMatrix).mpr ⟨fun i j => ?_, fun i j hij => ?_⟩, by simp⟩
    · split_ifs with h
      · exact (orderMatrix_eq_zero.mpr ((hE i j).mp (.single h))).le
      · exact le_top
    · rw [orderMatrix_ne_top, ← hE] at hij
      induction hij with
      | refl => exact isTight_self isDistanceMatrix_orderMatrix i
      | tail h h' ih =>
        have h₁ := orderMatrix_eq_zero.mpr ((hE _ _).mp h)
        have h₂ := orderMatrix_eq_zero.mpr ((hE _ _).mp (.single h'))
        have h₃ := orderMatrix_eq_zero.mpr ((hE _ _).mp (h.tail h'))
        exact ih.trans (.single (by simp [h', h₂]) (by simp [h₂])) (by simp [h₁, h₂, h₃])

end Preorder

end Cslib.Algorithms.ShortestPaths
