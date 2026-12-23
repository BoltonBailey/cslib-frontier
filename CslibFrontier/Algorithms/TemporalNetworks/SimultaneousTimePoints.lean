/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.MinimalDispatchability
import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Merging simultaneous time-points

`minimalForm` gives a smallest dispatchable network if no two time-points are forced to be
simultaneous. This file removes that condition: simultaneous time-points are merged first. Every
consistent network then has a smallest dispatchable form (`exists_minimum_dispatchable`).

Two time-points are `simultaneous` if they have the same time in every schedule. A map `f` from the
time-points to those of another network says what is merged, and `merge f D` keeps the least entry
between any two groups. The quotient by `simultaneous` is one choice of `f`. Others can be easier to
compute with. The minimality theorems hold for every `f` that identifies exactly the simultaneous
time-points. For the schedules, `f` can be any map, and to keep a network dispatchable it is enough
that `f` identifies only simultaneous time-points.

Nothing is lost: the schedules of the merged network are those of the original one, each time
belonging to a whole group. And the result is not only the smallest network on the merged
time-points. A dispatchable network that keeps them apart, but has the same schedules, does not have
fewer entries either.

## The proof

The last claim needs that merging keeps a network dispatchable (`isDispatchable_merge`). By
`isDispatchable_iff_hasVeePaths` it is enough to have vee-paths. Take a vee-path of the network
before merging, and a schedule in which its ends are as far apart as its weight. This schedule meets
every arc of the path with equality, and it is also a schedule of the merged network. So every arc
of the path is a least entry between its two groups, and an arc within a group has weight `0`.
Without the arcs within groups, the path is a vee-path of the merged network.

## Relation to the source

[TsamardinosMuscettolaMorris1998] (before Theorem 8, p. 259) collapses two time-points if the
distances between them are `0` in both directions. This file differs as follows.

* The source says that such time-points may be collapsed because they are executed simultaneously.
  `merge` follows its Theorem 7 and the text after it, for a fixed distance of `0`: arcs are
  redirected to one time-point, and only the least of several is kept. The source does not prove
  that collapsing keeps a network dispatchable.
* `simultaneous` is defined by the schedules, not by distances.
* Dispatchability is `IsDispatchable`, after Morris (2016), and not the controller of the source.
* The source says that its result has the minimum number of edges, without comparing it to networks
  that keep simultaneous time-points apart. That comparison and its proof are our own.
* The source finds the time-points to collapse while it finds the components at fixed distances. No
  algorithm and no running time is claimed here. The examples give `f` explicitly.
* Times lie in any linearly ordered commutative group.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.simultaneous`: having the same time in every schedule.
* `Cslib.Algorithms.TemporalNetworks.merge`: the network after merging.

## Main results

* `Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_merge_iff`: the schedules after merging.
* `Cslib.Algorithms.TemporalNetworks.isDispatchable_merge`: merging simultaneous time-points keeps a
  network dispatchable.
* `Cslib.Algorithms.TemporalNetworks.ne_zero_of_close_merge`: after merging, the condition of the
  theorems on `minimalForm` holds.
* `Cslib.Algorithms.TemporalNetworks.ncard_minimalForm_merge_le`: the minimal form of the merged
  network has the fewest entries.
* `Cslib.Algorithms.TemporalNetworks.exists_minimum_dispatchable`: so every consistent network has a
  smallest dispatchable form.

## References

* [Tsamardinos, Muscettola and Morris, *Fast Transformation of Temporal Plans for Efficient
  Execution*][TsamardinosMuscettolaMorris1998], Theorem 7, and
  Theorem 8 and the text before it, p. 259.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths

variable {V W G : Type*} [LinearOrder G]

section Merge

variable [AddCommMonoid G]

/-- Two time-points are *simultaneous* if they have the same time in every schedule. -/
@[expose] def simultaneous (D : V → V → WithTop G) : Setoid V where
  r i j := ∀ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s → s i = s j
  iseqv := ⟨fun _ _ _ => rfl, fun h s hs => (h s hs).symm,
    fun h h' s hs => (h s hs).trans (h' s hs)⟩

/-- Merge the time-points that `f` sends to the same one. An entry of the result is the least one
between the two groups. -/
@[expose] def merge [Fintype V] [DecidableEq W] (f : V → W) (D : V → V → WithTop G) :
    W → W → WithTop G :=
  fun a b => (Finset.univ.filter fun e : V × V => f e.1 = a ∧ f e.2 = b).inf fun e => D e.1 e.2

variable [Fintype V] [DecidableEq W] {f : V → W} {D : V → V → WithTop G}

omit [AddCommMonoid G] in
private theorem merge_le (i j : V) : merge f D (f i) (f j) ≤ D i j :=
  Finset.inf_le (f := fun e : V × V => D e.1 e.2) (b := (i, j)) (by simp)

omit [AddCommMonoid G] in
private theorem exists_eq_merge {a b : W} (h : merge f D a b ≠ ⊤) :
    ∃ i j, f i = a ∧ f j = b ∧ D i j = merge f D a b := by
  have hne : (Finset.univ.filter fun e : V × V => f e.1 = a ∧ f e.2 = b).Nonempty := by
    refine Finset.ne_empty_iff_nonempty.mp fun h0 => ?_
    exact h (by rw [merge, h0, Finset.inf_empty])
  obtain ⟨e, he, h'⟩ := Finset.exists_mem_eq_inf _ hne fun e => D e.1 e.2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact ⟨e.1, e.2, he.1, he.2, h'.symm⟩

/-- **The schedules of a merged network** are those of the original one that give merged time-points
the same time. -/
theorem isFeasiblePotential_merge_iff [IsOrderedAddMonoid G] {t : W → G} :
    (distanceGraph (merge f D)).IsFeasiblePotential (fun _ => True) t ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) (t ∘ f) := by
  simp only [isFeasiblePotential_distanceGraph_iff]
  refine ⟨fun h i j => (h _ _).trans (add_le_add_right (merge_le i j) _), fun h a b => ?_⟩
  by_cases htop : merge f D a b = ⊤
  · simp [htop]
  · obtain ⟨i, j, rfl, rfl, he⟩ := exists_eq_merge htop
    exact he ▸ h i j

omit [AddCommMonoid G] in
/-- Merging does not add entries. -/
theorem ncard_merge_le : {e : W × W | merge f D e.1 e.2 ≠ ⊤}.ncard ≤
    {e : V × V | D e.1 e.2 ≠ ⊤}.ncard := by
  refine (Set.ncard_le_ncard (fun e he => ?_) ((Set.toFinite _).image (Prod.map f f))).trans
    (Set.ncard_image_le (Set.toFinite _))
  obtain ⟨i, j, h₁, h₂, h⟩ := exists_eq_merge he
  exact ⟨(i, j), h.trans_ne he, Prod.ext h₁ h₂⟩

end Merge

section Results

variable [AddCommGroup G] [IsOrderedAddMonoid G] [Fintype V] [DecidableEq W] {f : V → W}
  {D E : V → V → WithTop G}

/-- A walk that a schedule meets with equality is still one after merging, without the arcs between
merged time-points. -/
private theorem exists_isWalk_merge {t : W → G}
    (ht : (distanceGraph (merge f E)).IsFeasiblePotential (fun _ => True) t) {y : V} :
    ∀ {p} {x : V}, (distanceGraph E).IsWalk (fun _ => True) x y p →
      t (f y) = t (f x) + (distanceGraph E).walkWeight p →
      ∃ q, (distanceGraph (merge f E)).IsWalk (fun _ => True) (f x) (f y) q ∧
        (distanceGraph (merge f E)).walkWeight q = (distanceGraph E).walkWeight p ∧
        ∀ P : G → Prop, (∀ a ∈ p, P ((distanceGraph E).weight a)) →
          ∀ a ∈ q, P ((distanceGraph (merge f E)).weight a)
  | [], x, h, _ => by
    obtain rfl : x = y := h
    exact ⟨[], rfl, by simp, by simp⟩
  | a :: p, _, ⟨hx, _, h⟩, he => by
    subst hx
    have hs := isFeasiblePotential_merge_iff.mp ht
    have h₁ : t (f a.val.2) ≤ t (f a.val.1) + (distanceGraph E).weight a := hs a trivial
    have h₂ : t (f y) ≤ t (f a.val.2) + (distanceGraph E).walkWeight p := hs.le_add_walkWeight h
    change t (f y) = t (f a.val.1) + _ at he
    rw [ArcGraph.walkWeight_cons] at he
    have e₁ : t (f a.val.2) = t (f a.val.1) + (distanceGraph E).weight a := by
      refine le_antisymm h₁ ?_
      rwa [he, ← add_assoc, add_le_add_iff_right] at h₂
    obtain ⟨q, hq, hw, hP⟩ := exists_isWalk_merge ht h (he.trans <| by
      rw [← add_assoc]; exact congrArg (· + _) e₁.symm)
    change ∃ q', (distanceGraph (merge f E)).IsWalk _ (f a.val.1) _ q' ∧ _
    by_cases hf : f a.val.1 = f a.val.2
    · rw [hf] at e₁ ⊢
      exact ⟨q, hq, by rw [ArcGraph.walkWeight_cons, hw, left_eq_add.mp e₁, zero_add],
        fun P h => hP P fun b hb => h b (.tail _ hb)⟩
    · have hle := merge_le (f := f) (D := E) a.val.1 a.val.2
      have hne := ne_top_of_le_ne_top a.property hle
      let b : {e : W × W // merge f E e.1 e.2 ≠ ⊤} := ⟨(f a.val.1, f a.val.2), hne⟩
      have hb : (distanceGraph (merge f E)).weight b = (distanceGraph E).weight a := by
        refine le_antisymm ?_ ?_
        · have h₁ := coe_distanceGraph_weight _ b
          have h₂ := coe_distanceGraph_weight _ a
          exact_mod_cast h₁.trans_le (hle.trans_eq h₂.symm)
        · have : t (f a.val.2) ≤ t (f a.val.1) + (distanceGraph (merge f E)).weight b :=
            ht b trivial
          grind
      refine ⟨b :: q, ⟨rfl, trivial, hq⟩, by rw [ArcGraph.walkWeight_cons,
        ArcGraph.walkWeight_cons, hb, hw], fun P h => ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp] at h ⊢
      exact ⟨hb ▸ h.1, hP P h.2⟩

omit [AddCommGroup G] [IsOrderedAddMonoid G] in
/-- A walk between two time-points of a merged network joins values of `f`. -/
private theorem exists_apply_eq_of_isWalk {a b : W} {r}
    (hr : (distanceGraph (merge f E)).IsWalk (fun _ => True) a b r) (hab : a ≠ b) :
    (∃ i, f i = a) ∧ ∃ j, f j = b := by
  constructor
  · rcases r with _ | ⟨e, r⟩
    · exact absurd hr hab
    · obtain ⟨i, -, hi, -⟩ := exists_eq_merge e.property
      exact ⟨i, hi.trans hr.1⟩
  · rcases r.eq_nil_or_concat with rfl | ⟨r, e, rfl⟩
    · exact absurd hr hab
    · obtain ⟨-, j, -, hj, -⟩ := exists_eq_merge e.property
      rw [List.concat_eq_append, ArcGraph.isWalk_append] at hr
      obtain ⟨-, -, -, -, he⟩ := hr
      exact ⟨j, hj.trans he⟩

omit [IsOrderedAddMonoid G] [Fintype V] [DecidableEq W] in
/-- Every schedule comes from times for the merged time-points. -/
private theorem exists_comp_eq {s : V → G} (hf : ∀ i j, f i = f j → simultaneous D i j)
    (hs : (distanceGraph D).IsFeasiblePotential (fun _ => True) s) : ∃ t : W → G, t ∘ f = s :=
  ⟨Function.extend f s 0, funext fun i =>
    Function.FactorsThrough.extend_apply (fun i j h => hf i j h s hs) 0 i⟩

/-- **Merging simultaneous time-points keeps a network dispatchable.** -/
theorem isDispatchable_merge [Finite W] (hE : IsDispatchable E)
    (hf : ∀ i j, f i = f j → simultaneous E i j) : IsDispatchable (merge f E) := by
  classical
  have hks : ∀ v : V, v ∈ Finset.univ.toList := by simp
  have lift : ∀ {s}, (distanceGraph E).IsFeasiblePotential (fun _ => True) s → ∃ t : W → G,
      (distanceGraph (merge f E)).IsFeasiblePotential (fun _ => True) t ∧ ∀ i, t (f i) = s i :=
    fun {s} hs => by
      obtain ⟨t, rfl⟩ := exists_comp_eq hf hs
      exact ⟨t, isFeasiblePotential_merge_iff.mpr hs, fun _ => rfl⟩
  obtain ⟨s₀, l, -, hl, hall⟩ := hE 0 [] ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  have hs₀ := isFeasiblePotential_distanceGraph_iff.mpr
    fun i j => hl.le_add i (hall i) j (hall j)
  rw [isDispatchable_iff_hasVeePaths] at hE ⊢
  rintro a b ⟨r, hr⟩
  rcases subsingleton_or_nontrivial G with hG | hG
  · exact ⟨[], r, hr, by simp, fun _ _ => (Subsingleton.elim _ _).le,
      fun _ _ => (Subsingleton.elim _ _).le⟩
  by_cases hab : a = b
  · subst hab
    obtain ⟨t, ht, -⟩ := lift hs₀
    exact ⟨[], [], rfl, by simp, by simp, fun r hr => by simpa using ht.walkWeight_nonneg hr⟩
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := exists_apply_eq_of_isWalk hr hab
  have hij : i ≠ j := fun h => hab (congrArg f h)
  obtain ⟨E', h⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp ⟨s₀, hs₀⟩
  cases hw : E' i j with
  | top =>
    -- the difference would be unbounded, but the walk bounds it
    obtain ⟨ε, hε⟩ := exists_zero_lt (α := G)
    obtain ⟨s, hs, hle⟩ := exists_isFeasiblePotential_add_le_of_close_eq_inr hks h hij
      (b := (distanceGraph (merge f E)).walkWeight r + ε) (by simp [hw])
    obtain ⟨t, ht, hts⟩ := lift hs
    have := ht.le_add_walkWeight hr
    rw [hts, hts] at this
    grind
  | coe w =>
    obtain ⟨r', hr', rfl⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr h hw
    obtain ⟨p, q, hpq, hp, hq, hmin⟩ := hE i j ⟨r', hr'⟩
    obtain ⟨s, hs, hsw⟩ := exists_isFeasiblePotential_eq_add_of_close_eq_inr hks h hij hw
    obtain ⟨t, ht, hts⟩ := lift hs
    obtain ⟨v, hp', hq'⟩ := ArcGraph.isWalk_append.mp hpq
    have h₁ := hs.le_add_walkWeight hp'
    have h₂ := hs.le_add_walkWeight hq'
    have h₃ := hmin r' hr'
    rw [ArcGraph.walkWeight_append] at h₃
    obtain ⟨p', hp₁, hp₂, hp₃⟩ := exists_isWalk_merge ht hp' (by rw [hts, hts]; grind)
    obtain ⟨q', hq₁, hq₂, hq₃⟩ := exists_isWalk_merge ht hq' (by rw [hts, hts]; grind)
    refine ⟨p', q', hp₁.append hq₁, hp₃ (· < 0) hp, hq₃ (0 ≤ ·) hq, fun r hr => ?_⟩
    have := ht.le_add_walkWeight hr
    rw [hts, hts] at this
    rw [ArcGraph.walkWeight_append, hp₂, hq₂]
    grind

variable {C : W → W → WithTop G} {ks : List W}

/-- **After merging, no two time-points are forced to be simultaneous.** This is the hypothesis of
the theorems on `minimalForm`. -/
theorem ne_zero_of_close_merge (hf : ∀ i j, simultaneous D i j ↔ f i = f j)
    (h : close (merge f D) ks = .inr C) {a b : W} (hab : a ≠ b) (h₀ : C a b = 0) :
    C b a ≠ 0 := by
  intro h₁
  obtain ⟨r, hr, -⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr h (w := 0) h₀
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := exists_apply_eq_of_isWalk hr hab
  refine hab ((hf i j).mp fun s hs => ?_)
  obtain ⟨t, rfl⟩ := exists_comp_eq (fun i j => (hf i j).mpr) hs
  have ht := isFeasiblePotential_distanceGraph_iff.mp <|
    (isFeasiblePotential_iff_of_close_eq_inr h).mpr (isFeasiblePotential_merge_iff.mpr hs)
  have e₁ := ht (f i) (f j)
  have e₂ := ht (f j) (f i)
  rw [h₀, add_zero] at e₁
  rw [h₁, add_zero] at e₂
  exact le_antisymm (by exact_mod_cast e₂) (by exact_mod_cast e₁)

/-- No equivalent dispatchable network on the merged time-points has fewer entries. If `G` is
trivial, all time-points are simultaneous and no entry is left. -/
private theorem ncard_minimalForm_le_of_merge [Fintype W] {E : W → W → WithTop G}
    (hf : ∀ i j, simultaneous D i j ↔ f i = f j) (hks : ∀ a, a ∈ ks)
    (h : close (merge f D) ks = .inr C) (hE : IsDispatchable E)
    (hs : ∀ t, (distanceGraph E).IsFeasiblePotential (fun _ => True) t ↔
      (distanceGraph (merge f D)).IsFeasiblePotential (fun _ => True) t) :
    {e : W × W | minimalForm C e.1 e.2 ≠ ⊤}.ncard ≤ {e : W × W | E e.1 e.2 ≠ ⊤}.ncard := by
  rcases subsingleton_or_nontrivial G with hG | hG
  · have key : ∀ a b, a ≠ b → C a b = ⊤ := fun a b hab => by
      by_contra hne
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hne
      obtain ⟨r, hr, -⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr h hw.symm
      obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := exists_apply_eq_of_isWalk hr hab
      exact hab ((hf i j).mp fun s _ => Subsingleton.elim _ _)
    have h₀ : {e : W × W | minimalForm C e.1 e.2 ≠ ⊤} = ∅ := by
      ext ⟨a, b⟩
      by_cases hab : a = b <;>
        simp [minimalForm, removeDominated, contractFixed, IsAdjacent, AtFixedDistance, key, hab]
    simp [h₀]
  · exact ncard_minimalForm_le hks h (fun _ _ => ne_zero_of_close_merge hf h) hE hs

/-- **Merging and minimizing gives a smallest network.** No dispatchable network with the schedules
of `D` has fewer entries, not even one that keeps the simultaneous time-points apart. -/
theorem ncard_minimalForm_merge_le [Fintype W]
    (hf : ∀ i j, simultaneous D i j ↔ f i = f j) (hks : ∀ a, a ∈ ks)
    (h : close (merge f D) ks = .inr C) (hE : IsDispatchable E)
    (hs : ∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    {e : W × W | minimalForm C e.1 e.2 ≠ ⊤}.ncard ≤ {e : V × V | E e.1 e.2 ≠ ⊤}.ncard :=
  (ncard_minimalForm_le_of_merge hf hks h
    (isDispatchable_merge hE fun i j hij s h => (hf i j).mpr hij s ((hs s).mp h)) fun t => by
      rw [isFeasiblePotential_merge_iff, isFeasiblePotential_merge_iff, hs]).trans ncard_merge_le

omit [Fintype V] in
/-- **Every consistent network has a smallest dispatchable form, once simultaneous time-points are
merged.** No equivalent dispatchable network has fewer entries, whether it is on the merged
time-points or on the original ones. -/
theorem exists_minimum_dispatchable [Finite V]
    (hD : ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s) :
    ∃ N : Quotient (simultaneous D) → Quotient (simultaneous D) → WithTop G,
      (∀ t, (distanceGraph N).IsFeasiblePotential (fun _ => True) t ↔
        (distanceGraph D).IsFeasiblePotential (fun _ => True) (t ∘ Quotient.mk _)) ∧
      IsDispatchable N ∧
      (∀ E : Quotient (simultaneous D) → Quotient (simultaneous D) → WithTop G, IsDispatchable E →
        (∀ t, (distanceGraph E).IsFeasiblePotential (fun _ => True) t ↔
          (distanceGraph D).IsFeasiblePotential (fun _ => True) (t ∘ Quotient.mk _)) →
        {e : Quotient (simultaneous D) × Quotient (simultaneous D) | N e.1 e.2 ≠ ⊤}.ncard ≤
          {e : Quotient (simultaneous D) × Quotient (simultaneous D) | E e.1 e.2 ≠ ⊤}.ncard) ∧
      ∀ E : V → V → WithTop G, IsDispatchable E →
        (∀ s, (distanceGraph E).IsFeasiblePotential (fun _ => True) s ↔
          (distanceGraph D).IsFeasiblePotential (fun _ => True) s) →
        {e : Quotient (simultaneous D) × Quotient (simultaneous D) | N e.1 e.2 ≠ ⊤}.ncard ≤
          {e : V × V | E e.1 e.2 ≠ ⊤}.ncard := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (Quotient (simultaneous D))
  have hks : ∀ a : Quotient (simultaneous D), a ∈ Finset.univ.toList := by simp
  have hf : ∀ i j, simultaneous D i j ↔ Quotient.mk (simultaneous D) i = Quotient.mk _ j :=
    fun _ _ => Quotient.eq.symm
  obtain ⟨s, hs⟩ := hD
  obtain ⟨t, rfl⟩ := exists_comp_eq (fun i j => (hf i j).mpr) hs
  obtain ⟨C, h⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp
    ⟨t, isFeasiblePotential_merge_iff.mpr hs⟩
  have hz := fun a b => ne_zero_of_close_merge (a := a) (b := b) hf h
  exact ⟨minimalForm C, fun t => (isFeasiblePotential_minimalForm_iff hks h hz).trans
    isFeasiblePotential_merge_iff, isDispatchable_minimalForm hks h hz,
    fun E hE he => ncard_minimalForm_le_of_merge hf hks h hE fun t =>
      (he t).trans isFeasiblePotential_merge_iff.symm,
    fun E hE he => ncard_minimalForm_merge_le hf hks h hE he⟩

end Results

/-! ### Examples -/

/-- `1` and `2` are simultaneous, and at most `1` after `0`. -/
private def pair : Fin 3 → Fin 3 → WithTop ℤ := ![![⊤, (1 : ℤ), ⊤], ![⊤, ⊤, 0], ![⊤, 0, ⊤]]

/-- Merge `1` and `2`. -/
private def mergePair : Fin 3 → Fin 2 := ![0, 1, 1]

private theorem simultaneous_pair (i j : Fin 3) :
    simultaneous pair i j ↔ mergePair i = mergePair j := by
  constructor
  · intro h
    have := h ![0, 1, 1] (isFeasiblePotential_distanceGraph_iff.mpr (by decide +kernel))
    clear h
    revert i j
    decide
  · intro h s hs
    have h₁ := isFeasiblePotential_distanceGraph_iff.mp hs 1 2
    have h₂ := isFeasiblePotential_distanceGraph_iff.mp hs 2 1
    simp only [pair, Matrix.cons_val, add_zero, WithTop.coe_le_coe] at h₁ h₂
    have := le_antisymm h₁ h₂
    fin_cases i <;> fin_cases j <;> simp_all [mergePair]

/-- One entry remains, the deadline of the merged time-point. The original network has three. -/
private example : (∀ i j, simultaneous pair i j ↔ mergePair i = mergePair j) ∧
    close (merge mergePair pair) [0, 1] = .inr ![![⊤, (1 : ℤ)], ![⊤, 0]] ∧
    minimalForm ![![⊤, (1 : ℤ)], ![⊤, 0]] = (![![⊤, (1 : ℤ)], ![⊤, ⊤]] : _ → _ → WithTop ℤ) :=
  ⟨simultaneous_pair, Sum.getRight?_eq_some_iff.mp (by decide +kernel), by decide +kernel⟩

/-- `1` comes between `3` and `5` after `0`. -/
private def window : Fin 2 → Fin 2 → WithTop ℤ := ![![⊤, (5 : ℤ)], ![(-3 : ℤ), ⊤]]

/-- **Time-points that are not simultaneous must not be merged**: here no schedule is left. -/
private example : (∃ s, (distanceGraph window).IsFeasiblePotential (fun _ => True) s) ∧
    ¬ ∃ t, (distanceGraph (merge (fun _ => (0 : Fin 1)) window)).IsFeasiblePotential
      (fun _ => True) t := by
  refine ⟨⟨![0, 3], isFeasiblePotential_distanceGraph_iff.mpr (by decide +kernel)⟩,
    fun ⟨t, h⟩ => ?_⟩
  have := isFeasiblePotential_distanceGraph_iff.mp (isFeasiblePotential_merge_iff.mp h) 1 0
  simp only [window, Function.comp, Matrix.cons_val] at this
  norm_cast at this
  omega

end Cslib.Algorithms.TemporalNetworks
