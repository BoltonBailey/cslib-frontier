/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The minimal network of a simple temporal network

Closing the distance matrix `D` of a consistent simple temporal network under path consistency
(`close`) gives a matrix `D'` with the same schedules
(`isFeasiblePotential_iff_of_close_eq_inr`). This file proves that `D'` answers questions about
those schedules directly, when the pivots include every time-point:

* times for some of the time-points that meet the entries of `D'` among them extend to a whole
  schedule (`exists_isFeasiblePotential_eqOn_of_close_eq_inr`), so a schedule can be built one
  time-point at a time, in any order, without backtracking;
* for `i ≠ j`, the differences `s j - s i` over all schedules `s` are exactly the `d` with
  `-D' j i ≤ d ≤ D' i j` (`exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr`), where an
  entry `⊤` leaves its side unbounded;
* so no off-diagonal entry can be lowered without losing a schedule: `D'` is the minimal network
  (`le_of_forall_isFeasiblePotential_of_close_eq_inr`).

These are Theorem 3.3 and Corollaries 3.4 and 3.5 of [DechterMeiriPearl1991]. The extension
step is the source's: the values allowed for a new time-point lie between a largest lower bound
and a smallest upper bound, and the triangle inequality puts the first below the second. That
closing keeps every schedule needs no walks, because one round already does: `s j ≤ s k + D k j`
and `s k ≤ s i + D i k` give `s j ≤ s i + (D i k + D k j)`.

## Differences from the source

* Times lie in any linearly ordered commutative group rather than the reals, so integer bounds
  have integer schedules. Subtraction is needed: over the nonpositive integers, the single
  constraint `t 0 ≤ t 1 - 1` does not let `t 0 = 0` extend to `t 1`. Equivalence needs only a
  linearly ordered commutative monoid, and holds for any list of pivots.
* The source starts from a consistent network and its shortest path lengths `d i j`. Here the
  hypothesis is that path consistency through every time-point returns `D'`, which holds for some
  `D'` exactly when the network is consistent (`exists_isFeasiblePotential_iff_close_eq_inr`).
  That the entries of `D'` are shortest path lengths is not stated.
* Entries may be `⊤`, where there is no path and so no constraint.
* `close` does not reset the diagonal to `0`, so a diagonal entry of `D'` can be positive or `⊤`.
  With every time-point a pivot it is never negative, so it constrains nothing. Decomposability and
  equivalence allow for it, but tightness and minimality are false on the diagonal and are stated
  for `i ≠ j`.
* Minimality compares `D'` with every distance matrix that all schedules meet, not only with those
  that have the same schedules. A matrix gives each pair one interval, where the source's networks
  may give several.
* There is no reference time-point `X₀`, fixed at time `0`, and so no unary constraints. Fixing any
  one time-point `i` at any time `a` plays that role.
* The set of time-points already placed may be empty, and need not contain a reference point.

## Main results

* `Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_iff_of_close_eq_inr`: a closed matrix has
  the schedules of the original.
* `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_eqOn_of_close_eq_inr`:
  decomposability.
* `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr`: the
  feasible differences between two time-points.
* `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_eq_add_of_close_eq_inr`,
  `Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_add_le_of_close_eq_inr`: a finite
  entry is attained, and an entry `⊤` leaves the difference unbounded.
* `Cslib.Algorithms.TemporalNetworks.le_of_forall_isFeasiblePotential_of_close_eq_inr`: the closed
  matrix is the minimal network.

## References

* [Dechter, Meiri and Pearl, *Temporal constraint networks*][DechterMeiriPearl1991], Section 3:
  Theorem 3.3 and Corollaries 3.4 and 3.5; Appendix A: proof of Corollary 3.5.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V G : Type*}

/-! ### Closing keeps the schedules -/

section Equivalence

variable [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A round keeps every schedule. -/
private theorem le_add_relax {D : V → V → WithTop G} {s : V → G}
    (hs : ∀ i j, (s j : WithTop G) ≤ s i + D i j) (k i j : V) :
    (s j : WithTop G) ≤ s i + relax D k i j := by
  rcases min_choice (D i j) (D i k + D k j) with e | e <;> rw [relax, e]
  · exact hs i j
  · rw [← add_assoc]
    exact (hs k j).trans (add_le_add_left (hs i k) _)

private theorem le_add_of_close {D' : V → V → WithTop G} {s : V → G} :
    ∀ {ks : List V} {D : V → V → WithTop G}, close D ks = .inr D' →
      (∀ i j, (s j : WithTop G) ≤ s i + D i j) → ∀ i j, (s j : WithTop G) ≤ s i + D' i j
  | [], D, h, hs => by
    obtain rfl : D = D' := by simpa [close, closeWith] using h
    exact hs
  | k :: ks, D, h, hs => by
    rw [close, closeWith] at h
    split_ifs at h
    exact le_add_of_close h (le_add_relax hs k)

/-- **Closing keeps the schedules**: a closed matrix and the original have the same ones. The
pivots need not include every time-point. [DechterMeiriPearl1991] notes this for shortest path
lengths (pp. 69, 71). -/
theorem isFeasiblePotential_iff_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {s : V → G} :
    (distanceGraph D').IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  simp only [isFeasiblePotential_distanceGraph_iff]
  exact ⟨fun hs i j => (hs i j).trans (add_le_add_right (le_of_close_eq_inr h i j) _),
    le_add_of_close h⟩

end Equivalence

/-! ### Extending partial schedules -/

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A matrix closed under the triangle inequality has no negative diagonal entry. -/
private theorem zero_le_diag {D : V → V → WithTop G} (hD : ∀ i j k, D i j ≤ D i k + D k j)
    (i : V) : 0 ≤ D i i := by
  have h := hD i i i
  cases hi : D i i with
  | top => exact le_top
  | coe w =>
    rw [hi] at h
    norm_cast at h ⊢
    exact (le_add_iff_nonneg_left w).mp h

/-- One more time-point: a value for `k` that meets every entry between `k` and `A`. -/
private theorem exists_value {D : V → V → WithTop G} (hD : ∀ i j k, D i j ≤ D i k + D k j)
    {A : Set V} (hA : A.Finite) {s : V → G}
    (hs : ∀ i ∈ A, ∀ j ∈ A, (s j : WithTop G) ≤ s i + D i j) (k : V) :
    ∃ v : G, (∀ i ∈ A, (v : WithTop G) ≤ s i + D i k) ∧
      ∀ j ∈ A, (s j : WithTop G) ≤ v + D k j := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Set.exists_min_image A (fun i => (s i : WithTop G) + D i k) hA hne
  cases hv : (s i₀ : WithTop G) + D i₀ k with
  | coe v =>
    refine ⟨v, fun i hi => hv ▸ hmin i hi, fun j hj => ?_⟩
    rw [← hv, add_assoc]
    exact (hs i₀ hi₀ j hj).trans (add_le_add_right (hD i₀ j k) _)
  | top =>
    obtain ⟨j₀, -, hmax⟩ := Set.exists_max_image A (fun j => s j - (D k j).untopD 0) hA hne
    refine ⟨s j₀ - (D k j₀).untopD 0, fun i hi => ?_, fun j hj => ?_⟩
    · have : (s i : WithTop G) + D i k = ⊤ := top_le_iff.mp (hv ▸ hmin i hi)
      exact this ▸ le_top
    · have := hmax j hj
      cases hw : D k j with
      | top => simp
      | coe w =>
        rw [hw, WithTop.untopD_coe] at this
        exact_mod_cast sub_le_iff_le_add.mp this

/-- **Decomposability** ([DechterMeiriPearl1991], Theorem 3.3, pp. 69-70): times `t` for a set `S`
of time-points that meet the closed entries within `S` extend to a schedule of the original
network.

The values of `t` outside `S` are ignored, and `S` may be empty. Diagonal entries need no check,
since a closed one is never negative. The pivots must include every
time-point: a path through one that is missing can rule out an extension that no entry within `S`
rules out. They make `V` finite. The source's times are real and its proof takes `S` nonempty; its
networks also fix a reference time-point at `0`, which here is one more member of `S`. -/
theorem exists_isFeasiblePotential_eqOn_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') {S : Set V} {t : V → G}
    (ht : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (t j : WithTop G) ≤ t i + D' i j) :
    ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ Set.EqOn s t S := by
  classical
  have := Fintype.ofList ks hks
  have hD : ∀ i j k, D' i j ≤ D' i k + D' k j := fun i j k => le_add_of_close_eq_inr h (hks k) i j
  suffices ∀ U : Finset V, ∃ s : V → G, Set.EqOn s t S ∧
      ∀ i ∈ S ∪ U, ∀ j ∈ S ∪ U, (s j : WithTop G) ≤ s i + D' i j by
    obtain ⟨s, hst, hs⟩ := this Finset.univ
    refine ⟨s, (isFeasiblePotential_iff_of_close_eq_inr h).mp ?_, hst⟩
    exact isFeasiblePotential_distanceGraph_iff.mpr fun i j => hs i (by simp) j (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨t, fun _ _ => rfl, fun i hi j hj => ?_⟩
    rw [Finset.coe_empty, Set.union_empty] at hi hj
    rcases eq_or_ne i j with rfl | hij
    · exact le_add_of_nonneg_right (zero_le_diag hD i)
    · exact ht i hi j hj hij
  | insert k U _ ih =>
    obtain ⟨s, hst, hs⟩ := ih
    rw [Finset.coe_insert, Set.union_insert]
    by_cases hk : k ∈ S ∪ U
    · exact ⟨s, hst, by rwa [Set.insert_eq_of_mem hk]⟩
    obtain ⟨v, hin, hout⟩ := exists_value hD (Set.toFinite _) hs k
    have hne : ∀ i ∈ S ∪ (U : Set V), i ≠ k := fun i hi e => hk (e ▸ hi)
    refine ⟨Function.update s k v, fun i hi => ?_, ?_⟩
    · rw [Function.update_of_ne (hne i (.inl hi)), hst hi]
    · rintro i (rfl | hi) j (rfl | hj)
      · exact le_add_of_nonneg_right (zero_le_diag hD _)
      · simpa [hne j hj] using hout j hj
      · simpa [hne i hi] using hin i hi
      · simpa [hne i hi, hne j hj] using hs i hi j hj

/-! ### The entries are tight -/

/-- **Feasible differences** ([DechterMeiriPearl1991], Corollaries 3.4 and 3.5, p. 71 and
Appendix A): with `i` at any time `a`, some schedule puts `j` at `a + d` exactly when
`-D' j i ≤ d ≤ D' i j`. An entry `⊤` leaves its side unbounded.

With `i` the reference time-point and `a = 0`, this is Corollary 3.4: the feasible values of `X_j`
are `[-d_{j0}, d_{0j}]`. For arbitrary `i`, Appendix A proves that every such `d` is
feasible, which gives Corollary 3.5.

It fails for `i = j`, where only `d = 0` is feasible but the closed entry `D' i i` can be
positive. -/
theorem exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr {D D' : V → V → WithTop G}
    {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') {i j : V} (hij : i ≠ j)
    (a d : G) :
    (∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s i = a ∧ s j = a + d) ↔
      (d : WithTop G) ≤ D' i j ∧ ((-d : G) : WithTop G) ≤ D' j i := by
  constructor
  · rintro ⟨s, hs, hi, hj⟩
    rw [← isFeasiblePotential_iff_of_close_eq_inr h, isFeasiblePotential_distanceGraph_iff] at hs
    have h₁ := hs i j
    have h₂ := hs j i
    rw [hi, hj] at h₁ h₂
    refine ⟨WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := a)) (by exact_mod_cast h₁),
      WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := a + d)) ?_⟩
    rwa [← WithTop.coe_add, add_neg_cancel_right]
  · rintro ⟨h₁, h₂⟩
    classical
    obtain ⟨s, hs, hst⟩ := exists_isFeasiblePotential_eqOn_of_close_eq_inr hks h (S := {i, j})
      (t := fun v => if v = i then a else a + d) (by
        rintro x (rfl | rfl) y (rfl | rfl) hxy
        · exact absurd rfl hxy
        · simpa [hij.symm] using add_le_add_right h₁ (a : WithTop G)
        · have := add_le_add_right h₂ ((a + d : G) : WithTop G)
          rw [← WithTop.coe_add, add_neg_cancel_right] at this
          simpa [hij.symm] using this
        · exact absurd rfl hxy)
    refine ⟨s, hs, ?_, ?_⟩
    · simpa using hst (Set.mem_insert i {j})
    · simpa [hij.symm] using hst (Set.mem_insert_of_mem i rfl)

/-- Any `b` within an off-diagonal closed entry is reached: some schedule puts `j` at least `b`
after `i`. For an entry `⊤` that is every `b`, so the difference has no upper bound. -/
theorem exists_isFeasiblePotential_add_le_of_close_eq_inr {D D' : V → V → WithTop G}
    {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') {i j : V} (hij : i ≠ j)
    {b : G} (hb : (b : WithTop G) ≤ D' i j) :
    ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s i + b ≤ s j := by
  have key : ∃ d, b ≤ d ∧ (d : WithTop G) ≤ D' i j ∧ ((-d : G) : WithTop G) ≤ D' j i := by
    cases hw : D' j i with
    | top => exact ⟨b, le_rfl, hb, le_top⟩
    | coe w =>
      refine ⟨max b (-w), le_max_left _ _, ?_, by exact_mod_cast neg_le.mp (le_max_right b (-w))⟩
      rw [WithTop.coe_max]
      refine max_le hb ?_
      have hD : ∀ i j k, D' i j ≤ D' i k + D' k j :=
        fun i j k => le_add_of_close_eq_inr h (hks k) i j
      have := (zero_le_diag hD i).trans (hD i i j)
      refine WithTop.le_of_add_le_add_right (WithTop.coe_ne_top (a := w)) ?_
      rwa [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, ← hw]
  obtain ⟨d, hbd, hd⟩ := key
  obtain ⟨s, hs, hi, hj⟩ :=
    (exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr hks h hij 0 d).mpr hd
  exact ⟨s, hs, by simpa [hi, hj] using hbd⟩

/-- **Closed entries are tight**: a finite off-diagonal entry is attained with equality by some
schedule. This is the upper endpoint of the interval in [DechterMeiriPearl1991], Corollary 3.5
(p. 71). -/
theorem exists_isFeasiblePotential_eq_add_of_close_eq_inr {D D' : V → V → WithTop G}
    {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') {i j : V} (hij : i ≠ j)
    {w : G} (hw : D' i j = w) :
    ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s j = s i + w := by
  obtain ⟨s, hs, hle⟩ := exists_isFeasiblePotential_add_le_of_close_eq_inr hks h hij hw.ge
  refine ⟨s, hs, le_antisymm ?_ hle⟩
  have := isFeasiblePotential_distanceGraph_iff.mp
    ((isFeasiblePotential_iff_of_close_eq_inr h).mpr hs) i j
  rw [hw] at this
  exact_mod_cast this

/-- **The closed matrix is the minimal network** ([DechterMeiriPearl1991], Corollary 3.5, p. 71):
off the diagonal, it lies below every matrix `M` that all schedules of the original network meet.

The source compares only networks with the same schedules, of which the closed matrix is one
(`isFeasiblePotential_iff_of_close_eq_inr`); there `M_{ij}` is the interval `[-d_{ji}, d_{ij}]`,
and one interval contains another exactly when both of its entries are at least the other's. The
source's networks may also allow several disjoint closed intervals for a pair of time-points; `M`
allows one. Over the reals that case follows from
`exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr`: finitely many such intervals that cover
the interval of feasible differences have one that contains it. Over the integers it fails, since
`[1, 2]` and `[3, 4]` cover the integers from `1` to `4`.

On the diagonal the statement is false: every schedule meets a diagonal of `0`, but `close` can
leave a positive entry there. `G` must be nontrivial for an entry `⊤`: if `0` is the only time,
then a constraint `0` constrains no more than `⊤`. -/
theorem le_of_forall_isFeasiblePotential_of_close_eq_inr [Nontrivial G]
    {D D' M : V → V → WithTop G} {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D')
    (hM : ∀ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph M).IsFeasiblePotential (fun _ => True) s)
    {i j : V} (hij : i ≠ j) : D' i j ≤ M i j := by
  by_contra! hlt
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
  rw [← hm] at hlt
  obtain ⟨b, hmb, hb⟩ : ∃ b : G, m < b ∧ (b : WithTop G) ≤ D' i j := by
    cases hw : D' i j with
    | top => exact (exists_gt m).imp fun b hb => ⟨hb, le_top⟩
    | coe w => exact ⟨w, by rw [hw] at hlt; exact_mod_cast hlt, le_rfl⟩
  obtain ⟨s, hs, hle⟩ := exists_isFeasiblePotential_add_le_of_close_eq_inr hks h hij hb
  have := isFeasiblePotential_distanceGraph_iff.mp (hM s hs) i j
  rw [← hm] at this
  norm_cast at this
  exact absurd (le_of_add_le_add_left (hle.trans this)) (not_le.mpr hmb)

/-! ### Boundary cases

Three time-points with `t 1 ≤ t 0 + 5` and `t 0 ≤ t 1 - 3`, the third unconstrained. Closing leaves
`2` on two diagonal entries and `⊤` on the last. -/

private def three : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![⊤, 5, ⊤], ![((-3 : ℤ) : WithTop ℤ), ⊤, ⊤], ![⊤, ⊤, ⊤]]

private def threeClosed : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![2, 5, ⊤], ![((-3 : ℤ) : WithTop ℤ), 2, ⊤], ![⊤, ⊤, ⊤]]

private theorem close_three : close three [0, 1, 2] = .inr threeClosed :=
  Sum.getRight?_eq_some_iff.mp (by decide)

/-! With no time placed yet, decomposability gives a schedule. -/

private example : ∃ s, (distanceGraph three).IsFeasiblePotential (fun _ => True) s :=
  (exists_isFeasiblePotential_eqOn_of_close_eq_inr (by decide) close_three (S := ∅) (t := 0)
    (by simp)).imp fun _ h => h.1

/-! An entry `⊤`: the third time-point can be as late as we like. -/

private example (b : ℤ) :
    ∃ s, (distanceGraph three).IsFeasiblePotential (fun _ => True) s ∧ s 0 + b ≤ s 2 :=
  exists_isFeasiblePotential_add_le_of_close_eq_inr (by decide) close_three (by decide) le_top

/-! On the diagonal, `d = 1` meets both bounds but is not a difference `s 0 - s 0`. -/

private example : ((1 : ℤ) : WithTop ℤ) ≤ threeClosed 0 0 ∧ ((-1 : ℤ) : WithTop ℤ) ≤ threeClosed 0 0
    ∧ ¬ ∃ s : Fin 3 → ℤ, s 0 = 0 ∧ s 0 = 0 + 1 :=
  ⟨by decide, by decide, by rintro ⟨s, h, h'⟩; omega⟩

/-! On the diagonal, the closed entry `2` is above the entry `0`, which every schedule meets. -/

private example : ∃ M, (∀ s, (distanceGraph three).IsFeasiblePotential (fun _ => True) s →
    (distanceGraph M).IsFeasiblePotential (fun _ => True) s) ∧ ¬ threeClosed 0 0 ≤ M 0 0 := by
  refine ⟨fun i j => if i = j then 0 else ⊤, fun s _ => ?_, by decide⟩
  rw [isFeasiblePotential_distanceGraph_iff]
  intro i j
  by_cases hij : i = j <;> simp [hij]

/-! In the trivial group, `⊤` is closed but not below the entry `0`, which every schedule meets. -/

private example [Subsingleton G] : ∃ D M : Fin 2 → Fin 2 → WithTop G,
    close D [0, 1] = .inr D ∧ (∀ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph M).IsFeasiblePotential (fun _ => True) s) ∧ ¬ D 0 1 ≤ M 0 1 := by
  refine ⟨fun _ _ => ⊤, fun _ _ => 0, ?_, fun s _ => ?_, ?_⟩
  · simp [close, closeWith, funext_iff, relax]
  · exact fun _ _ => (Subsingleton.elim _ _).le
  · simp

/-! Without the middle time-point `1` among the pivots, `t 0 = 0` and `t 2 = 5` meet every entry
between them but do not extend, because the path through `1` has weight `2`. -/

private example : ∃ D : Fin 3 → Fin 3 → WithTop ℤ, ∃ t : Fin 3 → ℤ,
    close D [0, 2] = .inr D ∧ (∀ i ∈ ({0, 2} : Set (Fin 3)), ∀ j ∈ ({0, 2} : Set (Fin 3)),
      (t j : WithTop ℤ) ≤ t i + D i j) ∧
    ¬ ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ Set.EqOn s t {0, 2} := by
  refine ⟨![![⊤, 1, ⊤], ![⊤, ⊤, 1], ![⊤, ⊤, ⊤]], ![0, 0, 5],
    Sum.getRight?_eq_some_iff.mp (by decide), ?_, ?_⟩
  · rintro i (rfl | rfl) j (rfl | rfl) <;> simp
  · rintro ⟨s, hs, hst⟩
    rw [isFeasiblePotential_distanceGraph_iff] at hs
    have h01 : (s 1 : WithTop ℤ) ≤ s 0 + ((1 : ℤ) : WithTop ℤ) := hs 0 1
    have h12 : (s 2 : WithTop ℤ) ≤ s 1 + ((1 : ℤ) : WithTop ℤ) := hs 1 2
    have h0 : s 0 = 0 := hst (by simp)
    have h2 : s 2 = 5 := hst (by simp)
    norm_cast at h01 h12
    omega

end Cslib.Algorithms.TemporalNetworks
