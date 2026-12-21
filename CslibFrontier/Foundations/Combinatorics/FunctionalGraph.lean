/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Nat.ModEq

/-!
# Orbits in finite functional graphs

Iterating `f : α → α` from a state `x` traces a path in the functional graph of `f`. On a finite
type every orbit eventually enters a cycle: its *transient depth* is the first time it reaches a
periodic point, and its *cycle length* is the minimal period of that point. The transient and
one complete cycle contain no repeated state (`orbit_prefix_injective`), so their total length
is at most the number of states (`transientDepth_add_cycleLength_le_card`).

A repeat `f^[i] x = f^[j] x` with `i < j` makes `f^[i] x` periodic with period `j - i` and reduces
every later time modulo `j - i` (`iterate_add_mod_sub`). Consequently every reachable target has
a first visit before the number of states (`exists_first_visit`), and the map that stops at a
target finds it after that many steps (`absorb_iterate_card`).

The state type may live in any universe. Finiteness is required only where stated.

## Main definitions

* `Cslib.FunctionalGraph.absorb`: stop at states satisfying a predicate.
* `Cslib.FunctionalGraph.transientDepth`: the first time an orbit is periodic.
* `Cslib.FunctionalGraph.cycleLength`: the period of the eventual cycle.
* `Cslib.FunctionalGraph.disagreement`: the finite set on which two endomaps differ.
* `Cslib.FunctionalGraph.cycleProjection`: the retraction `f^[(card α)!]`.
* `Cslib.FunctionalGraph.normalizedTime`: a time below `2 * card α` with the same state.

## Main results

* `Cslib.FunctionalGraph.exists_first_visit`: first visits occur before the state count.
* `Cslib.FunctionalGraph.absorb_iterate_card_eq_iff`: the absorbing map decides reachability.
* `Cslib.FunctionalGraph.iterate_mem_periodicPts_iff`: periodicity begins exactly at the
  transient depth.
* `Cslib.FunctionalGraph.orbit_prefix_injective`: the transient and one cycle are repeat-free.
* `Cslib.FunctionalGraph.exists_iterate_eq_iff_of_not_mem_periodicPts`: a transient target is
  reached only at the difference of transient depths.
* `Cslib.FunctionalGraph.iterate_eq_of_forall_lt`,
  `Cslib.FunctionalGraph.periodicPts_subset_of_eqOn`,
  `Cslib.FunctionalGraph.apply_le_of_mem_periodicPts`: perturbation and monotone quantities on
  periodic points.
* `Cslib.FunctionalGraph.commutation_defect_subset`,
  `Cslib.FunctionalGraph.commutation_defect_card`,
  `Cslib.FunctionalGraph.disagreement_image_eq`,
  `Cslib.FunctionalGraph.disagreement_conjugate_card`,
  `Cslib.FunctionalGraph.disagreement_semiconj_card`: sparse commutation defects and relabeling.
* `Cslib.FunctionalGraph.iterate_eq_projection_iff`,
  `Cslib.FunctionalGraph.exists_iterate_eq_iterate_iff`,
  `Cslib.FunctionalGraph.iterate_normalizedTime`, `Cslib.FunctionalGraph.normalizedTime_lt`,
  `Cslib.FunctionalGraph.recurring_target_iff`,
  `Cslib.FunctionalGraph.eventually_always_target_iff`,
  `Cslib.FunctionalGraph.first_target_depth`, `Cslib.FunctionalGraph.halting_depth`: cycle
  projection and eventual behaviour.

## References

* Adapted from lean/Proofs/{Reconstruction,FiniteOrbit,OrbitStructure,CommutationDefect,
  CycleProjection,TargetTimes}.lean in
  [S. Schlesinger,
  *Square-root circuit bounds for iterated functions*][Schlesinger2026IteratedFunctions].
* For the related block characterization of almost-commuting permutations, see
  [Moreno and Rivera][MorenoRivera2016], as credited in the source formalization.
-/

@[expose] public section

namespace Cslib.FunctionalGraph

open Function

universe u

section Orbits

variable {α : Type u} (f : α → α)

/-! ### Repeats -/

variable {f} in
/-- A repeat `f^[i] x = f^[j] x` with `i ≤ j` makes `f^[i] x` periodic with period `j - i`. -/
theorem isPeriodicPt_of_iterate_eq {x : α} {i j : ℕ} (hij : i ≤ j) (heq : f^[i] x = f^[j] x) :
    IsPeriodicPt f (j - i) (f^[i] x) := by
  rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hij, heq]

variable {f} in
/-- After a repeat, every later time can be reduced modulo the repeat interval. -/
theorem iterate_add_mod_sub {x : α} {i j T : ℕ} (hij : i ≤ j) (heq : f^[i] x = f^[j] x)
    (hT : i ≤ T) : f^[i + (T - i) % (j - i)] x = f^[T] x := by
  rw [Nat.add_comm i, iterate_add_apply, (isPeriodicPt_of_iterate_eq hij heq).iterate_mod_apply,
    ← iterate_add_apply, Nat.sub_add_cancel hT]

variable {f} in
/-- After a repeat, two later times that agree modulo the repeat interval give the same state. -/
theorem iterate_eq_iterate_of_mod_eq {x : α} {i j r T : ℕ} (hij : i ≤ j)
    (heq : f^[i] x = f^[j] x) (hr : i ≤ r) (hT : i ≤ T) (hmod : r % (j - i) = T % (j - i)) :
    f^[r] x = f^[T] x := by
  rw [← iterate_add_mod_sub hij heq hr, ← iterate_add_mod_sub hij heq hT]
  congr 2
  exact Nat.ModEq.add_right_cancel' i
    (by simpa only [Nat.ModEq, Nat.sub_add_cancel hr, Nat.sub_add_cancel hT] using hmod)

/-! ### Transient depth and cycle length -/

section Finite

variable [Finite α]

/-- Every orbit of a map on a finite type reaches a periodic point. -/
theorem exists_iterate_mem_periodicPts (x : α) : ∃ t, f^[t] x ∈ periodicPts f :=
  let ⟨i, j, he, hne⟩ := not_injective_iff.mp (not_injective_infinite_finite fun i : ℕ => f^[i] x)
  (lt_or_gt_of_ne hne).elim
    (fun h => ⟨i, mk_mem_periodicPts (by omega) (isPeriodicPt_of_iterate_eq h.le he)⟩)
    fun h => ⟨j, mk_mem_periodicPts (by omega) (isPeriodicPt_of_iterate_eq h.le he.symm)⟩

open scoped Classical in
/-- The transient depth of `x`: the first time its orbit is periodic. -/
noncomputable def transientDepth (x : α) : ℕ :=
  Nat.find (exists_iterate_mem_periodicPts f x)

/-- The orbit of `x` is at a periodic point at its transient depth. -/
theorem iterate_transientDepth_mem_periodicPts (x : α) :
    f^[transientDepth f x] x ∈ periodicPts f := by
  classical
  exact Nat.find_spec (exists_iterate_mem_periodicPts f x)

/-- Periodicity begins exactly at the transient depth. -/
theorem iterate_mem_periodicPts_iff (x : α) (t : ℕ) :
    f^[t] x ∈ periodicPts f ↔ transientDepth f x ≤ t := by
  classical
  refine ⟨Nat.find_min' (exists_iterate_mem_periodicPts f x), fun ht => ?_⟩
  have h := (bijOn_periodicPts f).mapsTo.iterate (t - transientDepth f x)
    (iterate_transientDepth_mem_periodicPts f x)
  rwa [← iterate_add_apply, Nat.sub_add_cancel ht] at h

/-- The transient depth of `x` is zero exactly when `x` is periodic. -/
@[simp] theorem transientDepth_eq_zero_iff (x : α) :
    transientDepth f x = 0 ↔ x ∈ periodicPts f := by
  simpa using (iterate_mem_periodicPts_iff f x 0).symm

/-- For a periodic state, the transient depth is zero. -/
theorem transientDepth_eq_zero_of_mem_periodicPts {x : α} (hx : x ∈ periodicPts f) :
    transientDepth f x = 0 :=
  (transientDepth_eq_zero_iff f x).mpr hx

/-- Advancing `t` steps lowers the transient depth by `t`, truncated at zero. -/
@[simp] theorem transientDepth_iterate (x : α) (t : ℕ) :
    transientDepth f (f^[t] x) = transientDepth f x - t := by
  have h (k : ℕ) : transientDepth f (f^[t] x) ≤ k ↔ transientDepth f x - t ≤ k := by
    rw [← iterate_mem_periodicPts_iff, ← iterate_add_apply, iterate_mem_periodicPts_iff,
      Nat.sub_le_iff_le_add]
  exact le_antisymm ((h _).2 le_rfl) ((h _).1 le_rfl)

/-- The cycle length of `x`: the minimal period of its eventual cycle. -/
noncomputable def cycleLength (x : α) : ℕ :=
  minimalPeriod f (f^[transientDepth f x] x)

/-- For a periodic state, the cycle length is the minimal period. -/
theorem cycleLength_eq_minimalPeriod_of_mem_periodicPts {x : α} (hx : x ∈ periodicPts f) :
    cycleLength f x = minimalPeriod f x := by
  simp [cycleLength, transientDepth_eq_zero_of_mem_periodicPts f hx]

/-- The cycle length is positive. -/
theorem cycleLength_pos (x : α) : 0 < cycleLength f x :=
  minimalPeriod_pos_of_mem_periodicPts (iterate_transientDepth_mem_periodicPts f x)

/-- The state at the transient depth is periodic with period the cycle length. -/
theorem isPeriodicPt_cycleLength (x : α) :
    IsPeriodicPt f (cycleLength f x) (f^[transientDepth f x] x) :=
  isPeriodicPt_minimalPeriod _ _

/-- Past the transient, every state has the cycle length as exact period. -/
theorem minimalPeriod_iterate (x : α) {a : ℕ} (ha : transientDepth f x ≤ a) :
    minimalPeriod f (f^[a] x) = cycleLength f x := by
  have h := minimalPeriod_apply_iterate (iterate_transientDepth_mem_periodicPts f x)
    (a - transientDepth f x)
  rwa [← iterate_add_apply, Nat.sub_add_cancel ha] at h

/-- Two times give the same state exactly when the earlier is past the transient and their
difference is a multiple of the cycle length. -/
theorem iterate_apply_eq_iterate_apply_iff (x : α) {a b : ℕ} (hab : a < b) :
    f^[a] x = f^[b] x ↔ transientDepth f x ≤ a ∧ cycleLength f x ∣ b - a :=
  ⟨fun he =>
      let hper := isPeriodicPt_of_iterate_eq hab.le he
      let ha := (iterate_mem_periodicPts_iff f x a).mp (mk_mem_periodicPts (by omega) hper)
      ⟨ha, minimalPeriod_iterate f x ha ▸ hper.minimalPeriod_dvd⟩,
    fun ⟨ha, hd⟩ => by
      have hp := (isPeriodicPt_iff_minimalPeriod_dvd.mpr (minimalPeriod_iterate f x ha ▸ hd)).eq
      rwa [← iterate_add_apply, Nat.sub_add_cancel hab.le, eq_comm] at hp⟩

/-- A repeat within a prefix bounds the transient depth plus the cycle length. -/
theorem transientDepth_add_cycleLength_le_of_iterate_eq (x : α) {i j : ℕ} (hij : i < j)
    (he : f^[i] x = f^[j] x) : transientDepth f x + cycleLength f x ≤ j := by
  obtain ⟨_, hd⟩ := (iterate_apply_eq_iterate_apply_iff f x hij).mp he
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- The transient and one complete cycle contain no repeated state. -/
theorem orbit_prefix_injective (x : α) :
    Injective (fun i : Fin (transientDepth f x + cycleLength f x) => f^[i.val] x) :=
  fun i j he => Fin.ext <| by_contra fun hne => (lt_or_gt_of_ne hne).elim
    (fun h => (transientDepth_add_cycleLength_le_of_iterate_eq f x h he).not_gt j.isLt)
    (fun h => (transientDepth_add_cycleLength_le_of_iterate_eq f x h he.symm).not_gt i.isLt)

/-- The transient depth plus the cycle length is at most the number of states. -/
theorem transientDepth_add_cycleLength_le_card [Fintype α] (x : α) :
    transientDepth f x + cycleLength f x ≤ Fintype.card α := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (orbit_prefix_injective f x)

/-- The transient depth is less than the number of states. -/
theorem transientDepth_lt_card [Fintype α] (x : α) : transientDepth f x < Fintype.card α :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (cycleLength_pos f x))
    (transientDepth_add_cycleLength_le_card f x)

/-- A transient target can only be reached at the difference of the transient depths. -/
theorem exists_iterate_eq_iff_of_not_mem_periodicPts (x y : α) (hy : y ∉ periodicPts f) :
    (∃ t, f^[t] x = y) ↔
      transientDepth f y ≤ transientDepth f x ∧
        f^[transientDepth f x - transientDepth f y] x = y := by
  have hpos : 0 < transientDepth f y :=
    Nat.pos_of_ne_zero ((transientDepth_eq_zero_iff f y).not.mpr hy)
  exact ⟨fun ⟨t, ht⟩ => by
      subst ht
      rw [transientDepth_iterate] at hpos ⊢
      exact ⟨Nat.sub_le _ _, congrArg (f^[·] x) (by omega)⟩,
    fun ⟨_, ht⟩ => ⟨_, ht⟩⟩

end Finite

end Orbits

/-! ### Periodic points: perturbation and monotone quantities -/

section PeriodicPts

universe v

variable {α : Type u} {f g : α → α}

/-- If `g` agrees with `f` at the first `m` points of the orbit of `x` under `f`, then the `m`-th
iterates of `f` and `g` agree at `x`. -/
theorem iterate_eq_of_forall_lt {x : α} {m : ℕ} (h : ∀ j < m, f (f^[j] x) = g (f^[j] x)) :
    f^[m] x = g^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih fun j hj => h j (by omega)]
    exact h m (by omega)

/-- If `g` agrees with `f` at every periodic point of `f`, then every periodic point of `f` is a
periodic point of `g`. -/
theorem periodicPts_subset_of_eqOn (h : Set.EqOn f g (periodicPts f)) :
    periodicPts f ⊆ periodicPts g := fun _ hx =>
  let ⟨_, hp, hpx⟩ := mem_periodicPts.1 hx
  mk_mem_periodicPts hp <|
    (iterate_eq_of_forall_lt fun j _ =>
      h ((bijOn_periodicPts f).mapsTo.iterate j hx)).symm.trans hpx

/-- A quantity `q` that never decreases along `f` on an `f`-invariant set `s` does not increase in
one step from a periodic point in `s`; hence it is constant on every cycle of `f` inside `s`. -/
theorem apply_le_of_mem_periodicPts {β : Type v} [Preorder β] {s : Set α}
    (hs : Set.MapsTo f s s) {q : α → β} (hq : ∀ y ∈ s, q y ≤ q (f y)) {x : α}
    (hx : x ∈ periodicPts f) (hxs : x ∈ s) : q (f x) ≤ q x := by
  obtain ⟨p, hp, hpx⟩ := mem_periodicPts.1 hx
  have h : q (f x) ≤ q (f^[p - 1] (f x)) :=
    monotone_nat_of_le_succ (f := fun j => q (f^[j] (f x))) (fun j =>
      iterate_succ_apply' f j (f x) ▸ hq _ (hs.iterate j (hs hxs))) (Nat.zero_le (p - 1))
  rwa [← iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hpx.eq] at h

end PeriodicPts

/-! ### First visits -/

section FirstVisitOrbits

variable {α : Type u} (f : α → α)

/-- Every reachable target has a first visit before the number of states. -/
theorem exists_first_visit [Fintype α] (P : α → Prop) (x : α) (h : ∃ t, P (f^[t] x)) :
    ∃ t < Fintype.card α, P (f^[t] x) ∧ ∀ k < t, ¬P (f^[k] x) := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h, fun _ => Nat.find_min h⟩
  by_contra hlt
  have := transientDepth_add_cycleLength_le_card f x
  have := cycleLength_pos f x
  exact Nat.find_min h (m := Nat.find h - cycleLength f x) (by omega) <|
    ((iterate_apply_eq_iterate_apply_iff f x (a := Nat.find h - cycleLength f x) (b := Nat.find h)
      (by omega)).2 ⟨by omega, by rw [Nat.sub_sub_self (by omega)]⟩) ▸ Nat.find_spec h

/-- The map that stops at states satisfying `P` and otherwise applies `f`. -/
def absorb (P : α → Prop) [DecidablePred P] (x : α) : α :=
  if P x then x else f x

/-- Before any visit to `P`, the absorbing map agrees with `f`: if no `f^[j] x` with `j < t`
satisfies `P`, then `(absorb f P)^[t] x = f^[t] x`. -/
theorem absorb_iterate_of_forall_not (P : α → Prop) [DecidablePred P] (x : α) (t : ℕ)
    (h : ∀ j < t, ¬P (f^[j] x)) : (absorb f P)^[t] x = f^[t] x :=
  (iterate_eq_of_forall_lt fun j hj => by simp [absorb, h j hj]).symm

/-- The absorbing map fixes every state satisfying `P`, under any number of iterations. -/
theorem absorb_iterate_of_pos (P : α → Prop) [DecidablePred P] {x : α} (hx : P x) (t : ℕ) :
    (absorb f P)^[t] x = x :=
  iterate_fixed (f := absorb f P) (by simp [absorb, hx]) t

/-- After the first visit at time `t`, the absorbing map stays at the target. -/
theorem absorb_iterate_of_first_visit (P : α → Prop) [DecidablePred P] (x : α) {t T : ℕ}
    (ht : P (f^[t] x)) (hfirst : ∀ j < t, ¬P (f^[j] x)) (hle : t ≤ T) :
    (absorb f P)^[T] x = f^[t] x := by
  rw [show T = (T - t) + t by omega, iterate_add_apply,
    absorb_iterate_of_forall_not f P x t hfirst, absorb_iterate_of_pos f P ht]

/-- Iterating the absorbing map as many times as there are states returns the first visit. -/
theorem absorb_iterate_card [Fintype α] (P : α → Prop) [DecidablePred P] (x : α)
    (h : ∃ t, P (f^[t] x)) :
    ∃ t < Fintype.card α, P (f^[t] x) ∧ (∀ j < t, ¬P (f^[j] x)) ∧
      (absorb f P)^[Fintype.card α] x = f^[t] x :=
  let ⟨t, ht, hp, hfirst⟩ := exists_first_visit f P x h
  ⟨t, ht, hp, hfirst, absorb_iterate_of_first_visit f P x hp hfirst ht.le⟩

/-- The absorbing map decides reachability after as many steps as there are states. -/
theorem absorb_iterate_card_eq_iff [Fintype α] (P : α → Prop) [DecidablePred P] (x : α) :
    P ((absorb f P)^[Fintype.card α] x) ↔ ∃ t, P (f^[t] x) :=
  ⟨fun hp => by_contra fun h =>
      h ⟨_, absorb_iterate_of_forall_not f P x _ (fun j _ hj => h ⟨j, hj⟩) ▸ hp⟩,
    fun h =>
      let ⟨_, _, ht, _, he⟩ := absorb_iterate_card f P x h
      he.symm ▸ ht⟩

end FirstVisitOrbits

/-! ### Sparse commutation defects -/

section Commutation

variable {α : Type u}

/-- Commuting with a sparse modification creates defects only at modified
inputs or at their preimages under the commuting map. -/
theorem commutation_defect_subset (f g h : α → α) (hc : Function.Commute h f) :
    {x | h (g x) ≠ g (h x)} ⊆ {x | f x ≠ g x} ∪ h ⁻¹' {x | f x ≠ g x} := by
  intro x hx
  grind [hc x]

open scoped Classical in
/-- The inputs on which two endomaps disagree. -/
noncomputable def disagreement [Fintype α] (f g : α → α) : Finset α :=
  Finset.univ.filter fun x => f x ≠ g x

/-- A state lies in the disagreement set exactly when `f` and `g` differ there. -/
@[simp] theorem mem_disagreement [Fintype α] (f g : α → α) (x : α) :
    x ∈ disagreement f g ↔ f x ≠ g x := by
  classical
  simp [disagreement]

/-- Injectivity suffices for the uniform factor-two defect bound. -/
theorem commutation_defect_card [Fintype α] (f g h : α → α)
    (hc : Function.Commute h f) (hi : Function.Injective h) :
    (disagreement (h ∘ g) (g ∘ h)).card ≤ 2 * (disagreement f g).card := by
  classical
  let E := disagreement f g
  let P := Finset.univ.filter fun x => h x ∈ E
  have hP : P.image h ⊆ E := Finset.image_subset_iff.2 fun _ hx => (Finset.mem_filter.mp hx).2
  have hsub : disagreement (h ∘ g) (g ∘ h) ⊆ E ∪ P := fun x hx => by grind [mem_disagreement, hc x]
  finset_card

/-- Permutations agreeing away from the edited inputs use the same remaining outputs. -/
theorem disagreement_image_eq [Fintype α] [DecidableEq α] (f g : Equiv.Perm α) :
    (disagreement f g).image f = (disagreement f g).image g := by
  ext y
  simp only [Finset.mem_image, mem_disagreement, ← Equiv.eq_symm_apply, exists_eq_right,
    Equiv.apply_symm_apply]
  grind [g.symm_apply_eq, f.eq_symm_apply]

/-- Relabeling a finite universe preserves the number of edited successors. -/
theorem disagreement_conjugate_card {β : Type*} [Fintype α] [Fintype β]
    (f g : α → α) (e : α ≃ β) :
    (disagreement (e ∘ f ∘ e.symm) (e ∘ g ∘ e.symm)).card =
      (disagreement f g).card := by
  classical
  exact (Finset.card_equiv e fun x => by
    simp only [mem_disagreement, comp_apply, Equiv.symm_apply_apply, e.injective.ne_iff]).symm

/-- If the relabeling `e` carries `g` to `g'`, then relabeling `f` edits `g'` in as many
places as `f` edits `g`. -/
theorem disagreement_semiconj_card {β : Type*} [Fintype α] [Fintype β]
    (f g : α → α) (e : α ≃ β) (g' : β → β) (h : Function.Semiconj e g g') :
    (disagreement (e ∘ f ∘ e.symm) g').card = (disagreement f g).card := by
  have hg : e ∘ g ∘ e.symm = g' := funext fun y => by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (e.symm y)
  rw [← hg, disagreement_conjugate_card]

end Commutation

/-! ### Cycle projection and eventual behaviour -/

section Projection

variable {α : Type u} (f : α → α)

/-- Two periodic points with the same state after `t` steps are equal. -/
theorem eq_of_iterate_eq_of_mem_periodicPts {x y : α} (hx : x ∈ periodicPts f)
    (hy : y ∈ periodicPts f) (t : ℕ) (he : f^[t] x = f^[t] y) : x = y :=
  ((bijOn_periodicPts f).iterate t).injOn hx hy he

section Fintype

variable [Fintype α]

/-- After as many steps as there are states, every orbit is at a periodic point. -/
theorem iterate_card_mem_periodicPts (x : α) : f^[Fintype.card α] x ∈ periodicPts f :=
  (iterate_mem_periodicPts_iff f x _).mpr (transientDepth_lt_card f x).le

/-- The cycle projection `f^[(card α)!]`: it fixes exactly the periodic points and maps every
state to a periodic point of its orbit. -/
def cycleProjection (x : α) : α := f^[(Fintype.card α).factorial] x

/-- The cycle projection of every state is periodic. -/
theorem cycleProjection_mem_periodicPts (x : α) : cycleProjection f x ∈ periodicPts f :=
  (iterate_mem_periodicPts_iff f x _).mpr
    ((transientDepth_lt_card f x).le.trans (Nat.self_le_factorial _))

/-- The cycle projection fixes `x` exactly when `x` is periodic. -/
theorem cycleProjection_eq_self_iff (x : α) : cycleProjection f x = x ↔ x ∈ periodicPts f :=
  mem_periodicPts_iff_isPeriodicPt_factorial_card.symm

/-- The cycle projection is idempotent. -/
@[simp] theorem cycleProjection_cycleProjection (x : α) :
    cycleProjection f (cycleProjection f x) = cycleProjection f x :=
  (cycleProjection_eq_self_iff f _).mpr (cycleProjection_mem_periodicPts f x)

/-- The cycle projection commutes with iterating `f`. -/
@[simp] theorem cycleProjection_iterate (x : α) (t : ℕ) :
    cycleProjection f (f^[t] x) = f^[t] (cycleProjection f x) := by
  unfold cycleProjection
  rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm]

/-- **Cycle entry.** The orbit of `x` agrees with the orbit of its projection exactly from the
transient depth onward. -/
theorem iterate_eq_projection_iff (x : α) (t : ℕ) :
    f^[t] x = f^[t] (cycleProjection f x) ↔ transientDepth f x ≤ t := by
  rw [← cycleProjection_iterate, eq_comm, cycleProjection_eq_self_iff,
    iterate_mem_periodicPts_iff]

/-- **Synchronous coalescence.** Two orbits are ever in the same state at the same time exactly
when they are at time `card α`. -/
theorem exists_iterate_eq_iterate_iff (x y : α) :
    (∃ t, f^[t] x = f^[t] y) ↔ f^[Fintype.card α] x = f^[Fintype.card α] y := by
  refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ⟨_, h⟩⟩
  by_cases hle : t ≤ Fintype.card α
  · simpa only [← iterate_add_apply, Nat.sub_add_cancel hle] using
      congrArg (f^[Fintype.card α - t]) ht
  · refine eq_of_iterate_eq_of_mem_periodicPts f (iterate_card_mem_periodicPts f x)
      (iterate_card_mem_periodicPts f y) (t - Fintype.card α) ?_
    simpa only [← iterate_add_apply, Nat.sub_add_cancel (by omega : Fintype.card α ≤ t)] using ht

/-- A time below `2 * card α` at which the orbit of `x` is in the same state as at time `t`:
`t` itself if it is below `card α`, and otherwise `card α` plus the remaining time modulo the
cycle length. -/
noncomputable def normalizedTime (x : α) (t : ℕ) : ℕ :=
  if t < Fintype.card α then t else Fintype.card α + (t - Fintype.card α) % cycleLength f x

/-- The normalized time is less than twice the number of states. -/
theorem normalizedTime_lt (x : α) (t : ℕ) : normalizedTime f x t < 2 * Fintype.card α := by
  have := Nat.mod_lt (t - Fintype.card α) (cycleLength_pos f x)
  have := transientDepth_add_cycleLength_le_card f x
  unfold normalizedTime
  split_ifs <;> omega

/-- At the normalized time, the orbit of `x` is in the same state as at time `t`. -/
theorem iterate_normalizedTime (x : α) (t : ℕ) : f^[normalizedTime f x t] x = f^[t] x := by
  unfold normalizedTime
  split_ifs with ht
  · rfl
  · rw [Nat.add_comm, iterate_add_apply,
      (show IsPeriodicPt f (cycleLength f x) (f^[Fintype.card α] x) from
        minimalPeriod_iterate f x (transientDepth_lt_card f x).le ▸
          isPeriodicPt_minimalPeriod f _).iterate_mod_apply,
      ← iterate_add_apply, Nat.sub_add_cancel (by omega)]

/-- **Recurring targets.** A target is visited at arbitrarily late times exactly when the orbit
of the cycle projection visits it. -/
theorem recurring_target_iff (P : α → Prop) (x : α) :
    (∀ a, ∃ t, a ≤ t ∧ P (f^[t] x)) ↔ ∃ t, P (f^[t] (cycleProjection f x)) := by
  refine ⟨fun h => ?_, fun ⟨t, ht⟩ a => ?_⟩
  · obtain ⟨t, ht, hp⟩ := h (Fintype.card α).factorial
    exact ⟨t - (Fintype.card α).factorial,
      by simpa only [cycleProjection, ← iterate_add_apply, Nat.sub_add_cancel ht] using hp⟩
  · have hmul := Nat.le_mul_of_pos_left a (Nat.factorial_pos (Fintype.card α))
    refine ⟨t + (Fintype.card α).factorial * a + (Fintype.card α).factorial, by omega, ?_⟩
    rwa [Nat.add_assoc, iterate_add_apply, iterate_add_apply, ← cycleProjection,
      IsPeriodicPt.mul_const (cycleProjection_cycleProjection f x) a]

/-- **Eventually permanent targets.** A target holds from some time on exactly when the orbit of
the cycle projection never leaves it. -/
theorem eventually_always_target_iff (P : α → Prop) (x : α) :
    (∃ a, ∀ t, a ≤ t → P (f^[t] x)) ↔ ¬∃ t, ¬P (f^[t] (cycleProjection f x)) := by
  rw [← recurring_target_iff f (fun y => ¬P y) x]
  simp only [not_forall, not_exists, not_and, not_not]

end Fintype

/-! ### First visits as transient depths -/

section FirstVisits

variable [Finite α]

/-- **First targets.** If the orbit of `x` reaches `P`, it first does so at the transient depth
of `x` under the map that stops at `P`. -/
theorem first_target_depth (P : α → Prop) [DecidablePred P] (x : α) (h : ∃ t, P (f^[t] x)) :
    P (f^[transientDepth (absorb f P) x] x) ∧
      ∀ j < transientDepth (absorb f P) x, ¬P (f^[j] x) := by
  classical
  set g := absorb f P
  have hvisit {T} (hT : Nat.find h ≤ T) : g^[T] x = f^[Nat.find h] x :=
    absorb_iterate_of_first_visit f P x (Nat.find_spec h) (fun _ => Nat.find_min h) hT
  have hle : transientDepth g x ≤ Nat.find h :=
    ((iterate_apply_eq_iterate_apply_iff g x (Nat.lt_succ_self _)).1
      ((hvisit le_rfl).trans (hvisit (Nat.le_succ _)).symm)).1
  have hsub : ∀ j < transientDepth g x, ¬P (f^[j] x) := fun j hj => Nat.find_min h (hj.trans_le hle)
  have heq : f^[transientDepth g x] x = f^[Nat.find h] x := by
    rw [← absorb_iterate_of_forall_not f P x _ hsub,
      ← ((isPeriodicPt_cycleLength g x).mul_const (Nat.find h)).eq, ← iterate_add_apply]
    exact hvisit ((Nat.le_mul_of_pos_left _ (cycleLength_pos g x)).trans (Nat.le_add_right ..))
  exact ⟨heq ▸ Nat.find_spec h, hsub⟩

/-- **Halting depth.** If `f` fixes every halting state and the orbit of `x` halts, it first
halts at the transient depth of `x`. -/
theorem halting_depth (H : α → Prop) (hstop : ∀ x, H x → f x = x) (x : α)
    (h : ∃ t, H (f^[t] x)) :
    H (f^[transientDepth f x] x) ∧ ∀ j < transientDepth f x, ¬H (f^[j] x) := by
  classical
  have he : absorb f H = f := funext fun y => by
    by_cases hy : H y <;> simp [absorb, hy, hstop y]
  simpa only [he] using first_target_depth f H x h

end FirstVisits

end Projection

end Cslib.FunctionalGraph
