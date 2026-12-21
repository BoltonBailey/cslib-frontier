/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.MixedNash

/-!
# Padding a load-balancing game with idle machines

Price-of-anarchy lower bounds are usually proved for a family of instances whose machine counts
`|M₀|` jump between members, and then transferred to every machine count `m` by adding
`m - |M₀|` *idle* machines that are too slow to attract any job. This module packages that
transfer once.

`padIdle G₀ eJ eM s hs` reindexes the jobs of `G₀` along `eJ : ι ≃ ι₀` and its machines along
`eM : M₀ ⊕ P ≃ M`, giving the extra machines `P` speed `s`. Assignments and mixed profiles of
`G₀` lift along the same equivalences (`padAssign`, `padProfile`); lifted loads and expected loads
agree with those of `G₀` on old machines and vanish on idle ones. Equilibria lift whenever no job
gains by moving to an empty idle machine; the optimal makespan does not increase; and lifted
assignments and profiles keep their makespan and expected makespan.

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.padIdle`: the padded, reindexed game.
* `Cslib.GameTheory.LoadBalancingGame.padAssign`, `Cslib.GameTheory.LoadBalancingGame.padProfile`:
  lifted assignments and mixed profiles.
* `Cslib.GameTheory.LoadBalancingGame.padEquivFin`: `M₀ ⊕ Fin (m - |M₀|) ≃ Fin m`.

## Main results

* `Cslib.GameTheory.LoadBalancingGame.isPureNash_padIdle`,
  `Cslib.GameTheory.LoadBalancingGame.isMixedNash_padIdle`: equilibria lift when idle machines
  are unattractive.
* `Cslib.GameTheory.LoadBalancingGame.makespan_padIdle`,
  `Cslib.GameTheory.LoadBalancingGame.optMakespan_padIdle_le`,
  `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_padIdle`.
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset

variable {ι ι₀ M₀ P M : Type*}

/-- Reindex the jobs of `G₀` along `eJ` and its machines along `eM : M₀ ⊕ P ≃ M`, giving the extra
machines `P` speed `s`. -/
@[expose] def padIdle (G₀ : LoadBalancingGame ι₀ M₀) (eJ : ι ≃ ι₀) (eM : M₀ ⊕ P ≃ M) (s : ℝ)
    (hs : 0 < s) : LoadBalancingGame ι M where
  weight i := G₀.weight (eJ i)
  speed j := Sum.elim G₀.speed (fun _ => s) (eM.symm j)
  weight_nonneg i := G₀.weight_nonneg _
  speed_pos j := by cases eM.symm j <;> simp [G₀.speed_pos, hs]

/-- An assignment of `G₀` lifted to `padIdle G₀ eJ eM s hs`. -/
@[expose] def padAssign (eJ : ι ≃ ι₀) (eM : M₀ ⊕ P ≃ M) (A₀ : ι₀ → M₀) : ι → M :=
  fun i => eM (.inl (A₀ (eJ i)))

/-- A mixed profile of `G₀` lifted to `padIdle G₀ eJ eM s hs`: idle machines get probability `0`.
-/
@[expose] def padProfile (eJ : ι ≃ ι₀) (eM : M₀ ⊕ P ≃ M) (p₀ : ι₀ → M₀ → ℝ) : ι → M → ℝ :=
  fun i j => Sum.elim (p₀ (eJ i)) 0 (eM.symm j)

/-- `M₀ ⊕ Fin (m - |M₀|) ≃ Fin m` when `|M₀| ≤ m`. -/
noncomputable def padEquivFin (M₀ : Type*) [Fintype M₀] {m : ℕ} (h : Fintype.card M₀ ≤ m) :
    M₀ ⊕ Fin (m - Fintype.card M₀) ≃ Fin m :=
  ((Fintype.equivFin M₀).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h)))

variable (G₀ : LoadBalancingGame ι₀ M₀) (eJ : ι ≃ ι₀) (eM : M₀ ⊕ P ≃ M) {s : ℝ} (hs : 0 < s)

@[simp] theorem weight_padIdle (i : ι) : (padIdle G₀ eJ eM s hs).weight i = G₀.weight (eJ i) :=
  rfl

@[simp] theorem speed_padIdle_inl (x : M₀) : (padIdle G₀ eJ eM s hs).speed (eM (.inl x)) =
    G₀.speed x := by
  simp [padIdle]

@[simp] theorem speed_padIdle_inr (y : P) : (padIdle G₀ eJ eM s hs).speed (eM (.inr y)) = s := by
  simp [padIdle]

variable [Fintype ι] [Fintype ι₀] [DecidableEq M₀] [DecidableEq M]

/-- Lifted loads agree with `G₀` on old machines. -/
@[simp] theorem load_padIdle_inl (A₀ : ι₀ → M₀) (x : M₀) :
    (padIdle G₀ eJ eM s hs).load (padAssign eJ eM A₀) (eM (.inl x)) = G₀.load A₀ x := by
  rw [load_eq_sum_div, load_eq_sum_div, speed_padIdle_inl, sum_filter, sum_filter]
  exact congrArg (· / _) (Fintype.sum_equiv eJ _ _ fun _ => by simp [padAssign])

omit [Fintype ι₀] [DecidableEq M₀] in
/-- Lifted loads vanish on idle machines. -/
@[simp] theorem load_padIdle_inr (A₀ : ι₀ → M₀) (y : P) :
    (padIdle G₀ eJ eM s hs).load (padAssign eJ eM A₀) (eM (.inr y)) = 0 := by
  simp [load_eq_sum_div, padAssign]

/-- Lifting preserves the makespan. -/
theorem makespan_padIdle [Fintype M₀] [Nonempty M₀] [Fintype M] [Nonempty M] (A₀ : ι₀ → M₀) :
    (padIdle G₀ eJ eM s hs).makespan (padAssign eJ eM A₀) = G₀.makespan A₀ :=
  le_antisymm (((padIdle G₀ eJ eM s hs).makespan_le_iff _).mpr fun j => by
    obtain ⟨x | y, rfl⟩ := eM.surjective j
    · simpa using G₀.load_le_makespan A₀ x
    · simpa using G₀.makespan_nonneg A₀)
    (G₀.exists_load_eq_makespan A₀ |>.elim fun x hx => by
      simpa [hx] using (padIdle G₀ eJ eM s hs).load_le_makespan (padAssign eJ eM A₀) (eM (.inl x)))

/-- Padding does not increase the optimal makespan. -/
theorem optMakespan_padIdle_le [Fintype M₀] [Nonempty M₀] [Fintype M] [Nonempty M] [DecidableEq ι]
    [DecidableEq ι₀] : (padIdle G₀ eJ eM s hs).optMakespan ≤ G₀.optMakespan :=
  G₀.exists_makespan_eq_optMakespan.elim fun A₀ hA₀ =>
    ((padIdle G₀ eJ eM s hs).optMakespan_le _).trans_eq (by rw [makespan_padIdle, hA₀])

/-- A pure Nash equilibrium of `G₀` lifts when no job would rather sit alone on an idle machine. -/
theorem isPureNash_padIdle [DecidableEq ι] [DecidableEq ι₀] {A₀ : ι₀ → M₀}
    (hA₀ : G₀.toCostGame.IsPureNash A₀) (hidle : ∀ i, G₀.load A₀ (A₀ i) ≤ G₀.weight i / s) :
    (padIdle G₀ eJ eM s hs).toCostGame.IsPureNash (padAssign eJ eM A₀) :=
  (isPureNash_iff ..).mpr fun i j _ => by
    obtain ⟨x | y, rfl⟩ := eM.surjective j
    · simpa [padAssign] using G₀.isPureNash_load_le hA₀ (eJ i) x
    · simpa [padAssign] using hidle (eJ i)

omit [DecidableEq M₀] [DecidableEq M] in
/-- Lifted expected loads agree with `G₀` on old machines and vanish on idle machines. -/
theorem expectedLoad_padIdle (p₀ : ι₀ → M₀ → ℝ) (z : M₀ ⊕ P) :
    (padIdle G₀ eJ eM s hs).expectedLoad (padProfile eJ eM p₀) (eM z) =
      Sum.elim (G₀.expectedLoad p₀) 0 z := by
  cases z with
  | inl x => exact Fintype.sum_equiv eJ _ _ fun _ => by simp [padProfile, padIdle]
  | inr y => exact sum_eq_zero fun _ _ => by simp [padProfile]

/-- A mixed Nash equilibrium of `G₀` lifts when, for every job, moving to an empty idle machine
costs at least its equilibrium cost on every machine in its support. -/
theorem isMixedNash_padIdle [Fintype M₀] [Fintype M] [DecidableEq ι] [DecidableEq ι₀]
    {p₀ : ι₀ → M₀ → ℝ} (hp₀ : G₀.toCostGame.IsMixedNash p₀)
    (hidle : ∀ i x, 0 < p₀ i x →
      G₀.expectedLoad p₀ x + (1 - p₀ i x) * (G₀.weight i / G₀.speed x) ≤ G₀.weight i / s) :
    (padIdle G₀ eJ eM s hs).toCostGame.IsMixedNash (padProfile eJ eM p₀) := by
  have : Fintype P := Fintype.ofInjective (eM ∘ .inr) (eM.injective.comp Sum.inr_injective)
  rw [isMixedNash_iff] at hp₀ ⊢
  refine ⟨fun i => isMixedStrategy_iff.2
    ⟨fun j => by rcases h : eM.symm j <;> simp [padProfile, h, (hp₀.1 (eJ i)).nonneg], by
      rw [← eM.sum_comp]
      simpa [padProfile] using (hp₀.1 (eJ i)).sum_eq_one⟩, fun i j hpos j' => ?_⟩
  obtain ⟨x | y, rfl⟩ := eM.surjective j
  · simp only [padProfile, Equiv.symm_apply_apply, Sum.elim_inl] at hpos
    obtain ⟨x' | y', rfl⟩ := eM.surjective j'
    · simpa [expectedLoad_padIdle, padProfile] using hp₀.2 (eJ i) x hpos x'
    · simpa [expectedLoad_padIdle, padProfile] using hidle (eJ i) x hpos
  · simp [padProfile] at hpos

/-- Lifting preserves the expected makespan: profiles that put a job on an idle machine have
product weight `0`. -/
theorem expectedMakespan_padIdle [Fintype M₀] [Nonempty M₀] [Fintype M] [Nonempty M]
    [DecidableEq ι] [DecidableEq ι₀] (p₀ : ι₀ → M₀ → ℝ) :
    (padIdle G₀ eJ eM s hs).expectedMakespan (padProfile eJ eM p₀) = G₀.expectedMakespan p₀ := by
  have hinj : Function.Injective (padAssign (ι := ι) eJ eM) := fun _ _ h => funext fun i₀ => by
    simpa [padAssign] using congrFun h (eJ.symm i₀)
  rw [expectedMakespan, expectedMakespan,
    ← sum_subset (subset_univ (univ.image (padAssign eJ eM))) fun A _ hA => ?_,
    sum_image fun _ _ _ _ h => hinj h]
  · refine sum_congr rfl fun A₀ _ => congrArg₂ (· * ·) ?_ (makespan_padIdle ..)
    exact (productWeight_def ..).trans
      ((Fintype.prod_equiv eJ _ _ fun _ => by simp [padProfile, padAssign]).trans
        (productWeight_def ..).symm)
  · obtain ⟨i, y, hy⟩ : ∃ i y, eM.symm (A i) = .inr y := by
      by_contra! h
      choose f hf using fun i => show ∃ x, eM.symm (A i) = .inl x from
        match h' : eM.symm (A i) with | .inl x => ⟨x, rfl⟩ | .inr y => absurd h' (h i y)
      exact hA (mem_image.2 ⟨fun i₀ => f (eJ.symm i₀), mem_univ _, funext fun i => by
        simpa [padAssign] using (congrArg eM (hf i)).symm.trans (eM.apply_symm_apply (A i))⟩)
    rw [productWeight_def, prod_eq_zero (mem_univ i) (by simp [padProfile, hy]), zero_mul]

end Cslib.GameTheory.LoadBalancingGame
