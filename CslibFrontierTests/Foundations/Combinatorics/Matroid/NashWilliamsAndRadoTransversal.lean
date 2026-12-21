/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Matroid.NashWilliamsAndRadoTransversal

/-!
# Witness tests for `NashWilliamsAndRadoTransversal`

Concrete positive and negative witnesses exercising the `Matroid`-based public API without
`import all`, including proper ground sets (`M.E ⊂ Set.univ`), distinct ground sets
(`M₁.E ≠ M₂.E`), signed integer weights, an infinite ground set (`M₁.E = Set.univ : Set ℕ`) with
finite common ground set `M₁.E ∩ M₂.E`, and an infinite ambient type (`ℕ`).
-/

set_option linter.privateModule false

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.NashWilliamsAndRadoTransversal

open Cslib.Combinatorics.MatroidDuality

private def m01 : Matroid (Fin 3) := Matroid.freeOn {0, 1}
private def m12 : Matroid (Fin 3) := Matroid.freeOn {1, 2}

private def wSigned : Fin 3 → ℤ
  | 0 => 3
  | 1 => -2
  | 2 => 100

private def wSplit : Fin 3 → ℤ
  | 0 => 10
  | 1 => 4
  | 2 => 20

/-- Positive witness: `{0}` is `wSigned`-optimal in `freeOn {0, 1}` (negative `1` is dropped and
out-of-ground `2` with weight `100` is excluded). -/
example : IsWeightOpt m01 wSigned {0} ∧ maxIndepWeight m01 wSigned = 3 := by
  have hopt : IsWeightOpt m01 wSigned {0} := by
    refine ⟨by simp [m01], fun J hJ => ?_⟩
    have hsub : (J : Set (Fin 3)) ⊆ {0, 1} := by simpa [m01] using hJ
    have hfin : J ⊆ ({0, 1} : Finset (Fin 3)) := fun x hx => by
      simpa using hsub hx
    have hle : ∑ e ∈ J, wSigned e ≤ 3 :=
      (by decide : ∀ K : Finset (Fin 3), K ⊆ {0, 1} → ∑ e ∈ K, wSigned e ≤ 3) J hfin
    simpa [wSigned] using hle
  exact ⟨hopt, by simpa [wSigned] using maxIndepWeight_eq_of_isWeightOpt hopt⟩

/-- Negative witness: out-of-ground `{2}` is not `wSigned`-optimal despite having weight `100`. -/
example : ¬ IsWeightOpt m01 wSigned {2} := by
  intro ⟨hind, _⟩
  simp [m01] at hind

/-- Negative witness: `{0, 1}` is independent in `m01` but not `wSigned`-optimal. -/
example : ¬ IsWeightOpt m01 wSigned {0, 1} := by
  intro ⟨_, hmax⟩
  have hle := hmax {0} (by simp [m01])
  have h0 : ∑ e ∈ ({0} : Finset (Fin 3)), wSigned e = 3 := by decide
  have h01 : ∑ e ∈ ({0, 1} : Finset (Fin 3)), wSigned e = 1 := by decide
  omega

/-- Frank strong duality on distinct proper ground sets `freeOn {0, 1}` and `freeOn {1, 2}`: the
optimal common independent weight for `wSplit` is `4` (only `1` lies in both ground sets). -/
example : ∃ (I : Finset (Fin 3)) (w₁ w₂ : Fin 3 → ℤ),
    m01.Indep (I : Set (Fin 3)) ∧ m12.Indep (I : Set (Fin 3)) ∧
    (∀ e, w₁ e + w₂ e = wSplit e) ∧
    ∑ e ∈ I, wSplit e = 4 ∧
    maxIndepWeight m01 w₁ + maxIndepWeight m12 w₂ = 4 := by
  obtain ⟨hweak, I, w₁, w₂, hI₁, hI₂, hsum, heq⟩ := frank_maxWeight_eq_min_optSum m01 m12 wSplit
  have hlo : (4 : ℤ) ≤ maxIndepWeight m01 w₁ + maxIndepWeight m12 w₂ := by
    simpa [wSplit] using hweak {1} w₁ w₂ (by simp [m01]) (by simp [m12]) hsum
  have hhi : ∑ e ∈ I, wSplit e ≤ 4 := by
    have hsub : I ⊆ ({1} : Finset (Fin 3)) := fun x hx => by
      have hx₁ : x ∈ ({0, 1} : Set (Fin 3)) := (by simpa [m01] using hI₁ : (I : Set _) ⊆ _) hx
      have hx₂ : x ∈ ({1, 2} : Set (Fin 3)) := (by simpa [m12] using hI₂ : (I : Set _) ⊆ _) hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> simp_all
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp [wSplit]
  exact ⟨I, w₁, w₂, hI₁, hI₂, hsum, by omega, by omega⟩

private def famGood : Bool → Finset ℕ
  | false => {0, 2}
  | true => {1, 2}

private def famBad : Bool → Finset ℕ
  | false => {0, 2}
  | true => {0, 3}

/-- Positive Rado witness on the infinite ambient type `ℕ` with proper ground set `{0, 1}` and an
out-of-ground element `2` inside each `famGood b`. -/
example : ∀ J : Finset Bool,
    (J.card : ℕ∞) ≤ (Matroid.freeOn ({0, 1} : Set ℕ)).eRk (⋃ b ∈ J, (famGood b : Set ℕ)) := by
  refine (rado_transversal_iff (Matroid.freeOn ({0, 1} : Set ℕ)) famGood).mp ?_
  refine ⟨fun b => if b then 1 else 0, fun a b h => by cases a <;> cases b <;> simp_all,
    fun b => by cases b <;> simp [famGood], ?_⟩
  rw [Matroid.freeOn_indep_iff]
  rintro _ ⟨b, rfl⟩
  cases b <;> simp

/-- Negative Rado witness: `famBad` fails Rado's rank condition on `freeOn {0, 1}` because `2, 3`
lie outside the ground set. -/
example : ¬ (∀ J : Finset Bool,
    (J.card : ℕ∞) ≤ (Matroid.freeOn ({0, 1} : Set ℕ)).eRk (⋃ b ∈ J, (famBad b : Set ℕ))) := by
  intro hall
  obtain ⟨f, hinj, hmem, hind⟩ :=
    (rado_transversal_iff (Matroid.freeOn ({0, 1} : Set ℕ)) famBad).mpr hall
  rw [Matroid.freeOn_indep_iff] at hind
  have hf : f false = 0 := by
    have hm := hmem false
    have hg := hind ⟨false, rfl⟩
    simp only [famBad, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hm hg
    omega
  have ht : f true = 0 := by
    have hm := hmem true
    have hg := hind ⟨true, rfl⟩
    simp only [famBad, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hm hg
    omega
  exact Bool.noConfusion (hinj (hf.trans ht.symm))

/-- Frank weight splitting when `M₁.E = Set.univ : Set ℕ` is infinite and `M₁.E ∩ M₂.E = {0, 1}`
is finite: elements `≥ 2` with weight `100` in `M₁` are excluded from common independent sets, so
the split certifies optimal common weight `5` (attained at `{0}`). -/
example : ∃ (I : Finset ℕ) (w₁ w₂ : ℕ → ℤ),
    (∀ n, w₁ n + w₂ n = if n = 0 then 5 else if n = 1 then -2 else 100) ∧
    IsWeightOpt (Matroid.freeOn (Set.univ : Set ℕ)) w₁ I ∧
    IsWeightOpt (Matroid.freeOn ({0, 1} : Set ℕ)) w₂ I ∧
    ∑ n ∈ I, (if n = 0 then (5 : ℤ) else if n = 1 then -2 else 100) = 5 := by
  let w : ℕ → ℤ := fun n => if n = 0 then 5 else if n = 1 then -2 else 100
  have hfin : ((Matroid.freeOn (Set.univ : Set ℕ)).E ∩
      (Matroid.freeOn ({0, 1} : Set ℕ)).E).Finite := by simp
  obtain ⟨I, w₁, w₂, hsum, hOpt₁, hOpt₂⟩ :=
    frank_weighted_matroid_intersection (Matroid.freeOn Set.univ) (Matroid.freeOn {0, 1}) hfin w
  have hlo : (5 : ℤ) ≤ ∑ n ∈ I, w n := by
    have h1 := hOpt₁.2 {0} (by simp)
    have h2 := hOpt₂.2 {0} (by simp)
    have hsplit : ∑ n ∈ I, w n = (∑ n ∈ I, w₁ n) + ∑ n ∈ I, w₂ n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => (hsum n).symm
    have h0 : w₁ 0 + w₂ 0 = 5 := by simpa [w] using hsum 0
    simp only [Finset.sum_singleton] at h1 h2
    omega
  have hhi : ∑ n ∈ I, w n ≤ 5 := by
    have hsub : I ⊆ ({0, 1} : Finset ℕ) := fun n hn => by
      have : n ∈ ({0, 1} : Set ℕ) := (by simpa using hOpt₂.1 : (I : Set ℕ) ⊆ _) hn
      simpa using this
    have hle : ∑ n ∈ I, w n ≤ ∑ n ∈ I, (if n = 0 then (5 : ℤ) else 0) :=
      Finset.sum_le_sum fun n hn => by
        rcases Finset.mem_insert.mp (hsub hn) with rfl | h1
        · simp [w]
        · rw [Finset.mem_singleton.mp h1]
          simp [w]
    rw [Finset.sum_ite_eq'] at hle
    split_ifs at hle <;> omega
  exact ⟨I, w₁, w₂, hsum, hOpt₁, hOpt₂, le_antisymm hhi hlo⟩

end CslibFrontierTests.NashWilliamsAndRadoTransversal
