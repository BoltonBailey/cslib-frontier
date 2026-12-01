/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Best-First Monotone Prefix-Cost Search

This module formalizes generic best-first search over a nonempty finite candidate set `Ξ : Finset ι`
with a monotone non-decreasing prefix-cost table `v : ℕ → ι → ℝ` (original formalization of the
combinatorial core shared by best-first sphere decoding, A*-style prefix search, and minimum-metric
tree search).

Starting with every branch `j ∈ Ξ` at prefix length `1` (`Ξ.card` initial prefix nodes), each loop
iteration selects a branch minimizing the current prefix cost `v (len j) j` and increments its
length by `1` until a selected branch reaches target decision depth `depth`. Ties among branches of
equal minimum prefix cost are broken arbitrarily via classical choice (`Classical.choose`), so
`bestFirstLoop` and `bestFirstSearch` are `noncomputable`, and the visited-node count
`∑ j ∈ Ξ, res.finalLen j = Ξ.card + res.expansions` (initial nodes plus expansions) is sandwiched
between the counts of prefixes strictly cheaper than (`< d*`) and at most (`≤ d*`) the winning
decision-depth cost `d* = v depth res.winner`.

## Main definitions

* `Cslib.Algorithms.Lean.BestFirstPrefixSearch.SearchResult`: output record holding the selected
  `winner`, per-branch `finalLen`, and `expansions` performed.
* `Cslib.Algorithms.Lean.BestFirstPrefixSearch.bestFirstLoop` /
  `Cslib.Algorithms.Lean.BestFirstPrefixSearch.bestFirstSearch`: fuel-bounded best-first search
  expanding a minimum-cost branch until a branch reaches decision depth `depth`.

## Main results

* `Cslib.Algorithms.Lean.BestFirstPrefixSearch.bestFirstLoop_spec`: loop invariant tracking branch
  membership, depth, lengths, total visited-node conservation
  `∑ j ∈ Ξ, res.finalLen j = (∑ j ∈ Ξ, len j) + res.expansions`, optimality (`IsMinOn`), and
  strict/non-strict threshold pruning.
* `Cslib.Algorithms.Lean.BestFirstPrefixSearch.bestFirstSearch_optimality`: `bestFirstSearch`
  returns a member of `Ξ` that minimizes `v depth` on `Ξ` (`IsMinOn`).
* `Cslib.Algorithms.Lean.BestFirstPrefixSearch.bestFirstSearch_expansion_bounds`: expansion bounds
  `depth - 1 ≤ res.expansions ≤ Ξ.card * (depth - 1)` and visited-node bounds
  `Ξ.card + (depth - 1) ≤ ∑ j ∈ Ξ, res.finalLen j ≤ Ξ.card * depth`.
* `Cslib.Algorithms.Lean.BestFirstPrefixSearch.bestFirstSearch_pruning_sandwich`: threshold-pruning
  sandwich bounding `∑ j ∈ Ξ, res.finalLen j` between prefixes with cost `< d*` and `≤ d*`, where
  `d* = v depth res.winner`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Cslib.Algorithms.Lean.BestFirstPrefixSearch

/-- Output of a best-first prefix search run over candidate branches `ι`. -/
structure SearchResult (ι : Type*) where
  /-- Selected candidate branch returned when the search terminates. -/
  winner : ι
  /-- Final explored prefix length `finalLen j` for each candidate branch `j`. -/
  finalLen : ι → ℕ
  /-- Number of branch-expansion steps performed by the search loop. -/
  expansions : ℕ

/-- Classical selector returning a minimizer of `f` on a nonempty finite set `Ξ`. -/
private def chooseMin {ι : Type*} (Ξ : Finset ι) (hΞ : Ξ.Nonempty) (f : ι → ℝ) : ι :=
  Classical.choose (Finset.exists_min_image Ξ f hΞ)

private theorem chooseMin_mem {ι : Type*} (Ξ : Finset ι) (hΞ : Ξ.Nonempty) (f : ι → ℝ) :
    chooseMin Ξ hΞ f ∈ Ξ :=
  (Classical.choose_spec (Finset.exists_min_image Ξ f hΞ)).1

private theorem chooseMin_le {ι : Type*} (Ξ : Finset ι) (hΞ : Ξ.Nonempty) (f : ι → ℝ)
    {k : ι} (hk : k ∈ Ξ) :
    f (chooseMin Ξ hΞ f) ≤ f k :=
  (Classical.choose_spec (Finset.exists_min_image Ξ f hΞ)).2 k hk

/-- Fuel-bounded best-first search loop expanding a branch with smallest current prefix cost
`v (len j) j` (breaking ties by classical choice) until a selected branch reaches target depth
`depth` or `fuel` is exhausted. -/
def bestFirstLoop {ι : Type*} [DecidableEq ι] (Ξ : Finset ι) (hΞ : Ξ.Nonempty)
    (depth : ℕ) (v : ℕ → ι → ℝ) : ℕ → (ι → ℕ) → SearchResult ι
  | 0, len => ⟨chooseMin Ξ hΞ (fun j ↦ v (len j) j), len, 0⟩
  | fuel + 1, len =>
    let jMin := chooseMin Ξ hΞ (fun j ↦ v (len j) j)
    if len jMin = depth then ⟨jMin, len, 0⟩
    else
      let res := bestFirstLoop Ξ hΞ depth v fuel (Function.update len jMin (len jMin + 1))
      ⟨res.winner, res.finalLen, res.expansions + 1⟩

/-- Full best-first search initialized with every candidate branch at prefix length `1` and loop
fuel `depth * Ξ.card`. -/
def bestFirstSearch {ι : Type*} [DecidableEq ι] (Ξ : Finset ι) (hΞ : Ξ.Nonempty)
    (depth : ℕ) (v : ℕ → ι → ℝ) : SearchResult ι :=
  bestFirstLoop Ξ hΞ depth v (depth * Ξ.card) (fun _ ↦ 1)

private theorem bestFirstLoop_succ {ι : Type*} [DecidableEq ι] (Ξ : Finset ι) (hΞ : Ξ.Nonempty)
    (depth : ℕ) (v : ℕ → ι → ℝ) (fuel : ℕ) (len : ι → ℕ) :
    bestFirstLoop Ξ hΞ depth v (fuel + 1) len =
      let jMin := chooseMin Ξ hΞ (fun j ↦ v (len j) j)
      if len jMin = depth then ⟨jMin, len, 0⟩
      else
        let res :=
          bestFirstLoop Ξ hΞ depth v fuel (Function.update len jMin (len jMin + 1))
        ⟨res.winner, res.finalLen, res.expansions + 1⟩ :=
  rfl

/-- Unfolding equation expressing `bestFirstSearch` in terms of `bestFirstLoop`. -/
theorem bestFirstSearch_eq {ι : Type*} [DecidableEq ι] (Ξ : Finset ι) (hΞ : Ξ.Nonempty)
    (depth : ℕ) (v : ℕ → ι → ℝ) :
    bestFirstSearch Ξ hΞ depth v = bestFirstLoop Ξ hΞ depth v (depth * Ξ.card) (fun _ ↦ 1) := by
  rfl

/-- Exact loop invariant for `bestFirstLoop` under monotone non-decreasing prefix costs `v`. -/
theorem bestFirstLoop_spec {ι : Type*} [DecidableEq ι] (Ξ : Finset ι) (hΞ : Ξ.Nonempty)
    (depth : ℕ) (v : ℕ → ι → ℝ)
    (hv : ∀ j ∈ Ξ, ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → v l₁ j ≤ v l₂ j) :
    ∀ (fuel : ℕ) (len : ι → ℕ),
      (∀ j ∈ Ξ, len j ≤ depth) →
      (∑ j ∈ Ξ, (depth - len j)) < fuel →
      let res := bestFirstLoop Ξ hΞ depth v fuel len
      res.winner ∈ Ξ ∧
      res.finalLen res.winner = depth ∧
      (∀ j ∈ Ξ, len j ≤ res.finalLen j ∧ res.finalLen j ≤ depth) ∧
      (∑ j ∈ Ξ, res.finalLen j = (∑ j ∈ Ξ, len j) + res.expansions) ∧
      IsMinOn (v depth) (Ξ : Set ι) res.winner ∧
      (∀ j ∈ Ξ, ∀ i : ℕ, i < depth → v i j < v depth res.winner → i < res.finalLen j) ∧
      (∀ j ∈ Ξ, ∀ i : ℕ, len j ≤ i → i < depth → v depth res.winner < v i j →
        res.finalLen j ≤ i) := by
  intro fuel
  induction fuel with
  | zero =>
    intro len _ hfuel
    exact absurd hfuel (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro len hle hfuel
    dsimp only
    rw [bestFirstLoop_succ]
    set jMin := chooseMin Ξ hΞ (fun j ↦ v (len j) j)
    have hjMin_mem : jMin ∈ Ξ := chooseMin_mem Ξ hΞ (fun j ↦ v (len j) j)
    have hjMin_le : ∀ k ∈ Ξ, v (len jMin) jMin ≤ v (len k) k :=
      fun k hk ↦ chooseMin_le Ξ hΞ (fun j ↦ v (len j) j) hk
    by_cases hdone : len jMin = depth
    · rw [ite_eq_left hdone]
      have hopt : IsMinOn (v depth) (Ξ : Set ι) jMin := fun j hj ↦ by
        calc v depth jMin = v (len jMin) jMin := by rw [hdone]
          _ ≤ v (len j) j := hjMin_le j hj
          _ ≤ v depth j := hv j hj (hle j hj)
      refine ⟨hjMin_mem, hdone, fun j hj ↦ ⟨le_refl _, hle j hj⟩, by simp, hopt, ?_, ?_⟩
      · intro j hj i _ hlt
        by_contra hnot
        have hle_i : len j ≤ i := Nat.le_of_not_lt hnot
        have h1 : v (len j) j ≤ v i j := hv j hj hle_i
        have h2 : v depth jMin ≤ v (len j) j := by
          rw [← hdone]; exact hjMin_le j hj
        linarith
      · intro j _ i hji _ _
        exact hji
    · rw [ite_eq_right hdone]
      have hjMin_lt : len jMin < depth := Nat.lt_of_le_of_ne (hle jMin hjMin_mem) hdone
      let len' : ι → ℕ := Function.update len jMin (len jMin + 1)
      have hle' : ∀ j ∈ Ξ, len' j ≤ depth := by
        intro j hj
        by_cases h : j = jMin
        · subst h; simp [len']; omega
        · simp [len', h, hle j hj]
      have hrem : ∑ j ∈ Ξ, (depth - len' j) + 1 = ∑ j ∈ Ξ, (depth - len j) := by
        have hsplit1 := Finset.add_sum_erase Ξ (fun j ↦ depth - len' j) hjMin_mem
        have hsplit2 := Finset.add_sum_erase Ξ (fun j ↦ depth - len j) hjMin_mem
        have herase : ∑ j ∈ Ξ.erase jMin, (depth - len' j) =
            ∑ j ∈ Ξ.erase jMin, (depth - len j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [len', (Finset.mem_erase.mp hj).1]
        have hval : depth - len' jMin + 1 = depth - len jMin := by
          simp [len']
          omega
        rw [← hsplit1, ← hsplit2, herase]
        omega
      have hfuel' : (∑ j ∈ Ξ, (depth - len' j)) < fuel := by omega
      set res := bestFirstLoop Ξ hΞ depth v fuel len'
      obtain ⟨hout_mem, hout_len, hbounds, hsum, hopt, hlow, hhigh⟩ := ih len' hle' hfuel'
      have hsum_len' : ∑ j ∈ Ξ, len' j = (∑ j ∈ Ξ, len j) + 1 := by
        have hsplit1 := Finset.add_sum_erase Ξ len' hjMin_mem
        have hsplit2 := Finset.add_sum_erase Ξ len hjMin_mem
        have herase : ∑ j ∈ Ξ.erase jMin, len' j = ∑ j ∈ Ξ.erase jMin, len j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [len', (Finset.mem_erase.mp hj).1]
        have hval : len' jMin = len jMin + 1 := by simp [len']
        rw [← hsplit1, ← hsplit2, herase, hval]
        omega
      refine ⟨hout_mem, hout_len, ?_, ?_, hopt, hlow, ?_⟩
      · intro j hj
        have hstep : len j ≤ len' j := by
          by_cases h : j = jMin
          · subst h; simp [len']
          · simp [len', h]
        exact ⟨hstep.trans (hbounds j hj).1, (hbounds j hj).2⟩
      · dsimp only
        rw [hsum, hsum_len']
        ring
      · intro j hj i hji hi hlt
        refine hhigh j hj i ?_ hi hlt
        by_cases h : j = jMin
        · subst h
          simp only [len', Function.update_self]
          by_contra hnot
          have heq : len jMin = i := by omega
          have h2 : v (len jMin) jMin ≤ v (len res.winner) res.winner :=
            hjMin_le _ hout_mem
          have h3 : v (len res.winner) res.winner ≤ v depth res.winner :=
            hv _ hout_mem (hle _ hout_mem)
          rw [heq] at h2
          linarith
        · simpa [len', h] using hji

private theorem bestFirstSearch_fuel_lt {ι : Type*} (Ξ : Finset ι) (hΞ : Ξ.Nonempty)
    {depth : ℕ} (hdepth : 1 ≤ depth) :
    ∑ _j ∈ Ξ, (depth - 1) < depth * Ξ.card := by
  rw [Finset.sum_const, smul_eq_mul]
  have hlt : depth - 1 < depth := by omega
  calc Ξ.card * (depth - 1) < Ξ.card * depth := Nat.mul_lt_mul_of_pos_left hlt hΞ.card_pos
    _ = depth * Ξ.card := Nat.mul_comm _ _

private theorem bestFirstSearch_spec {ι : Type*} [DecidableEq ι] (Ξ : Finset ι)
    (hΞ : Ξ.Nonempty) {depth : ℕ} (hdepth : 1 ≤ depth) (v : ℕ → ι → ℝ)
    (hv : ∀ j ∈ Ξ, ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → v l₁ j ≤ v l₂ j) :
    let res := bestFirstSearch Ξ hΞ depth v
    res.winner ∈ Ξ ∧
    res.finalLen res.winner = depth ∧
    (∀ j ∈ Ξ, 1 ≤ res.finalLen j ∧ res.finalLen j ≤ depth) ∧
    (∑ j ∈ Ξ, res.finalLen j = Ξ.card + res.expansions) ∧
    IsMinOn (v depth) (Ξ : Set ι) res.winner ∧
    (∀ j ∈ Ξ, ∀ i : ℕ, i < depth → v i j < v depth res.winner → i < res.finalLen j) ∧
    (∀ j ∈ Ξ, ∀ i : ℕ, 1 ≤ i → i < depth → v depth res.winner < v i j →
      res.finalLen j ≤ i) := by
  simpa [bestFirstSearch_eq] using
    bestFirstLoop_spec Ξ hΞ depth v hv (depth * Ξ.card) (fun _ ↦ 1)
      (fun _ _ ↦ hdepth) (bestFirstSearch_fuel_lt Ξ hΞ hdepth)

/-- Exact optimality of `bestFirstSearch` at decision depth `depth ≥ 1`: the selected branch
belongs to `Ξ` and minimizes `v depth` on `Ξ`. -/
theorem bestFirstSearch_optimality {ι : Type*} [DecidableEq ι] (Ξ : Finset ι) (hΞ : Ξ.Nonempty)
    {depth : ℕ} (hdepth : 1 ≤ depth) (v : ℕ → ι → ℝ)
    (hv : ∀ j ∈ Ξ, ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → v l₁ j ≤ v l₂ j) :
    let res := bestFirstSearch Ξ hΞ depth v
    res.winner ∈ Ξ ∧ IsMinOn (v depth) (Ξ : Set ι) res.winner := by
  obtain ⟨hout_mem, _, _, _, hopt, _, _⟩ := bestFirstSearch_spec Ξ hΞ hdepth v hv
  exact ⟨hout_mem, hopt⟩

/-- Exact visited-node count identity for `bestFirstSearch`: the sum of final prefix lengths over
`Ξ` equals `Ξ.card + res.expansions`. -/
theorem bestFirstSearch_visited_eq {ι : Type*} [DecidableEq ι] (Ξ : Finset ι) (hΞ : Ξ.Nonempty)
    {depth : ℕ} (hdepth : 1 ≤ depth) (v : ℕ → ι → ℝ)
    (hv : ∀ j ∈ Ξ, ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → v l₁ j ≤ v l₂ j) :
    let res := bestFirstSearch Ξ hΞ depth v
    ∑ j ∈ Ξ, res.finalLen j = Ξ.card + res.expansions :=
  (bestFirstSearch_spec Ξ hΞ hdepth v hv).2.2.2.1

/-- Node-expansion and visited-node count bounds for `bestFirstSearch`. -/
theorem bestFirstSearch_expansion_bounds {ι : Type*} [DecidableEq ι] (Ξ : Finset ι)
    (hΞ : Ξ.Nonempty) {depth : ℕ} (hdepth : 1 ≤ depth) (v : ℕ → ι → ℝ)
    (hv : ∀ j ∈ Ξ, ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → v l₁ j ≤ v l₂ j) :
    let res := bestFirstSearch Ξ hΞ depth v
    depth - 1 ≤ res.expansions ∧
    res.expansions ≤ Ξ.card * (depth - 1) ∧
    Ξ.card + (depth - 1) ≤ ∑ j ∈ Ξ, res.finalLen j ∧
    ∑ j ∈ Ξ, res.finalLen j ≤ Ξ.card * depth := by
  obtain ⟨hout_mem, hout_len, hbounds, hvisited, _, _, _⟩ := bestFirstSearch_spec Ξ hΞ hdepth v hv
  set res := bestFirstSearch Ξ hΞ depth v
  have hsum_le : ∑ j ∈ Ξ, res.finalLen j ≤ Ξ.card * depth := by
    calc ∑ j ∈ Ξ, res.finalLen j
        ≤ ∑ _j ∈ Ξ, depth := Finset.sum_le_sum fun j hj ↦ (hbounds j hj).2
      _ = Ξ.card * depth := by simp
  have hsum_ge : Ξ.card + (depth - 1) ≤ ∑ j ∈ Ξ, res.finalLen j := by
    have hsplit := Finset.add_sum_erase Ξ res.finalLen hout_mem
    have herase : Ξ.card - 1 ≤ ∑ j ∈ Ξ.erase res.winner, res.finalLen j := by
      calc Ξ.card - 1 = (Ξ.erase res.winner).card := (Finset.card_erase_of_mem hout_mem).symm
        _ = ∑ _j ∈ Ξ.erase res.winner, 1 := by simp
        _ ≤ ∑ j ∈ Ξ.erase res.winner, res.finalLen j :=
            Finset.sum_le_sum fun j hj ↦ (hbounds j (Finset.mem_of_mem_erase hj)).1
    have hcard_pos : 1 ≤ Ξ.card := hΞ.card_pos
    rw [← hsplit, hout_len]
    omega
  refine ⟨by omega, ?_, hsum_ge, hsum_le⟩
  have hmul : Ξ.card + Ξ.card * (depth - 1) = Ξ.card * depth := by
    have := Nat.mul_sub_one Ξ.card depth
    have hle_mul : Ξ.card ≤ Ξ.card * depth := Nat.le_mul_of_pos_right Ξ.card (by omega)
    omega
  omega

/-- Threshold-pruning sandwich bounds for `bestFirstSearch` in terms of the winning cost
`dStar = v depth res.winner`. -/
theorem bestFirstSearch_pruning_sandwich {ι : Type*} [DecidableEq ι] (Ξ : Finset ι)
    (hΞ : Ξ.Nonempty) {depth : ℕ} (hdepth : 1 ≤ depth) (v : ℕ → ι → ℝ)
    (hv : ∀ j ∈ Ξ, ∀ {l₁ l₂ : ℕ}, l₁ ≤ l₂ → v l₁ j ≤ v l₂ j) :
    let res := bestFirstSearch Ξ hΞ depth v
    let dStar := v depth res.winner
    Ξ.card + ∑ j ∈ Ξ, ((Finset.Ico 1 depth).filter (fun i ↦ v i j < dStar)).card ≤
      ∑ j ∈ Ξ, res.finalLen j ∧
    ∑ j ∈ Ξ, res.finalLen j ≤
      Ξ.card + ∑ j ∈ Ξ, ((Finset.Ico 1 depth).filter (fun i ↦ v i j ≤ dStar)).card := by
  obtain ⟨_, _, hbounds, _, _, hlow, hhigh⟩ := bestFirstSearch_spec Ξ hΞ hdepth v hv
  set res := bestFirstSearch Ξ hΞ depth v
  set dStar := v depth res.winner
  have hbranch : ∀ j ∈ Ξ,
      1 + ((Finset.Ico 1 depth).filter (fun i ↦ v i j < dStar)).card ≤ res.finalLen j ∧
      res.finalLen j ≤ 1 + ((Finset.Ico 1 depth).filter (fun i ↦ v i j ≤ dStar)).card := by
    intro j hj
    obtain ⟨hlen1, hlen2⟩ := hbounds j hj
    constructor
    · have hsub : (Finset.Ico 1 depth).filter (fun i ↦ v i j < dStar) ⊆
          Finset.Ico 1 (res.finalLen j) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hIco, hlt⟩
        rcases Finset.mem_Ico.mp hIco with ⟨h1, hlt_d⟩
        exact Finset.mem_Ico.mpr ⟨h1, hlow j hj i hlt_d hlt⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
    · have hsub : Finset.Ico 1 (res.finalLen j) ⊆
          (Finset.Ico 1 depth).filter (fun i ↦ v i j ≤ dStar) := by
        intro i hi
        rcases Finset.mem_Ico.mp hi with ⟨h1, hlt_fL⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, lt_of_lt_of_le hlt_fL hlen2⟩, ?_⟩
        by_contra hnot
        have hgt : dStar < v i j := lt_of_not_ge hnot
        have hle_i := hhigh j hj i h1 (lt_of_lt_of_le hlt_fL hlen2) hgt
        omega
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hcard
      omega
  constructor
  · calc Ξ.card + ∑ j ∈ Ξ, ((Finset.Ico 1 depth).filter (fun i ↦ v i j < dStar)).card
        = ∑ j ∈ Ξ, (1 + ((Finset.Ico 1 depth).filter (fun i ↦ v i j < dStar)).card) := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ ∑ j ∈ Ξ, res.finalLen j := Finset.sum_le_sum fun j hj ↦ (hbranch j hj).1
  · calc ∑ j ∈ Ξ, res.finalLen j
        ≤ ∑ j ∈ Ξ, (1 + ((Finset.Ico 1 depth).filter (fun i ↦ v i j ≤ dStar)).card) :=
          Finset.sum_le_sum fun j hj ↦ (hbranch j hj).2
      _ = Ξ.card + ∑ j ∈ Ξ, ((Finset.Ico 1 depth).filter (fun i ↦ v i j ≤ dStar)).card := by
          rw [Finset.sum_add_distrib]; simp

end Cslib.Algorithms.Lean.BestFirstPrefixSearch
