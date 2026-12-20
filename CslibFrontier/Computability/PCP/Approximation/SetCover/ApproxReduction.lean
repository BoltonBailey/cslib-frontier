/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.SetCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Foundations.Data.Rat.Approximation

/-!
# Approximation-preserving reductions and Set Cover gap problems

General minimization-problem interface (`MinOptProblem`), approximation guarantees (`IsApprox`),
approximation-preserving reductions (`ApproxPreservingReducible`), and the gap promise problems for
unweighted and weighted Set Cover (`GapSetCover`, `GapWeightedSetCover`), formulated for this
library's multi-tape polynomial-time model.

An approximation-preserving reduction between minimization problems maps instances in polynomial
time and lifts feasible solutions back in polynomial time while controlling the blowup of the
approximation ratio (`ApproxPreservingReducible.comp_isApprox`). This directly yields a reduction
from unweighted Set Cover to weighted Set Cover by assigning unit weights
(`approxPreservingReducible_setCover_weightedSetCover`,
`polyTimeReducible_GapSetCover_GapWeightedSetCover`).

Hardness of `GapSetCover` at gap `r` rules out polynomial-time `ρ`-approximation algorithms for
every `0 ≤ ρ < r` unless `P = NP` (`P_eq_NP_of_setCover_approx`,
`P_eq_NP_of_weightedSetCover_approx`), using rational thresholds between `ρ` and `r` so the
induced decider runs in native multi-tape polynomial time.

## Main definitions

* `Cslib.Complexity.MinOptProblem`: minimization problems with induced gap promise problems
  (`gapProblem`) and approximation ratios (`IsApprox`).
* `Cslib.Complexity.ApproxPreservingReducible`: polynomial-time approximation-preserving reductions
  between minimization problems, closed under identity and composition.
* `Cslib.Complexity.minSetCover`, `Cslib.Complexity.minWeightedSetCover`: optimization-problem
  views of unweighted and weighted Set Cover.
* `Cslib.Complexity.GapSetCoverFn`, `Cslib.Complexity.GapSetCover`,
  `Cslib.Complexity.GapWeightedSetCoverFn`, `Cslib.Complexity.GapWeightedSetCover`: Set Cover
  gap promise problems on coverable instances.

## Main results

* `Cslib.Complexity.ApproxPreservingReducible.refl`,
  `Cslib.Complexity.ApproxPreservingReducible.trans`,
  `Cslib.Complexity.ApproxPreservingReducible.comp_isApprox`: composition and algorithm transfer.
* `Cslib.Complexity.approxPreservingReducible_setCover_weightedSetCover`,
  `Cslib.Complexity.polyTimeReducible_GapSetCover_GapWeightedSetCover`: unweighted Set Cover
  reduces to weighted Set Cover preserving approximation and gap.
* `Cslib.Complexity.P_eq_NP_of_setCover_approx`,
  `Cslib.Complexity.P_eq_NP_of_weightedSetCover_approx`: `ρ`-approximation with `ρ < r` implies
  `P = NP` whenever `GapSetCover r` (resp. `GapWeightedSetCover r`) is `NP`-hard.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Optimization problems and approximation-preserving reductions -/

/-- A combinatorial minimization problem over valid instances `IsValid`, feasible solutions
`Feasible`, real cost `cost`, and attained optimum `opt`. -/
structure MinOptProblem (Instance Solution : Type) where
  /-- Predicate picking out well-formed/feasible instances. -/
  IsValid : Instance → Prop
  /-- Feasible solutions for a given instance. -/
  Feasible : Instance → Solution → Prop
  /-- Objective cost to minimize. -/
  cost : Instance → Solution → ℝ
  /-- Optimal value on an instance. -/
  opt : Instance → ℝ
  /-- Every feasible solution on a valid instance costs at least `opt`. -/
  opt_le : ∀ x y, IsValid x → Feasible x y → opt x ≤ cost x y
  /-- Valid instances admit a feasible solution achieving `opt`. -/
  exists_opt : ∀ x, IsValid x → ∃ y, Feasible x y ∧ cost x y = opt x

/-- The gap promise problem induced by a minimization problem `P` with completeness threshold `c`
and soundness threshold `s`, restricted to valid instances. -/
@[expose] noncomputable def MinOptProblem.gapProblem {α σ : Type} (P : MinOptProblem α σ)
    (c s : α → ℝ) : PromiseProblem α :=
  (PromiseProblem.gapMin P.opt c s).restrict {x | P.IsValid x}

/-- An algorithm `A` is a `ρ`-approximation for minimization problem `P` when on every valid
instance it returns a feasible solution of cost at most `ρ x * P.opt x`. -/
@[expose] def MinOptProblem.IsApprox {α σ : Type} (P : MinOptProblem α σ) (ρ : α → ℝ)
    (A : α → σ) : Prop :=
  ∀ x, P.IsValid x → P.Feasible x (A x) ∧ P.cost x (A x) ≤ ρ x * P.opt x

/-- Polynomial-time **approximation-preserving reduction** from minimization problem `P₁` to `P₂`
with ratio transformer `g : α₁ → ℝ → ℝ`: polynomial-time maps `toInst` and `liftSol` preserve
validity and feasibility and transform any `ρ₂`-approximate solution of `toInst x` into a
`g x ρ₂`-approximate solution of `x`. -/
@[expose] def ApproxPreservingReducible {α₁ α₂ σ₁ σ₂ : Type}
    (P₁ : MinOptProblem α₁ σ₁) (P₂ : MinOptProblem α₂ σ₂)
    (encα₁ : α₁ ↪ List Bool) (encα₂ : α₂ ↪ List Bool)
    (encσ₁ : σ₁ ↪ List Bool) (encσ₂ : σ₂ ↪ List Bool)
    (g : α₁ → ℝ → ℝ) : Prop :=
  ∃ (toInst : α₁ → α₂) (liftSol : α₁ → σ₂ → σ₁),
    ComputableInPolyTime toInst encα₁ encα₂ ∧
    ComputableInPolyTime (fun p : α₁ × σ₂ => liftSol p.1 p.2) (encProd encα₁ encσ₂) encσ₁ ∧
    (∀ x, P₁.IsValid x → P₂.IsValid (toInst x)) ∧
    (∀ x y₂, P₁.IsValid x → P₂.Feasible (toInst x) y₂ → P₁.Feasible x (liftSol x y₂)) ∧
    (∀ x ρ₂ y₂, P₁.IsValid x → P₂.Feasible (toInst x) y₂ →
      P₂.cost (toInst x) y₂ ≤ ρ₂ * P₂.opt (toInst x) →
      P₁.cost x (liftSol x y₂) ≤ g x ρ₂ * P₁.opt x)

namespace ApproxPreservingReducible

/-- Identity approximation-preserving reduction. -/
theorem refl {α σ : Type} (P : MinOptProblem α σ) (encα : α ↪ List Bool)
    (encσ : σ ↪ List Bool) :
    ApproxPreservingReducible P P encα encα encσ encσ (fun _ ρ => ρ) :=
  ⟨id, fun _ y => y, by polytime, by polytime, fun _ => id, fun _ _ _ => id, fun _ _ _ _ _ => id⟩

/-- Transitivity of approximation-preserving reductions. -/
theorem trans {α₁ α₂ α₃ σ₁ σ₂ σ₃ : Type}
    {P₁ : MinOptProblem α₁ σ₁} {P₂ : MinOptProblem α₂ σ₂} {P₃ : MinOptProblem α₃ σ₃}
    {encα₁ : α₁ ↪ List Bool} {encα₂ : α₂ ↪ List Bool} {encα₃ : α₃ ↪ List Bool}
    {encσ₁ : σ₁ ↪ List Bool} {encσ₂ : σ₂ ↪ List Bool} {encσ₃ : σ₃ ↪ List Bool}
    {g₁ : α₁ → ℝ → ℝ} {g₂ : ℝ → ℝ}
    (h₁₂ : ApproxPreservingReducible P₁ P₂ encα₁ encα₂ encσ₁ encσ₂ g₁)
    (h₂₃ : ApproxPreservingReducible P₂ P₃ encα₂ encα₃ encσ₂ encσ₃ (fun _ => g₂)) :
    ApproxPreservingReducible P₁ P₃ encα₁ encα₃ encσ₁ encσ₃ (fun x ρ => g₁ x (g₂ ρ)) := by
  obtain ⟨f₁₂, l₁₂, hf₁₂, hl₁₂, hv₁₂, hfe₁₂, hcost₁₂⟩ := h₁₂
  obtain ⟨f₂₃, l₂₃, hf₂₃, hl₂₃, hv₂₃, hfe₂₃, hcost₂₃⟩ := h₂₃
  exact ⟨f₂₃ ∘ f₁₂, fun x y₃ => l₁₂ x (l₂₃ (f₁₂ x) y₃), by polytime, by polytime,
    fun x hx => hv₂₃ _ (hv₁₂ x hx), fun x y hx hy => hfe₁₂ x _ hx (hfe₂₃ _ y (hv₁₂ x hx) hy),
    fun x ρ y hx hy hb =>
      hcost₁₂ x _ _ hx (hfe₂₃ _ y (hv₁₂ x hx) hy) (hcost₂₃ _ ρ y (hv₁₂ x hx) hy hb)⟩

/-- Pulling a polynomial-time `ρ₂`-approximation algorithm back through an
approximation-preserving reduction yields a polynomial-time approximation algorithm for `P₁`. -/
theorem comp_isApprox {α₁ α₂ σ₁ σ₂ : Type}
    {P₁ : MinOptProblem α₁ σ₁} {P₂ : MinOptProblem α₂ σ₂}
    {encα₁ : α₁ ↪ List Bool} {encα₂ : α₂ ↪ List Bool}
    {encσ₁ : σ₁ ↪ List Bool} {encσ₂ : σ₂ ↪ List Bool}
    {g : α₁ → ℝ → ℝ}
    (hred : ApproxPreservingReducible P₁ P₂ encα₁ encα₂ encσ₁ encσ₂ g)
    {A₂ : α₂ → σ₂} {ρ₂ : α₂ → ℝ}
    (hA₂ : ComputableInPolyTime A₂ encα₂ encσ₂)
    (happrox : P₂.IsApprox ρ₂ A₂) :
    ∃ A₁ : α₁ → σ₁, ComputableInPolyTime A₁ encα₁ encσ₁ ∧
      P₁.IsApprox (fun x => g x (ρ₂ (Classical.choose hred x))) A₁ := by
  classical
  obtain ⟨l, hf, hl, hv, hfe, hcost⟩ := Classical.choose_spec hred
  exact ⟨fun x => l x (A₂ (Classical.choose hred x)), by polytime, fun x hx =>
    let ⟨hfeas, hratio⟩ := happrox _ (hv x hx)
    ⟨hfe x _ hx hfeas, hcost x _ _ hx hfeas hratio⟩⟩

end ApproxPreservingReducible

/-! ### Set Cover optimization problems and gap promise problems -/

private theorem coverIndices_isCover_of_isCoverList {S : SetSystem} {I : List ℕ}
    (hI : S.isCoverList I = true) :
    S.IsCover (Finset.univ.filter fun i : Fin S.sets.length => (i : ℕ) ∈ I.toFinset) :=
  fun u hu =>
    let ⟨i, hiI, hi, hui⟩ := ((S.isCoverList_eq_true_iff I).1 hI).2 u hu
    ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hiI⟩, hui⟩

private theorem card_coverIndices_le_length (S : SetSystem) (I : List ℕ) :
    (Finset.univ.filter fun i : Fin S.sets.length => (i : ℕ) ∈ I.toFinset).card ≤ I.length :=
  (card_filter_mem_le_card I.toFinset).trans (List.toFinset_card_le I)

/-- Minimization problem view of unweighted Set Cover with index-list witnesses. -/
@[expose] noncomputable def minSetCover : MinOptProblem SetSystem (List ℕ) where
  IsValid := SetSystem.Coverable
  Feasible S I := S.isCoverList I = true
  cost _ I := (I.length : ℝ)
  opt S := (S.optCoverSize : ℝ)
  opt_le S I _ hI := by
    exact_mod_cast (SetSystem.optCoverSize_le (coverIndices_isCover_of_isCoverList hI)).trans
      (card_coverIndices_le_length S I)
  exists_opt S hS := by
    obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hS
    refine ⟨(C.image Fin.val).toList, (S.isCoverList_eq_true_iff _).2 ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rw [Finset.mem_toList] at hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
      exact j.isLt
    · intro u hu
      obtain ⟨j, hjC, huj⟩ := hC u hu
      exact ⟨j, Finset.mem_toList.2 (Finset.mem_image.2 ⟨j, hjC, rfl⟩), j.isLt, huj⟩
    · simp only [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective, hcard]

private theorem minWeightedSetCover_opt_le (W : WeightedSetSystem) (I : List ℕ)
    (hI : W.toSetSystem.isCoverList I = true) :
    (W.optCoverWeight : ℝ) ≤ ((I.map fun i => (W.sets.getD i ⟨[], 0⟩).weight).sum : ℝ) := by
  obtain ⟨hlt, hcov'⟩ := (W.toSetSystem.isCoverList_eq_true_iff I).1 hI
  have hcov : W.IsCover (Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ I.toFinset) :=
    fun u hu => let ⟨i, hiI, hi, hui⟩ := hcov' u hu
      ⟨⟨i, by simpa [WeightedSetSystem.toSetSystem] using hi⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hiI⟩,
        by simpa [WeightedSetSystem.toSetSystem] using hui⟩
  have hwt : W.coverWeight (Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ I.toFinset) =
      (I.dedup.map fun i => (W.sets.getD i ⟨[], 0⟩).weight).sum := by
    rw [WeightedSetSystem.coverWeight, ← List.sum_toFinset _ (List.nodup_dedup I)]
    refine Finset.sum_nbij Fin.val (fun _ hi => by simpa using (Finset.mem_filter.1 hi).2)
      (fun _ _ _ _ h => Fin.ext h) (fun x hx => ⟨⟨x, by
        simpa [WeightedSetSystem.toSetSystem] using hlt x (by simpa using hx)⟩,
        by simpa using hx, rfl⟩) fun _ _ => by simp
  exact_mod_cast (WeightedSetSystem.optCoverWeight_le hcov).trans
    (hwt.trans_le (((List.dedup_sublist I).map _).sum_le_sum fun _ _ => Nat.zero_le _))

private theorem minWeightedSetCover_exists_opt (W : WeightedSetSystem) (hW : W.Coverable) :
    ∃ I, W.toSetSystem.isCoverList I = true ∧
      ((I.map fun i => (W.sets.getD i ⟨[], 0⟩).weight).sum : ℝ) = (W.optCoverWeight : ℝ) := by
  obtain ⟨C, hC, hwt⟩ := WeightedSetSystem.exists_isCover_optCoverWeight hW
  refine ⟨(C.image Fin.val).toList, (W.toSetSystem.isCoverList_eq_true_iff _).2 ⟨fun i hi => ?_,
    fun u hu => let ⟨j, hjC, huj⟩ := hC u hu
      ⟨j, Finset.mem_toList.2 (Finset.mem_image_of_mem _ hjC),
        by simp [WeightedSetSystem.toSetSystem, j.isLt],
        by simpa [WeightedSetSystem.toSetSystem] using huj⟩⟩, ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hi)
    simp [WeightedSetSystem.toSetSystem]
  · rw [← hwt, WeightedSetSystem.coverWeight, Nat.cast_inj,
      ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
      Finset.sum_image fun _ _ _ _ h => Fin.ext h]
    exact Finset.sum_congr rfl fun _ _ => by simp

/-- Minimization problem view of weighted Set Cover with index-list witnesses. -/
@[expose] noncomputable def minWeightedSetCover : MinOptProblem WeightedSetSystem (List ℕ) where
  IsValid := WeightedSetSystem.Coverable
  Feasible W I := W.toSetSystem.isCoverList I = true
  cost W I := ((I.map fun i => (W.sets.getD i ⟨[], 0⟩).weight).sum : ℝ)
  opt W := (W.optCoverWeight : ℝ)
  opt_le W I _ hI := by exact minWeightedSetCover_opt_le W I hI
  exists_opt W hW := by exact minWeightedSetCover_exists_opt W hW

/-- Unweighted Set Cover gap problem with instance-dependent threshold ratio `r : SetSystem → ℝ`,
restricted to coverable set systems: yes-instances satisfy `optCoverSize x.system ≤ x.budget`,
while no-instances satisfy `x.budget < r x.system * x.budget ≤ optCoverSize x.system`. -/
@[expose] noncomputable def GapSetCoverFn (r : SetSystem → ℝ) : PromiseProblem SetCoverInstance :=
  (PromiseProblem.gapMin (fun x : SetCoverInstance => (x.system.optCoverSize : ℝ))
    (fun x => (x.budget : ℝ))
    (fun x => r x.system * x.budget)).restrict {x | x.system.Coverable}

/-- Unweighted Set Cover gap problem at constant ratio `r`. -/
@[expose] noncomputable def GapSetCover (r : ℝ) : PromiseProblem SetCoverInstance :=
  GapSetCoverFn (fun _ => r)

/-- Weighted Set Cover gap problem with instance-dependent threshold ratio
`r : WeightedSetSystem → ℝ`, restricted to coverable weighted set systems. -/
@[expose] noncomputable def GapWeightedSetCoverFn (r : WeightedSetSystem → ℝ) :
    PromiseProblem WeightedSetCoverInstance :=
  (PromiseProblem.gapMin (fun x : WeightedSetCoverInstance => (x.system.optCoverWeight : ℝ))
    (fun x => (x.budget : ℝ))
    (fun x => r x.system * x.budget)).restrict {x | x.system.Coverable}

/-- Weighted Set Cover gap problem at constant ratio `r`. -/
@[expose] noncomputable def GapWeightedSetCover (r : ℝ) :
    PromiseProblem WeightedSetCoverInstance :=
  GapWeightedSetCoverFn (fun _ => r)

theorem mem_yes_GapSetCoverFn {r : SetSystem → ℝ} {x : SetCoverInstance} :
    x ∈ (GapSetCoverFn r).yes ↔ x.system.Coverable ∧ x.system.optCoverSize ≤ x.budget := by
  simp only [GapSetCoverFn, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMin, Set.mem_ofPred_eq, Nat.cast_le, and_comm]

theorem mem_no_GapSetCoverFn {r : SetSystem → ℝ} {x : SetCoverInstance} :
    x ∈ (GapSetCoverFn r).no ↔
      x.system.Coverable ∧ r x.system * x.budget ≤ x.system.optCoverSize ∧
        (x.budget : ℝ) < r x.system * x.budget := by
  simp only [GapSetCoverFn, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMin, Set.mem_ofPred_eq, and_comm, and_left_comm]

theorem mem_yes_GapWeightedSetCoverFn {r : WeightedSetSystem → ℝ}
    {x : WeightedSetCoverInstance} :
    x ∈ (GapWeightedSetCoverFn r).yes ↔
      x.system.Coverable ∧ x.system.optCoverWeight ≤ x.budget := by
  simp only [GapWeightedSetCoverFn, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_yes_gapMin, Set.mem_ofPred_eq, Nat.cast_le, and_comm]

theorem mem_no_GapWeightedSetCoverFn {r : WeightedSetSystem → ℝ}
    {x : WeightedSetCoverInstance} :
    x ∈ (GapWeightedSetCoverFn r).no ↔
      x.system.Coverable ∧ r x.system * x.budget ≤ x.system.optCoverWeight ∧
        (x.budget : ℝ) < r x.system * x.budget := by
  simp only [GapWeightedSetCoverFn, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMin, Set.mem_ofPred_eq, and_comm, and_left_comm]

/-! ### Unweighted to Weighted Set Cover -/

/-- Equip every subset of `S : SetSystem` with weight `1`. -/
@[expose] def SetSystem.toWeighted (S : SetSystem) : WeightedSetSystem :=
  ⟨S.ground, S.sets.map fun A => ⟨A, 1⟩⟩

@[fun_prop] theorem computableInPolyTime_toWeighted :
    ComputableInPolyTime SetSystem.toWeighted encSetSystem encWeightedSetSystem := by
  fun_prop [SetSystem.toWeighted]

theorem toSetSystem_toWeighted (S : SetSystem) : S.toWeighted.toSetSystem = S := by
  simp [SetSystem.toWeighted, WeightedSetSystem.toSetSystem, Function.comp_def]

theorem coverable_toWeighted_iff (S : SetSystem) : S.toWeighted.Coverable ↔ S.Coverable := by
  rw [WeightedSetSystem.coverable_iff_toSetSystem, toSetSystem_toWeighted]

theorem optCoverWeight_toWeighted (S : SetSystem) :
    S.toWeighted.optCoverWeight = S.optCoverSize := by
  by_cases hS : S.Coverable
  · have hwt (C : Finset (Fin S.toWeighted.sets.length)) : S.toWeighted.coverWeight C = C.card := by
      have h1 (i : Fin S.toWeighted.sets.length) : S.toWeighted.sets[i.val].weight = 1 := by
        simp [SetSystem.toWeighted]
      simp [WeightedSetSystem.coverWeight, h1]
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC, hcard⟩ := SetSystem.exists_isCover_optCoverSize hS
      exact (WeightedSetSystem.optCoverWeight_le
          (C := C.image (Fin.cast (List.length_map _).symm)) fun u hu =>
            let ⟨i, hi, hui⟩ := hC u hu
            ⟨⟨i.val, by simp [SetSystem.toWeighted]⟩, Finset.mem_image.2 ⟨i, hi, rfl⟩,
              by simpa [SetSystem.toWeighted] using hui⟩).trans
        ((hwt _).trans_le (Finset.card_image_le.trans_eq hcard))
    · obtain ⟨C, hC, hopt⟩ := WeightedSetSystem.exists_isCover_optCoverWeight
        ((coverable_toWeighted_iff S).2 hS)
      exact (SetSystem.optCoverSize_le (C := C.image (Fin.cast (List.length_map _))) fun u hu =>
          let ⟨i, hi, hui⟩ := hC u hu
          ⟨⟨i.val, by simpa [SetSystem.toWeighted] using i.isLt⟩, Finset.mem_image.2 ⟨i, hi, rfl⟩,
            by simpa [SetSystem.toWeighted] using
              (show u ∈ S.toWeighted.sets[i.val].elements from hui)⟩).trans
        (Finset.card_image_le.trans_eq ((hwt _).symm.trans hopt))
  · rw [WeightedSetSystem.optCoverWeight_eq_zero_of_not_coverable
      (mt (coverable_toWeighted_iff S).1 hS), SetSystem.optCoverSize_eq_zero_of_not_coverable hS]

/-- **Unweighted Set Cover approximation-preservingly reduces to Weighted Set Cover** with unit
weights and identity ratio transformation. -/
theorem approxPreservingReducible_setCover_weightedSetCover :
    ApproxPreservingReducible minSetCover minWeightedSetCover
      encSetSystem encWeightedSetSystem (encList encNat) (encList encNat) (fun _ ρ => ρ) := by
  refine ⟨SetSystem.toWeighted, fun _ I => I, computableInPolyTime_toWeighted, snd _ _,
    fun S hS => (coverable_toWeighted_iff S).2 hS,
    fun _ _ _ hI => by simpa [minSetCover, minWeightedSetCover, toSetSystem_toWeighted] using hI,
    fun S ρ₂ I _ hI hcost => ?_⟩
  have hsum : (I.map fun i => (S.toWeighted.sets.getD i ⟨[], 0⟩).weight).sum = I.length := by
    rw [List.map_congr_left (g := fun _ => 1) fun i hi => by
      simp [SetSystem.toWeighted, show i < S.sets.length by
        simpa [WeightedSetSystem.toSetSystem, SetSystem.toWeighted] using
          ((S.toWeighted.toSetSystem.isCoverList_eq_true_iff I).1 hI).1 i hi]]
    simp
  simpa only [minSetCover, minWeightedSetCover, hsum, optCoverWeight_toWeighted] using hcost

/-- **Unweighted Set Cover gap reduces in polynomial time to Weighted Set Cover gap** with the
same threshold ratio `r`. -/
theorem polyTimeReducible_GapSetCover_GapWeightedSetCover (r : ℝ) :
    PromiseProblem.PolyTimeReducible encSetCover encWeightedSetCover
      (GapSetCover r) (GapWeightedSetCover r) :=
  ⟨fun x => ⟨x.system.toWeighted, x.budget⟩, by polytime,
    fun _ hx => by simpa only [GapSetCover, GapWeightedSetCover, mem_yes_GapSetCoverFn,
      mem_yes_GapWeightedSetCoverFn, coverable_toWeighted_iff, optCoverWeight_toWeighted] using hx,
    fun _ hx => by simpa only [GapSetCover, GapWeightedSetCover, mem_no_GapSetCoverFn,
      mem_no_GapWeightedSetCoverFn, coverable_toWeighted_iff, optCoverWeight_toWeighted] using hx⟩

/-! ### From Set Cover approximation algorithms to `P = NP` -/

private theorem gapOpt_mem_PromiseP_of_approx {α σ Inst : Type} {enc : α ↪ List Bool}
    {encInst : Inst ↪ List Bool} {sys : Inst → α} {budget : Inst → ℕ}
    {P : MinOptProblem α σ} {A : α → σ} {opt cost : α → ℕ} {ρ r : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < r)
    (hsys : ComputableInPolyTime sys encInst enc)
    (hbudget : ComputableInPolyTime budget encInst encNat)
    (hcost : ComputableInPolyTime cost enc encNat)
    (happrox : P.IsApprox (fun _ => ρ) A)
    (hopt : ∀ x, P.opt x = (opt x : ℝ)) (hcost_eq : ∀ x, P.cost x (A x) = (cost x : ℝ))
    (G : PromiseProblem Inst)
    (hyes : ∀ x, x ∈ G.yes → P.IsValid (sys x) ∧ opt (sys x) ≤ budget x)
    (hno : ∀ x, x ∈ G.no → P.IsValid (sys x) ∧ r * budget x ≤ opt (sys x) ∧
      (budget x : ℝ) < r * budget x) :
    G ∈ PromiseP encInst := by
  obtain ⟨p, q, hq, hlow, hhigh⟩ := exists_nat_div_nat_btwn (lt_of_le_of_lt hρ0 hρ) hρ
  have hlow := (lt_div_iff₀ (by positivity : (0 : ℝ) < q)).mp hlow
  have hhigh := (div_lt_iff₀ (by positivity : (0 : ℝ) < q)).mp hhigh
  refine mem_PromiseP_iff.2 ⟨fun x => decide (q * cost (sys x) ≤ p * budget x), by polytime,
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hxV, hk⟩ := hyes x hx
    have hub : (cost (sys x) : ℝ) ≤ ρ * opt (sys x) := hcost_eq _ ▸ hopt _ ▸ (happrox _ hxV).2
    exact decide_eq_true (by exact_mod_cast (by nlinarith [Nat.cast_le (α := ℝ).2 hk] :
      (q * cost (sys x) : ℝ) ≤ p * budget x))
  · obtain ⟨hxV, hopt_ge, hlt⟩ := hno x hx
    have hlb : (opt (sys x) : ℝ) ≤ cost (sys x) :=
      hcost_eq _ ▸ hopt _ ▸ P.opt_le _ _ hxV (happrox _ hxV).1
    have hk0 : (0 : ℝ) < budget x := (Nat.cast_nonneg _).lt_of_ne' fun h => by nlinarith
    exact decide_eq_false (not_le.2 (by exact_mod_cast (by nlinarith :
      (p : ℝ) * budget x < q * cost (sys x))))

/-- Any polynomial-time `ρ`-approximation algorithm (`0 ≤ ρ < r`) for unweighted Set Cover places
`GapSetCover r` in `PromiseP`. -/
theorem gapSetCover_mem_PromiseP_of_approx {A : SetSystem → List ℕ} {ρ r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < r)
    (hA : ComputableInPolyTime A encSetSystem (encList encNat))
    (happrox : minSetCover.IsApprox (fun _ => ρ) A) :
    GapSetCover r ∈ PromiseP encSetCover :=
  gapOpt_mem_PromiseP_of_approx hρ0 hρ encSetCover_system_deg.computableInPolyTime
    encSetCover_budget_deg.computableInPolyTime ((length_list_binary encNat).comp hA)
    happrox (fun _ => rfl) (fun _ => rfl) (GapSetCover r)
    (fun _ => mem_yes_GapSetCoverFn.1) (fun _ => mem_no_GapSetCoverFn.1)

/-- If `GapSetCover r` is `NP`-hard, no polynomial-time `ρ`-approximation algorithm with `0 ≤ ρ < r`
exists for unweighted Set Cover unless `P = NP`. -/
theorem P_eq_NP_of_setCover_approx {A : SetSystem → List ℕ} {ρ r : ℝ}
    (hhard : PromiseProblem.NPHard encSetCover (GapSetCover r))
    (hρ0 : 0 ≤ ρ) (hρ : ρ < r)
    (hA : ComputableInPolyTime A encSetSystem (encList encNat))
    (happrox : minSetCover.IsApprox (fun _ => ρ) A)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  hhard.P_eq_NP_of_mem_PromiseP (gapSetCover_mem_PromiseP_of_approx hρ0 hρ hA happrox) enc

/-- Any polynomial-time `ρ`-approximation algorithm (`0 ≤ ρ < r`) for weighted Set Cover places
`GapWeightedSetCover r` in `PromiseP`. -/
theorem gapWeightedSetCover_mem_PromiseP_of_approx {A : WeightedSetSystem → List ℕ} {ρ r : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < r)
    (hA : ComputableInPolyTime A encWeightedSetSystem (encList encNat))
    (happrox : minWeightedSetCover.IsApprox (fun _ => ρ) A) :
    GapWeightedSetCover r ∈ PromiseP encWeightedSetCover :=
  gapOpt_mem_PromiseP_of_approx hρ0 hρ encWeightedSetCover_system_deg.computableInPolyTime
    encWeightedSetCover_budget_deg.computableInPolyTime
    (binary_sum.comp (mapWithInput hA (encWeightedSet_weight_polyTime
      (listGetD_binary (⟨[], 0⟩ : WeightedSet) (by polytime) (by polytime)))))
    happrox (fun _ => rfl) (fun _ => rfl) (GapWeightedSetCover r)
    (fun _ => mem_yes_GapWeightedSetCoverFn.1) (fun _ => mem_no_GapWeightedSetCoverFn.1)

/-- If `GapWeightedSetCover r` is `NP`-hard, no polynomial-time `ρ`-approximation algorithm with
`0 ≤ ρ < r` exists for weighted Set Cover unless `P = NP`. -/
theorem P_eq_NP_of_weightedSetCover_approx {A : WeightedSetSystem → List ℕ} {ρ r : ℝ}
    (hhard : PromiseProblem.NPHard encWeightedSetCover (GapWeightedSetCover r))
    (hρ0 : 0 ≤ ρ) (hρ : ρ < r)
    (hA : ComputableInPolyTime A encWeightedSetSystem (encList encNat))
    (happrox : minWeightedSetCover.IsApprox (fun _ => ρ) A)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc :=
  hhard.P_eq_NP_of_mem_PromiseP (gapWeightedSetCover_mem_PromiseP_of_approx hρ0 hρ hA happrox) enc

end Cslib.Complexity
