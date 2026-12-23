/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.QueryComplexity.Yao
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Promise query complexity: deterministic and randomized decision trees

This module defines deterministic and randomized query complexity restricted to a promise domain
`P : Set (ι → Bool)` (as well as `Cslib.Complexity.PromiseProblem`), extending the canonical
`Cslib.DecisionTree.randomizedCost` framework without duplicating cost models:

* **Deterministic and randomized promise complexity**:
  `Cslib.DecisionTree.ComputesOn`, `Cslib.DecisionTree.complexityOn`,
  `Cslib.RandomizedDecisionTree.ComputesOn`, `Cslib.QueryComplexity.randomizedComplexityOn`, and
  `Cslib.QueryComplexity.promiseRandomizedComplexity` specialize
  `Cslib.RandomizedCost.simplexComplexity` to the promise relation `fun x z => x ∈ P → z = f x`.
* **Yao's minimax principle on a promise**:
  `Cslib.QueryComplexity.distributionalComplexityOn` and
  `Cslib.QueryComplexity.randomizedComplexityOn_eq_iSup_distributionalComplexityOn`, plus direct
  averaging lower bounds `Cslib.QueryComplexity.lt_randomizedComplexityOn_of_simplex` and
  `Cslib.QueryComplexity.lt_randomizedComplexityOn_of_distributional` [Yao1977].
-/

public section

open scoped NNReal

namespace Cslib

open Convexity

namespace DecisionTree

variable {ι β : Type*}

/-- A deterministic decision tree `t` computes `f` on the promise domain `P` when `t.eval x = f x`
for every `x ∈ P`. -/
@[expose] def ComputesOn (t : DecisionTree ι β) (P : Set (ι → Bool)) (f : (ι → Bool) → β) : Prop :=
  ∀ x ∈ P, t.eval x = f x

@[simp]
theorem computesOn_univ (t : DecisionTree ι β) (f : (ι → Bool) → β) :
    t.ComputesOn Set.univ f ↔ t.Computes f := by
  simp [ComputesOn, Computes]

theorem computesOn_mono {t : DecisionTree ι β} {P Q : Set (ι → Bool)} {f : (ι → Bool) → β}
    (hPQ : P ⊆ Q) (ht : t.ComputesOn Q f) : t.ComputesOn P f :=
  fun x hx => ht x (hPQ hx)

theorem computesOn_congr {t : DecisionTree ι β} {P : Set (ι → Bool)} {f g : (ι → Bool) → β}
    (hfg : ∀ x ∈ P, f x = g x) : t.ComputesOn P f ↔ t.ComputesOn P g :=
  ⟨fun ht x hx => (ht x hx).trans (hfg x hx), fun ht x hx => (ht x hx).trans (hfg x hx).symm⟩

theorem computesOn_promise_iff_solvedBy (t : DecisionTree ι Bool)
    (prob : Complexity.PromiseProblem (ι → Bool)) [DecidablePred (· ∈ prob.yes)] :
    t.ComputesOn prob.promise (fun x => decide (x ∈ prob.yes)) ↔ prob.SolvedBy t.eval := by
  refine ⟨fun ht => ⟨fun x hx => by simpa [hx] using ht x (Or.inl hx), fun x hx => ?_⟩,
    fun ht x hx => hx.elim (fun h => by simp [ht.1 x h, h]) fun h => ?_⟩
  · simpa [Set.disjoint_right.1 prob.disjoint hx] using ht x (Or.inr hx)
  · simp [ht.2 x h, Set.disjoint_right.1 prob.disjoint h]

section FiniteDet

variable [Finite ι]

private theorem exists_computesOn (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ d, ∃ t : DecisionTree ι β, t.ComputesOn P f ∧ t.depth ≤ d := by
  obtain ⟨t, ht, _⟩ := exists_computes_depth_eq_complexity f
  exact ⟨t.depth, t, fun x _ => ht x, le_rfl⟩

/-- Deterministic decision tree complexity of `f` restricted to the promise domain `P`. -/
noncomputable def complexityOn (P : Set (ι → Bool)) (f : (ι → Bool) → β) : ℕ :=
  open Classical in Nat.find (exists_computesOn P f)

theorem complexityOn_le_depth {P : Set (ι → Bool)} {f : (ι → Bool) → β} {t : DecisionTree ι β}
    (ht : t.ComputesOn P f) : complexityOn P f ≤ t.depth := by
  classical
  exact Nat.find_min' (exists_computesOn P f) ⟨t, ht, le_rfl⟩

theorem exists_computesOn_depth_eq_complexityOn (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι β, t.ComputesOn P f ∧ t.depth = complexityOn P f := by
  classical
  obtain ⟨t, ht, hd⟩ := Nat.find_spec (exists_computesOn P f)
  exact ⟨t, ht, le_antisymm hd (complexityOn_le_depth ht)⟩

theorem complexityOn_le_iff {P : Set (ι → Bool)} {f : (ι → Bool) → β} {d : ℕ} :
    complexityOn P f ≤ d ↔ ∃ t : DecisionTree ι β, t.ComputesOn P f ∧ t.depth ≤ d := by
  refine ⟨fun h => ?_, fun ⟨t, ht, hd⟩ => (complexityOn_le_depth ht).trans hd⟩
  obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn P f
  exact ⟨t, ht, hd ▸ h⟩

theorem complexityOn_mono {P Q : Set (ι → Bool)} {f : (ι → Bool) → β} (hPQ : P ⊆ Q) :
    complexityOn P f ≤ complexityOn Q f := by
  obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn Q f
  exact hd ▸ complexityOn_le_depth (DecisionTree.computesOn_mono hPQ ht)

theorem complexityOn_le_complexity (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    complexityOn P f ≤ complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  exact hd ▸ complexityOn_le_depth fun x _ => congrFun (computes_iff.1 ht) x

theorem complexityOn_univ (f : (ι → Bool) → β) :
    complexityOn Set.univ f = complexity f := by
  refine le_antisymm (complexityOn_le_complexity Set.univ f) ?_
  obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn Set.univ f
  exact hd ▸ complexity_le_depth ((computesOn_univ t f).1 ht)

theorem complexityOn_congr {P : Set (ι → Bool)} {f g : (ι → Bool) → β}
    (hfg : ∀ x ∈ P, f x = g x) : complexityOn P f = complexityOn P g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn P g
    exact hd ▸ complexityOn_le_depth ((DecisionTree.computesOn_congr hfg).2 ht)
  · obtain ⟨t, ht, hd⟩ := exists_computesOn_depth_eq_complexityOn P f
    exact hd ▸ complexityOn_le_depth ((DecisionTree.computesOn_congr hfg).1 ht)

end FiniteDet

end DecisionTree

namespace RandomizedDecisionTree

variable {ι β : Type*}

/-- A randomized decision tree `μ` computes `f` on `P` with error at most `ε` when
`μ.errorProb f x ≤ ε` for every `x ∈ P`. -/
@[expose] def ComputesOn (μ : RandomizedDecisionTree ι β) (ε : ℝ) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) : Prop :=
  ∀ x ∈ P, μ.errorProb f x ≤ ε

@[simp]
theorem computesOn_univ (μ : RandomizedDecisionTree ι β) (ε : ℝ) (f : (ι → Bool) → β) :
    μ.ComputesOn ε Set.univ f ↔ μ.Computes ε f := by
  simp [ComputesOn, Computes]

private theorem errorProb_promiseRel_pos (μ : RandomizedDecisionTree ι β) {P : Set (ι → Bool)}
    (f : (ι → Bool) → β) {x : ι → Bool} (hx : x ∈ P) :
    StdSimplex.errorProb (fun t : DecisionTree ι β => x ∈ P → t.eval x = f x) μ =
      μ.errorProb f x := by
  change StdSimplex.errorProb (fun t : DecisionTree ι β => x ∈ P → t.eval x = f x) μ =
    StdSimplex.errorProb (fun t : DecisionTree ι β => t.eval x = f x) μ
  congr 1
  ext t
  exact ⟨fun h => h hx, fun h _ => h⟩

private theorem errorProb_promiseRel_neg (μ : RandomizedDecisionTree ι β) {P : Set (ι → Bool)}
    (f : (ι → Bool) → β) {x : ι → Bool} (hx : x ∉ P) :
    StdSimplex.errorProb (fun t : DecisionTree ι β => x ∈ P → t.eval x = f x) μ = 0 :=
  StdSimplex.errorProb_eq_zero_iff.mpr fun _ _ hxP => absurd hxP hx

open Classical in
private theorem computesOn_iff_solves (μ : RandomizedDecisionTree ι β) (ε : ℝ≥0)
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    μ.ComputesOn (ε : ℝ) P f ↔
      ∀ x, StdSimplex.errorProb (fun t : DecisionTree ι β => x ∈ P → t.eval x = f x) μ ≤ ε :=
  ⟨fun h x => if hx : x ∈ P then (errorProb_promiseRel_pos μ f hx).trans_le (h x hx)
    else (errorProb_promiseRel_neg μ f hx).trans_le ε.coe_nonneg,
    fun h x hx => (errorProb_promiseRel_pos μ f hx).symm.trans_le (h x)⟩

private theorem errorProb_congr_pointwise (μ : RandomizedDecisionTree ι β) {f g : (ι → Bool) → β}
    {x : ι → Bool} (hfg : f x = g x) : μ.errorProb f x = μ.errorProb g x := by
  simp [RandomizedDecisionTree.errorProb, hfg]

theorem computesOn_congr {μ : RandomizedDecisionTree ι β} {ε : ℝ} {P : Set (ι → Bool)}
    {f g : (ι → Bool) → β} (hfg : ∀ x ∈ P, f x = g x) :
    μ.ComputesOn ε P f ↔ μ.ComputesOn ε P g := by
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · rw [← errorProb_congr_pointwise μ (hfg x hx)]
    exact h x hx
  · rw [errorProb_congr_pointwise μ (hfg x hx)]
    exact h x hx

end RandomizedDecisionTree

namespace QueryComplexity

open RandomizedDecisionTree

variable {ι β : Type*} {ε δ : ℝ≥0} {P Q : Set (ι → Bool)} {f g : (ι → Bool) → β}
  {ν : StdSimplex ℝ (ι → Bool)} {d : ℕ}

private theorem simplexComplexity_promise_ne_top [Finite ι] (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) :
    (DecisionTree.randomizedCost ι β).simplexComplexity ε (fun x z => x ∈ P → z = f x) ≠ ⊤ := by
  obtain ⟨t, ht, _⟩ := DecisionTree.exists_computes_depth_eq_complexity f
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) <|
    RandomizedCost.simplexComplexity_le_maxCost (C := DecisionTree.randomizedCost ι β)
      (μ := StdSimplex.single t) fun x =>
      (StdSimplex.errorProb_single_of_pos
        (Acc := fun t : DecisionTree ι β => x ∈ P → t.eval x = f x)
        fun _ => ht x).trans_le ε.coe_nonneg

private theorem simplexDistributionalComplexity_promise_ne_top [Finite ι] (ε : ℝ≥0)
    (ν : StdSimplex ℝ (ι → Bool)) (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν
      (fun x z => x ∈ P → z = f x) ≠ ⊤ :=
  ne_top_of_le_ne_top (simplexComplexity_promise_ne_top ε P f)
    (RandomizedCost.simplexDistributionalComplexity_le_simplexComplexity ν)

/-- The randomized decision tree complexity `R_ε(f|_P)` on a promise domain `P`: the least
depth of a randomized decision tree that errs with probability at most `ε` on every `x ∈ P`.
Finiteness of `ι` ensures the underlying `ℕ∞` complexity is finite (`coe_randomizedComplexityOn`).
-/
noncomputable def randomizedComplexityOn [Finite ι] (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) : ℕ :=
  ((DecisionTree.randomizedCost ι β).simplexComplexity ε
    (fun x z => x ∈ P → z = f x)).untop (simplexComplexity_promise_ne_top ε P f)

/-- Distributional complexity with joint error `Pr_ν[x ∈ P ∧ t.eval x ≠ f x] ≤ ε`.
Mass outside the promise counts as success. To measure error on the promise alone, supply
a distribution supported on `P`. Finiteness of `ι` ensures the underlying `ℕ∞` complexity is
finite (`coe_distributionalComplexityOn`). -/
noncomputable def distributionalComplexityOn [Finite ι] (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) : ℕ :=
  ((DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν
    (fun x z => x ∈ P → z = f x)).untop (simplexDistributionalComplexity_promise_ne_top ε ν P f)

/-- Joint probability under `ν` of a promise input and an incorrect answer. There is no
division by `ν(P)`. In particular, if `ν(P) ≤ ε`, every constant tree satisfies the bound.
See `distributionalErrorOn_eq_of_support_subset` for distributions supported on `P`. -/
@[expose] noncomputable def distributionalErrorOn (t : DecisionTree ι β)
    (ν : StdSimplex ℝ (ι → Bool)) (P : Set (ι → Bool)) (f : (ι → Bool) → β) : ℝ :=
  StdSimplex.errorProb (fun x => x ∈ P → t.eval x = f x) ν

theorem distributionalErrorOn_eq_of_support_subset (t : DecisionTree ι β)
    (ν : StdSimplex ℝ (ι → Bool)) (hν : ∀ x ∈ ν.weights.support, x ∈ P) (f : (ι → Bool) → β) :
    distributionalErrorOn t ν P f = t.distributionalError ν f := by
  classical
  simp only [distributionalErrorOn, DecisionTree.distributionalError, StdSimplex.errorProb,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxP : x ∈ P := hν x (by simpa using hx)
  simp [hxP]

/-- Randomized query complexity of a `Complexity.PromiseProblem (ι → Bool)` at error `ε`. -/
noncomputable def promiseRandomizedComplexity [Finite ι] (ε : ℝ≥0)
    (prob : Complexity.PromiseProblem (ι → Bool)) : ℕ :=
  open Classical in
  @randomizedComplexityOn ι Bool _ ε prob.promise (fun x => decide (x ∈ prob.yes))

section FinitePromise

variable [Finite ι]

/-- Casting `randomizedComplexityOn ε P f` to `ℕ∞` recovers the underlying
`RandomizedCost.simplexComplexity` on the promise relation `fun x z => x ∈ P → z = f x`. -/
theorem coe_randomizedComplexityOn (ε : ℝ≥0) (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    (randomizedComplexityOn ε P f : ℕ∞) =
      (DecisionTree.randomizedCost ι β).simplexComplexity ε (fun x z => x ∈ P → z = f x) :=
  WithTop.coe_untop _ _

/-- Casting `distributionalComplexityOn ε ν P f` to `ℕ∞` recovers the underlying
`RandomizedCost.simplexDistributionalComplexity` on `fun x z => x ∈ P → z = f x`. -/
theorem coe_distributionalComplexityOn (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    (distributionalComplexityOn ε ν P f : ℕ∞) =
      (DecisionTree.randomizedCost ι β).simplexDistributionalComplexity ε ν
        (fun x z => x ∈ P → z = f x) :=
  WithTop.coe_untop _ _

theorem randomizedComplexityOn_univ (ε : ℝ≥0) (f : (ι → Bool) → β) :
    randomizedComplexityOn ε Set.univ f = randomizedComplexity ε f :=
  ENat.natCast_inj.mp <| by
    simp only [coe_randomizedComplexityOn, coe_randomizedComplexity, Set.mem_univ, forall_const]

theorem distributionalComplexityOn_univ (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool))
    (f : (ι → Bool) → β) :
    distributionalComplexityOn ε ν Set.univ f = distributionalComplexity ε ν f :=
  ENat.natCast_inj.mp <| by
    simp only [coe_distributionalComplexityOn, coe_distributionalComplexity, Set.mem_univ,
      forall_const]

theorem randomizedComplexityOn_le_depth {μ : RandomizedDecisionTree ι β}
    (h : μ.ComputesOn (ε : ℝ) P f) :
    randomizedComplexityOn ε P f ≤ μ.depth :=
  ENat.natCast_le_natCast.mp <|
    (coe_randomizedComplexityOn ε P f).trans_le
      (RandomizedCost.simplexComplexity_le_maxCost ((computesOn_iff_solves μ ε P f).1 h))

theorem exists_computesOn_depth_eq_randomizedComplexityOn (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) :
    ∃ μ : RandomizedDecisionTree ι β,
      μ.ComputesOn (ε : ℝ) P f ∧ μ.depth = randomizedComplexityOn ε P f := by
  obtain ⟨μ, hsol, hd⟩ := RandomizedCost.exists_simplexComplexity_eq
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε)
    (coe_randomizedComplexityOn ε P f ▸ ENat.natCast_ne_top _)
  exact ⟨μ, (computesOn_iff_solves μ ε P f).2 hsol,
    ENat.natCast_inj.mp (hd.trans (coe_randomizedComplexityOn ε P f).symm)⟩

theorem randomizedComplexityOn_mono_domain (hPQ : P ⊆ Q) :
    randomizedComplexityOn ε P f ≤ randomizedComplexityOn ε Q f := by
  obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε Q f
  exact hd ▸ randomizedComplexityOn_le_depth fun x hx => hμ x (hPQ hx)

theorem randomizedComplexityOn_le_randomizedComplexity (ε : ℝ≥0) (P : Set (ι → Bool))
    (f : (ι → Bool) → β) :
    randomizedComplexityOn ε P f ≤ randomizedComplexity ε f := by
  rw [← randomizedComplexityOn_univ]
  exact randomizedComplexityOn_mono_domain (Set.subset_univ P)

theorem randomizedComplexityOn_antitone_error (hεδ : ε ≤ δ) :
    randomizedComplexityOn δ P f ≤ randomizedComplexityOn ε P f := by
  obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε P f
  exact hd ▸ randomizedComplexityOn_le_depth fun x hx => (hμ x hx).trans hεδ

theorem randomizedComplexityOn_congr (hfg : ∀ x ∈ P, f x = g x) :
    randomizedComplexityOn ε P f = randomizedComplexityOn ε P g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε P g
    exact hd ▸ randomizedComplexityOn_le_depth ((computesOn_congr hfg).2 hμ)
  · obtain ⟨μ, hμ, hd⟩ := exists_computesOn_depth_eq_randomizedComplexityOn ε P f
    exact hd ▸ randomizedComplexityOn_le_depth ((computesOn_congr hfg).1 hμ)

theorem promiseRandomizedComplexity_eq_of_solvedBy (ε : ℝ≥0)
    (prob : Complexity.PromiseProblem (ι → Bool)) {f : (ι → Bool) → Bool}
    (hf : prob.SolvedBy f) :
    promiseRandomizedComplexity ε prob = randomizedComplexityOn ε prob.promise f := by
  refine randomizedComplexityOn_congr fun x hx => ?_
  classical
  rcases hx with hx | hx
  · simp [hx, hf.1 x hx]
  · have hnx : x ∉ prob.yes := Set.disjoint_right.1 prob.disjoint hx
    simp [hnx, hf.2 x hx]

theorem distributionalComplexityOn_le_depth {t : DecisionTree ι β}
    (h : distributionalErrorOn t ν P f ≤ ε) :
    distributionalComplexityOn ε ν P f ≤ t.depth :=
  ENat.natCast_le_natCast.mp <|
    (coe_distributionalComplexityOn ε ν P f).trans_le
      (RandomizedCost.simplexDistributionalComplexity_le_cost h)

theorem exists_distributionalErrorOn_le_depth_eq_distributionalComplexityOn
    (ν : StdSimplex ℝ (ι → Bool)) (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ t : DecisionTree ι β,
      distributionalErrorOn t ν P f ≤ ε ∧ t.depth = distributionalComplexityOn ε ν P f := by
  obtain ⟨t, ht, hd⟩ := RandomizedCost.exists_simplexDistributionalComplexity_eq
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε) ν
    (coe_distributionalComplexityOn ε ν P f ▸ ENat.natCast_ne_top _)
  exact ⟨t, ht, ENat.natCast_inj.mp (hd.trans (coe_distributionalComplexityOn ε ν P f).symm)⟩

/-- **Easy direction of Yao's principle on a promise**: `D^ν_ε(f|_P) ≤ R_ε(f|_P)`. -/
theorem distributionalComplexityOn_le_randomizedComplexityOn (ε : ℝ≥0)
    (ν : StdSimplex ℝ (ι → Bool)) (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    distributionalComplexityOn ε ν P f ≤ randomizedComplexityOn ε P f :=
  ENat.natCast_le_natCast.mp <| by
    rw [coe_distributionalComplexityOn, coe_randomizedComplexityOn]
    exact RandomizedCost.simplexDistributionalComplexity_le_simplexComplexity ν

theorem randomizedComplexityOn_le_iff_forall_distributionalComplexityOn_le :
    randomizedComplexityOn ε P f ≤ d ↔
      ∀ ν : StdSimplex ℝ (ι → Bool), distributionalComplexityOn ε ν P f ≤ d := by
  simp_rw [← ENat.natCast_le_natCast, coe_randomizedComplexityOn, coe_distributionalComplexityOn]
  exact RandomizedCost.simplexComplexity_le_iff_forall_simplexDistributionalComplexity_le

/-- **Yao's minimax principle on a promise**: `R_ε(f|_P) = ⨆ ν, D^ν_ε(f|_P)`. -/
theorem randomizedComplexityOn_eq_iSup_distributionalComplexityOn (ε : ℝ≥0)
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    randomizedComplexityOn ε P f =
      ⨆ ν : StdSimplex ℝ (ι → Bool), distributionalComplexityOn ε ν P f :=
  Nat.eq_ciSup_of_le_iff fun _ => randomizedComplexityOn_le_iff_forall_distributionalComplexityOn_le

theorem exists_distributionalComplexityOn_eq_randomizedComplexityOn (ε : ℝ≥0)
    (P : Set (ι → Bool)) (f : (ι → Bool) → β) :
    ∃ ν : StdSimplex ℝ (ι → Bool),
      distributionalComplexityOn ε ν P f = randomizedComplexityOn ε P f := by
  obtain ⟨ν, hν⟩ := RandomizedCost.exists_simplexDistributionalComplexity_eq_simplexComplexity
    (C := DecisionTree.randomizedCost ι β) (R := fun x z => x ∈ P → z = f x) (ε := ε)
  exact ⟨ν, ENat.natCast_inj.mp
    ((coe_distributionalComplexityOn ε ν P f).trans
      (hν.trans (coe_randomizedComplexityOn ε P f).symm))⟩

/-- Lower bound for `randomizedComplexityOn` from a `StdSimplex` supported on `P`. -/
theorem lt_randomizedComplexityOn_of_simplex (ν : StdSimplex ℝ (ι → Bool))
    (hν : ∀ x ∈ ν.weights.support, x ∈ P)
    (hdet : ∀ t : DecisionTree ι β, t.depth ≤ d → (ε : ℝ) < t.distributionalError ν f) :
    d < randomizedComplexityOn ε P f := by
  by_contra! hle
  obtain ⟨t, ht_err, ht_d⟩ := exists_distributionalErrorOn_le_depth_eq_distributionalComplexityOn
    (ε := ε) ν P f
  have htd : t.depth ≤ d :=
    ht_d ▸ (distributionalComplexityOn_le_randomizedComplexityOn ε ν P f).trans hle
  have hlt := hdet t htd
  rw [← distributionalErrorOn_eq_of_support_subset t ν hν f] at hlt
  exact absurd hlt (not_lt.2 ht_err)

/-- Direct finite-distribution lower bound criterion for `randomizedComplexityOn`: if weights
`w` sum to `1`, vanish outside `P`, and force every depth-`≤ d` deterministic decision tree to
incur expected error strictly greater than `ε`, then `d < randomizedComplexityOn ε P f`. -/
theorem lt_randomizedComplexityOn_of_distributional [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {w : (ι → Bool) → ℝ} (hw₀ : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1)
    (hsupp : ∀ x, x ∉ P → w x = 0)
    (hdet : ∀ t : DecisionTree ι β, t.depth ≤ d →
      (ε : ℝ) < ∑ x, w x * if t.eval x = f x then 0 else 1) :
    d < randomizedComplexityOn ε P f := by
  refine lt_randomizedComplexityOn_of_simplex (StdSimplex.ofFintype w hw₀ hsum)
    (fun x hx => by_contra fun hxP => Finsupp.mem_support_iff.mp hx (hsupp x hxP)) fun t htd => ?_
  rw [DecisionTree.distributionalError_eq_sum, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simpa only [StdSimplex.weights_ofFintype] using hdet t htd

end FinitePromise

end QueryComplexity

end Cslib
