/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Nat
public import CslibFrontier.Logics.Propositional.PlaistedGreenbaumCNF
public import CslibFrontier.Logics.Propositional.TseitinCNF
public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Order.WithBot

/-!
# Weighted partial MaxSAT and propositional translations

A weighted partial MaxSAT instance (`Cslib.Logic.PL.MaxSAT`) pairs hard clauses `hard : CNF V`
with weighted soft clauses `soft : List (Clause V × ℕ)` (repeated soft clauses are counted with
their multiplicity). An assignment is feasible when it satisfies `hard`, and its cost is the sum
of weights of falsified soft clauses. The optimum (`MaxSAT.optimum`) is the least cost of a
feasible assignment in `WithTop ℕ`, or `⊤` when the hard clauses are unsatisfiable.
Equivalently, `MaxSAT.maxSatisfiedWeight` gives the maximum weight of simultaneously satisfied
soft clauses in `WithBot ℕ`.

For arbitrary propositions (`Cslib.Logic.PL.PropMaxSAT`), the Tseitin translation
(`PropMaxSAT.toTseitin`) and positive-polarity Plaisted–Greenbaum translation
(`PropMaxSAT.toPlaistedGreenbaum`) produce clausal weighted partial MaxSAT instances with linearly
many clauses, clause width at most three, and the same optimum cost:

* In `PropMaxSAT.toTseitin`, feasible assignments correspond bijectively (on the variables of the
  translation) via restriction and `Proposition.tseitinExtend`, with identical cost.
* In `PropMaxSAT.toPlaistedGreenbaum`, feasible source assignments extend via
  `Proposition.tseitinExtend` with equal cost, while every feasible assignment of the translation
  restricts to a feasible assignment of at most the same cost.

## Main definitions

* `Cslib.Logic.PL.MaxSAT`, `Cslib.Logic.PL.MaxSAT.feasible`, `Cslib.Logic.PL.MaxSAT.cost`,
  `Cslib.Logic.PL.MaxSAT.optimum`, `Cslib.Logic.PL.MaxSAT.maxSatisfiedWeight`.
* `Cslib.Logic.PL.MaxSAT.HasCostAtMost`, `Cslib.Logic.PL.MaxSAT.HasSatisfiedWeightAtLeast`.
* `Cslib.Logic.PL.MaxSAT.unweighted`, `Cslib.Logic.PL.MaxSAT.relabel`,
  `Cslib.Logic.PL.MaxSAT.computeOptimum`.
* `Cslib.Logic.PL.PropMaxSAT`, `Cslib.Logic.PL.PropMaxSAT.computeOptimum`,
  `Cslib.Logic.PL.PropMaxSAT.toTseitin`, `Cslib.Logic.PL.PropMaxSAT.toPlaistedGreenbaum`.

## Main results

* `Cslib.Logic.PL.MaxSAT.exists_feasible_cost_eq_optimum`,
  `Cslib.Logic.PL.MaxSAT.exists_feasible_cost_eq_optimum_support`: attainment of the optimum
  on satisfiable instances, with a finitely supported optimal assignment.
* `Cslib.Logic.PL.MaxSAT.hasCostAtMost_iff_optimum_le`,
  `Cslib.Logic.PL.MaxSAT.hasSatisfiedWeightAtLeast_iff`,
  `Cslib.Logic.PL.MaxSAT.optimum_add_maxSatisfiedWeight`: equivalence between minimum falsified
  cost (`optimum`) and maximum satisfied weight (`maxSatisfiedWeight`).
* `Cslib.Logic.PL.MaxSAT.computeOptimum_eq_optimum`,
  `Cslib.Logic.PL.PropMaxSAT.computeOptimum_eq_optimum`: correctness of the verified computable
  solvers.
* `Cslib.Logic.PL.MaxSAT.optimum_relabel`, `Cslib.Logic.PL.MaxSAT.optimum_le_of_sublist`:
  invariance under injective variable relabelling and monotonicity under adding hard or soft
  clauses.
* `Cslib.Logic.PL.PropMaxSAT.optimum_toTseitin`,
  `Cslib.Logic.PL.PropMaxSAT.eq_of_feasible_toTseitin`: optimum preservation and atom-determined
  uniqueness for the Tseitin translation.
* `Cslib.Logic.PL.PropMaxSAT.optimum_toPlaistedGreenbaum`,
  `Cslib.Logic.PL.PropMaxSAT.cost_le_cost_toPlaistedGreenbaum`,
  `Cslib.Logic.PL.PropMaxSAT.not_forall_eq_of_feasible_toPlaistedGreenbaum`: optimum preservation
  and non-uniqueness for the positive-polarity Plaisted–Greenbaum translation.

## References

* [F. Bacchus, M. Järvisalo, R. Martins, *Maximum Satisfiability*][BacchusJarvisaloMartins2021]
  (primary PDF unverified)
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
* [D. A. Plaisted, S. Greenbaum, *A structure-preserving clause form
  translation*][PlaistedGreenbaum1986]
-/

public section

namespace Cslib.Logic.PL

/-! ### Shared minimum-cost and branch-and-enumerate helpers -/

private noncomputable def minCostOf {α : Type*}
    (feas : (α → Bool) → Prop) (cost : (α → Bool) → ℕ) : WithTop ℕ :=
  open Classical in
  if h : ∃ σ : α → Bool, feas σ then
    ((Nat.find (⟨cost h.choose, h.choose, h.choose_spec, rfl⟩ :
      ∃ k : ℕ, ∃ σ : α → Bool, feas σ ∧ cost σ = k) : ℕ) : WithTop ℕ)
  else ⊤

private theorem minCostOf_eq_top_iff {α : Type*}
    (feas : (α → Bool) → Prop) (cost : (α → Bool) → ℕ) :
    minCostOf feas cost = ⊤ ↔ ¬ ∃ σ : α → Bool, feas σ := by
  classical
  unfold minCostOf
  split_ifs with h <;> simp [h]

private theorem exists_feas_cost_eq_minCostOf {α : Type*}
    {feas : (α → Bool) → Prop} {cost : (α → Bool) → ℕ} (h : ∃ σ : α → Bool, feas σ) :
    ∃ σ : α → Bool, feas σ ∧ (cost σ : WithTop ℕ) = minCostOf feas cost := by
  classical
  rw [minCostOf, dite_eq_left h]
  exact (Nat.find_spec (⟨cost h.choose, h.choose, h.choose_spec, rfl⟩ :
    ∃ k : ℕ, ∃ σ : α → Bool, feas σ ∧ cost σ = k)).imp fun _ ⟨hσ, hcost⟩ =>
      ⟨hσ, congrArg ((↑) : ℕ → WithTop ℕ) hcost⟩

private theorem minCostOf_le_cost {α : Type*}
    {feas : (α → Bool) → Prop} {cost : (α → Bool) → ℕ} {σ : α → Bool} (hσ : feas σ) :
    minCostOf feas cost ≤ (cost σ : WithTop ℕ) := by
  classical
  rw [minCostOf, dite_eq_left ⟨σ, hσ⟩]
  exact WithTop.coe_le_coe.2 (Nat.find_min' _ ⟨σ, hσ, rfl⟩)

private theorem minCostOf_le_minCostOf {α β : Type*}
    {feas₁ : (α → Bool) → Prop} {cost₁ : (α → Bool) → ℕ}
    {feas₂ : (β → Bool) → Prop} {cost₂ : (β → Bool) → ℕ}
    (h : ∀ τ, feas₂ τ → ∃ σ, feas₁ σ ∧ cost₁ σ ≤ cost₂ τ) :
    minCostOf feas₁ cost₁ ≤ minCostOf feas₂ cost₂ := by
  by_cases hsat : ∃ τ, feas₂ τ
  · obtain ⟨τ, hτ, hopt⟩ := exists_feas_cost_eq_minCostOf hsat
    obtain ⟨σ, hσ, hle⟩ := h τ hτ
    exact (minCostOf_le_cost hσ).trans ((WithTop.coe_le_coe.2 hle).trans_eq hopt)
  · simp [(minCostOf_eq_top_iff feas₂ cost₂).2 hsat]

private theorem le_minCostOf_iff {α : Type*}
    {feas : (α → Bool) → Prop} {cost : (α → Bool) → ℕ} {k : ℕ} :
    (k : WithTop ℕ) ≤ minCostOf feas cost ↔ ∀ σ : α → Bool, feas σ → k ≤ cost σ := by
  refine ⟨fun hk σ hσ => WithTop.coe_le_coe.1 (hk.trans (minCostOf_le_cost hσ)), fun hk => ?_⟩
  by_cases hsat : ∃ σ : α → Bool, feas σ
  · obtain ⟨σ, hσ, hopt⟩ := exists_feas_cost_eq_minCostOf hsat
    exact hopt ▸ WithTop.coe_le_coe.2 (hk σ hσ)
  · simp [(minCostOf_eq_top_iff feas cost).2 hsat]

/-- Branch-and-enumerate minimum cost over a finite variable list `vs`, starting from base
assignment `σ`. -/
@[expose] def branchMinCost {α : Type*} [DecidableEq α]
    (feas : (α → Bool) → Bool) (cost : (α → Bool) → ℕ) :
    List α → (α → Bool) → WithTop ℕ
  | [], σ => if feas σ then (cost σ : WithTop ℕ) else ⊤
  | v :: vs, σ =>
      min (branchMinCost feas cost vs (fun w => if w = v then true else σ w))
          (branchMinCost feas cost vs (fun w => if w = v then false else σ w))

private theorem branchMinCost_le_of_agree {α : Type*} [DecidableEq α]
    (feas : (α → Bool) → Bool) (cost : (α → Bool) → ℕ) (vs : List α)
    (σ τ : α → Bool) (hτ : feas τ = true) (hout : ∀ w, w ∉ vs → τ w = σ w) :
    branchMinCost feas cost vs σ ≤ (cost τ : WithTop ℕ) := by
  induction vs generalizing σ with
  | nil =>
    obtain rfl : τ = σ := funext fun w => hout w List.not_mem_nil
    simp [branchMinCost, hτ]
  | cons v _ ih =>
    have hstep (b : Bool) (hb : τ v = b) :=
      ih (fun w => if w = v then b else σ w) fun w hw => by grind
    cases hv : τ v
    exacts [min_le_of_right_le (hstep false hv), min_le_of_left_le (hstep true hv)]

private theorem branchMinCost_witness_or_top {α : Type*} [DecidableEq α]
    (feas : (α → Bool) → Bool) (cost : (α → Bool) → ℕ) (vs : List α)
    (σ : α → Bool) :
    branchMinCost feas cost vs σ = ⊤ ∨
      ∃ τ : α → Bool, (∀ w, w ∉ vs → τ w = σ w) ∧
        feas τ = true ∧ branchMinCost feas cost vs σ = (cost τ : WithTop ℕ) := by
  induction vs generalizing σ with
  | nil =>
    by_cases h : feas σ = true
    · exact .inr ⟨σ, fun _ _ => rfl, h, by simp [branchMinCost, h]⟩
    · exact .inl (by simp [branchMinCost, h])
  | cons v vs ih =>
    dsimp only [branchMinCost]
    rcases le_total (branchMinCost feas cost vs fun w => if w = v then true else σ w)
      (branchMinCost feas cost vs fun w => if w = v then false else σ w) with hle | hle
    · rw [min_eq_left hle]
      exact (ih _).imp_right fun ⟨τ, hout, hfeas, hcost⟩ => ⟨τ, fun w hw => by grind, hfeas, hcost⟩
    · rw [min_eq_right hle]
      exact (ih _).imp_right fun ⟨τ, hout, hfeas, hcost⟩ => ⟨τ, fun w hw => by grind, hfeas, hcost⟩

private theorem branchMinCost_eq_minCostOf {α : Type*} [DecidableEq α]
    (feas : (α → Bool) → Bool) (cost : (α → Bool) → ℕ) (vs : List α)
    (hfeas_congr : ∀ {σ τ : α → Bool}, (∀ w ∈ vs, σ w = τ w) → feas σ = feas τ)
    (hcost_congr : ∀ {σ τ : α → Bool}, (∀ w ∈ vs, σ w = τ w) → cost σ = cost τ)
    (σ : α → Bool) :
    branchMinCost feas cost vs σ = minCostOf (fun τ => feas τ = true) cost := by
  classical
  have hbound (ρ : α → Bool) (hρ : feas ρ = true) :
      branchMinCost feas cost vs σ ≤ (cost ρ : WithTop ℕ) := by
    have hagree : ∀ w ∈ vs, (fun w => if w ∈ vs then ρ w else σ w) w = ρ w :=
      fun _ hw => by simp [hw]
    simpa [hcost_congr hagree] using branchMinCost_le_of_agree feas cost vs σ _
      ((hfeas_congr hagree).trans hρ) fun _ hw => by simp [hw]
  rcases branchMinCost_witness_or_top feas cost vs σ with htop | ⟨τ, _, hfeas, hcost⟩
  · rw [htop, (minCostOf_eq_top_iff _ cost).2 fun ⟨ρ, hρ⟩ =>
      WithTop.coe_ne_top (top_le_iff.1 (htop ▸ hbound ρ hρ))]
  · obtain ⟨ρ, hρ, hopt⟩ :=
      exists_feas_cost_eq_minCostOf (feas := fun ρ => feas ρ = true) (cost := cost) ⟨τ, hfeas⟩
    exact le_antisymm ((hbound ρ hρ).trans_eq hopt) (hcost ▸ minCostOf_le_cost hfeas)

/-! ### Clausal weighted partial MaxSAT -/

/-- A weighted partial MaxSAT instance over variable type `V`. Repeated soft clauses are counted
with multiplicity. -/
@[ext]
structure MaxSAT (V : Type*) where
  /-- Clauses that must be satisfied by every feasible assignment. -/
  hard : CNF V
  /-- Soft clauses paired with non-negative integer weights. -/
  soft : List (Clause V × ℕ)

namespace MaxSAT

variable {V : Type*}

/-- An assignment is feasible when it satisfies every hard clause. -/
@[expose] def feasible (φ : MaxSAT V) (σ : V → Bool) : Prop :=
  φ.hard.eval σ = true

/-- Total weight of soft clauses falsified by `σ`. -/
@[expose] def cost (φ : MaxSAT V) (σ : V → Bool) : ℕ :=
  (φ.soft.map fun cw => if cw.1.eval σ then 0 else cw.2).sum

/-- Total weight of all soft clauses in `φ`. -/
@[expose] def totalWeight (φ : MaxSAT V) : ℕ :=
  (φ.soft.map Prod.snd).sum

/-- Total weight of soft clauses satisfied by `σ`. -/
@[expose] def satisfiedWeight (φ : MaxSAT V) (σ : V → Bool) : ℕ :=
  (φ.soft.map fun cw => if cw.1.eval σ then cw.2 else 0).sum

/-- The underlying soft clauses as a CNF list. -/
@[expose] def softClauses (φ : MaxSAT V) : CNF V :=
  φ.soft.map Prod.fst

/-- All variable occurrences appearing in the hard or soft clauses of `φ`. -/
@[expose] def vars (φ : MaxSAT V) : List V :=
  φ.hard.vars ++ φ.softClauses.vars

theorem cost_add_satisfiedWeight (φ : MaxSAT V) (σ : V → Bool) :
    φ.cost σ + φ.satisfiedWeight σ = φ.totalWeight := by
  rw [cost, satisfiedWeight, totalWeight, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun cw _ => by cases cw.1.eval σ <;> simp)

theorem cost_le_totalWeight (φ : MaxSAT V) (σ : V → Bool) : φ.cost σ ≤ φ.totalWeight :=
  Nat.le_of_add_right_le (φ.cost_add_satisfiedWeight σ).le

theorem satisfiedWeight_le_totalWeight (φ : MaxSAT V) (σ : V → Bool) :
    φ.satisfiedWeight σ ≤ φ.totalWeight :=
  Nat.le_of_add_left_le (φ.cost_add_satisfiedWeight σ).le

theorem satisfiedWeight_eq_totalWeight_sub_cost (φ : MaxSAT V) (σ : V → Bool) :
    φ.satisfiedWeight σ = φ.totalWeight - φ.cost σ :=
  Nat.eq_sub_of_add_eq' (φ.cost_add_satisfiedWeight σ)

theorem cost_eq_totalWeight_sub_satisfiedWeight (φ : MaxSAT V) (σ : V → Bool) :
    φ.cost σ = φ.totalWeight - φ.satisfiedWeight σ :=
  Nat.eq_sub_of_add_eq (φ.cost_add_satisfiedWeight σ)

theorem feasible_congr {φ : MaxSAT V} {σ τ : V → Bool}
    (h : ∀ v ∈ φ.vars, σ v = τ v) : φ.feasible σ ↔ φ.feasible τ := by
  simp only [feasible, CNF.eval_congr fun v hv => h v (List.mem_append_left _ hv)]

theorem cost_congr {φ : MaxSAT V} {σ τ : V → Bool}
    (h : ∀ v ∈ φ.vars, σ v = τ v) : φ.cost σ = φ.cost τ :=
  congrArg List.sum (List.map_congr_left fun cw hcw => by
    rw [Clause.eval_congr fun l hl =>
      h l.1 (List.mem_append_right _ (CNF.mem_vars.2 ⟨cw.1, List.mem_map_of_mem hcw, l.2, hl⟩))])

theorem satisfiedWeight_congr {φ : MaxSAT V} {σ τ : V → Bool}
    (h : ∀ v ∈ φ.vars, σ v = τ v) : φ.satisfiedWeight σ = φ.satisfiedWeight τ := by
  rw [satisfiedWeight_eq_totalWeight_sub_cost, satisfiedWeight_eq_totalWeight_sub_cost,
    cost_congr h]

/-- Minimum cost among feasible assignments of `φ`, or `⊤` when `φ.hard` is unsatisfiable. -/
noncomputable def optimum (φ : MaxSAT V) : WithTop ℕ :=
  minCostOf φ.feasible φ.cost

theorem optimum_eq_top_iff (φ : MaxSAT V) : φ.optimum = ⊤ ↔ ¬ φ.hard.Satisfiable :=
  minCostOf_eq_top_iff φ.feasible φ.cost

theorem optimum_ne_top_iff (φ : MaxSAT V) : φ.optimum ≠ ⊤ ↔ φ.hard.Satisfiable := by
  rw [ne_eq, optimum_eq_top_iff, not_not]

/-- **Attainment of the minimum**: every satisfiable MaxSAT instance has a feasible assignment
achieving `φ.optimum`. -/
theorem exists_feasible_cost_eq_optimum {φ : MaxSAT V} (h : φ.hard.Satisfiable) :
    ∃ σ : V → Bool, φ.feasible σ ∧ (φ.cost σ : WithTop ℕ) = φ.optimum :=
  exists_feas_cost_eq_minCostOf h

/-- **Finite-support attainment**: when `φ.hard` is satisfiable, the minimum cost is achieved by
an assignment that takes `false` on every variable outside `φ.vars`. -/
theorem exists_feasible_cost_eq_optimum_support {φ : MaxSAT V} (h : φ.hard.Satisfiable) :
    ∃ σ : V → Bool, (∀ v ∉ φ.vars, σ v = false) ∧
      φ.feasible σ ∧ (φ.cost σ : WithTop ℕ) = φ.optimum := by
  classical
  obtain ⟨σ, hfeas, hopt⟩ := exists_feasible_cost_eq_optimum h
  let τ : V → Bool := fun v => if v ∈ φ.vars then σ v else false
  have hagree : ∀ v ∈ φ.vars, τ v = σ v := fun _ hv => by simp [τ, hv]
  exact ⟨τ, fun _ hv => by simp [τ, hv], (feasible_congr hagree).2 hfeas,
    (cost_congr hagree).symm ▸ hopt⟩

theorem optimum_le_cost {φ : MaxSAT V} {σ : V → Bool} (hσ : φ.feasible σ) :
    φ.optimum ≤ (φ.cost σ : WithTop ℕ) :=
  minCostOf_le_cost hσ

theorem le_optimum_iff {φ : MaxSAT V} {k : ℕ} :
    (k : WithTop ℕ) ≤ φ.optimum ↔ ∀ σ : V → Bool, φ.feasible σ → k ≤ φ.cost σ :=
  le_minCostOf_iff

theorem optimum_le_iff {φ : MaxSAT V} {k : ℕ} :
    φ.optimum ≤ (k : WithTop ℕ) ↔ ∃ σ : V → Bool, φ.feasible σ ∧ φ.cost σ ≤ k :=
  ⟨fun hk =>
    let ⟨σ, hσ, hopt⟩ := exists_feasible_cost_eq_optimum
      (φ.optimum_ne_top_iff.1 (ne_of_lt (lt_of_le_of_lt hk (WithTop.coe_lt_top k))))
    ⟨σ, hσ, WithTop.coe_le_coe.1 (hopt.trans_le hk)⟩,
  fun ⟨_, hσ, hcost⟩ => (optimum_le_cost hσ).trans (WithTop.coe_le_coe.2 hcost)⟩

theorem optimum_eq_coe_iff {φ : MaxSAT V} {k : ℕ} :
    φ.optimum = (k : WithTop ℕ) ↔
      (∃ σ : V → Bool, φ.feasible σ ∧ φ.cost σ = k) ∧
        (∀ σ : V → Bool, φ.feasible σ → k ≤ φ.cost σ) :=
  ⟨fun h =>
    let ⟨σ, hσ, hopt⟩ := exists_feasible_cost_eq_optimum (φ.optimum_ne_top_iff.1 (by simp [h]))
    ⟨⟨σ, hσ, WithTop.coe_eq_coe.1 (hopt.trans h)⟩, le_optimum_iff.1 h.ge⟩,
  fun ⟨⟨_, hσ, hc⟩, hmin⟩ =>
    le_antisymm ((optimum_le_cost hσ).trans (hc ▸ le_rfl)) (le_optimum_iff.2 hmin)⟩

theorem optimum_le_totalWeight_of_satisfiable {φ : MaxSAT V} (h : φ.hard.Satisfiable) :
    φ.optimum ≤ (φ.totalWeight : WithTop ℕ) :=
  let ⟨σ, hσ⟩ := h
  (optimum_le_cost hσ).trans (WithTop.coe_le_coe.2 (φ.cost_le_totalWeight σ))

theorem optimum_le_optimum_of_forall {W : Type*} {φ : MaxSAT V} {ψ : MaxSAT W}
    (h : ∀ τ : W → Bool, ψ.feasible τ → ∃ σ : V → Bool, φ.feasible σ ∧ φ.cost σ ≤ ψ.cost τ) :
    φ.optimum ≤ ψ.optimum :=
  minCostOf_le_minCostOf h

/-! ### Decision version and maximum satisfied weight -/

/-- The cost decision problem: `φ` admits a feasible assignment of cost at most `k`. -/
@[expose] def HasCostAtMost (φ : MaxSAT V) (k : ℕ) : Prop :=
  ∃ σ : V → Bool, φ.feasible σ ∧ φ.cost σ ≤ k

theorem hasCostAtMost_iff_optimum_le {φ : MaxSAT V} {k : ℕ} :
    φ.HasCostAtMost k ↔ φ.optimum ≤ (k : WithTop ℕ) :=
  optimum_le_iff.symm

/-- The satisfied-weight decision problem: `φ` admits a feasible assignment satisfying weight at
least `t`. -/
@[expose] def HasSatisfiedWeightAtLeast (φ : MaxSAT V) (t : ℕ) : Prop :=
  ∃ σ : V → Bool, φ.feasible σ ∧ t ≤ φ.satisfiedWeight σ

theorem hasSatisfiedWeightAtLeast_iff {φ : MaxSAT V} {t : ℕ} :
    φ.HasSatisfiedWeightAtLeast t ↔
      t ≤ φ.totalWeight ∧ φ.HasCostAtMost (φ.totalWeight - t) :=
  ⟨fun ⟨σ, hσ, ht⟩ => ⟨ht.trans (φ.satisfiedWeight_le_totalWeight σ),
      σ, hσ, Nat.le_sub_of_add_le (φ.cost_add_satisfiedWeight σ ▸ Nat.add_le_add_left ht _)⟩,
    fun ⟨ht, σ, hσ, hc⟩ => ⟨σ, hσ, by have := φ.cost_add_satisfiedWeight σ; omega⟩⟩

/-- Maximum weight of soft clauses simultaneously satisfied by a feasible assignment, or `⊥` when
`φ.hard` is unsatisfiable. -/
noncomputable def maxSatisfiedWeight (φ : MaxSAT V) : WithBot ℕ :=
  match φ.optimum with
  | ⊤ => ⊥
  | (k : ℕ) => ((φ.totalWeight - k : ℕ) : WithBot ℕ)

private theorem maxSatisfiedWeight_eq_coe {φ : MaxSAT V} {k : ℕ}
    (h : φ.optimum = (k : WithTop ℕ)) :
    φ.maxSatisfiedWeight = ((φ.totalWeight - k : ℕ) : WithBot ℕ) := by
  simp [maxSatisfiedWeight, h]

theorem maxSatisfiedWeight_eq_bot_iff (φ : MaxSAT V) :
    φ.maxSatisfiedWeight = ⊥ ↔ ¬ φ.hard.Satisfiable := by
  cases h : φ.optimum with
  | top => simpa [maxSatisfiedWeight, h] using φ.optimum_eq_top_iff.1 h
  | coe _ => simpa [maxSatisfiedWeight_eq_coe h] using φ.optimum_ne_top_iff.1 (by simp [h])

theorem satisfiedWeight_le_maxSatisfiedWeight {φ : MaxSAT V} {σ : V → Bool} (hσ : φ.feasible σ) :
    (φ.satisfiedWeight σ : WithBot ℕ) ≤ φ.maxSatisfiedWeight := by
  cases h : φ.optimum with
  | top => exact absurd h (φ.optimum_ne_top_iff.2 ⟨σ, hσ⟩)
  | coe k =>
    exact (maxSatisfiedWeight_eq_coe h).symm ▸ WithBot.coe_le_coe.2
      ((φ.satisfiedWeight_eq_totalWeight_sub_cost σ).trans_le
        (Nat.sub_le_sub_left (WithTop.coe_le_coe.1 (h ▸ optimum_le_cost hσ)) _))

theorem exists_feasible_satisfiedWeight_eq_maxSatisfiedWeight {φ : MaxSAT V}
    (h : φ.hard.Satisfiable) :
    ∃ σ : V → Bool, φ.feasible σ ∧ (φ.satisfiedWeight σ : WithBot ℕ) = φ.maxSatisfiedWeight := by
  obtain ⟨σ, hσ, hopt⟩ := exists_feasible_cost_eq_optimum h
  exact ⟨σ, hσ, (maxSatisfiedWeight_eq_coe hopt.symm).symm ▸
    congrArg _ (φ.satisfiedWeight_eq_totalWeight_sub_cost σ)⟩

theorem le_maxSatisfiedWeight_iff {φ : MaxSAT V} {t : ℕ} :
    (t : WithBot ℕ) ≤ φ.maxSatisfiedWeight ↔ φ.HasSatisfiedWeightAtLeast t :=
  ⟨fun ht => by
    obtain ⟨σ, hσ, hmax⟩ := exists_feasible_satisfiedWeight_eq_maxSatisfiedWeight <|
      not_not.1 (φ.maxSatisfiedWeight_eq_bot_iff.not.1
        (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe t) ht)))
    exact ⟨σ, hσ, WithBot.coe_le_coe.1 (ht.trans_eq hmax.symm)⟩,
    fun ⟨σ, hσ, ht⟩ => (WithBot.coe_le_coe.2 ht).trans (satisfiedWeight_le_maxSatisfiedWeight hσ)⟩

theorem maxSatisfiedWeight_eq_coe_iff {φ : MaxSAT V} {t : ℕ} :
    φ.maxSatisfiedWeight = (t : WithBot ℕ) ↔
      (∃ σ : V → Bool, φ.feasible σ ∧ φ.satisfiedWeight σ = t) ∧
        (∀ σ : V → Bool, φ.feasible σ → φ.satisfiedWeight σ ≤ t) :=
  ⟨fun h =>
    let ⟨σ, hσ, hmax⟩ := exists_feasible_satisfiedWeight_eq_maxSatisfiedWeight
      (not_not.1 (φ.maxSatisfiedWeight_eq_bot_iff.not.1 (by simp [h])))
    ⟨⟨σ, hσ, WithBot.coe_eq_coe.1 (hmax.trans h)⟩,
      fun τ hτ => WithBot.coe_le_coe.1 ((satisfiedWeight_le_maxSatisfiedWeight hτ).trans_eq h)⟩,
  fun ⟨⟨σ, hσ, hs⟩, hle⟩ =>
    let ⟨τ, hτ, hmax⟩ := exists_feasible_satisfiedWeight_eq_maxSatisfiedWeight ⟨σ, hσ⟩
    le_antisymm (hmax ▸ WithBot.coe_le_coe.2 (hle τ hτ))
      ((WithBot.coe_le_coe.2 hs.ge).trans (satisfiedWeight_le_maxSatisfiedWeight hσ))⟩

theorem optimum_add_maxSatisfiedWeight {φ : MaxSAT V} (h : φ.hard.Satisfiable) :
    ∃ opt maxSat : ℕ,
      φ.optimum = (opt : WithTop ℕ) ∧
        φ.maxSatisfiedWeight = (maxSat : WithBot ℕ) ∧
        opt + maxSat = φ.totalWeight := by
  obtain ⟨σ, _, hopt⟩ := exists_feasible_cost_eq_optimum h
  exact ⟨φ.cost σ, φ.satisfiedWeight σ, hopt.symm,
    (maxSatisfiedWeight_eq_coe hopt.symm).trans
      (congrArg _ (φ.satisfiedWeight_eq_totalWeight_sub_cost σ).symm),
    φ.cost_add_satisfiedWeight σ⟩

/-! ### Computable solver over finite variable lists -/

/-- Computable optimum for instances with decidable variable equality, suitable for `decide`. -/
@[expose] def computeOptimum [DecidableEq V] (φ : MaxSAT V) : WithTop ℕ :=
  branchMinCost φ.hard.eval φ.cost φ.vars.eraseDups (fun _ => false)

theorem computeOptimum_eq_optimum [DecidableEq V] (φ : MaxSAT V) :
    φ.computeOptimum = φ.optimum :=
  branchMinCost_eq_minCostOf φ.hard.eval φ.cost φ.vars.eraseDups
    (fun h => Bool.eq_iff_iff.2 (feasible_congr fun v hv => h v (List.mem_eraseDups.2 hv)))
    (fun h => cost_congr fun v hv => h v (List.mem_eraseDups.2 hv))
    _

/-! ### Basic theory: empty soft, unweighted, relabelling, and monotonicity -/

theorem optimum_soft_nil_eq_zero_iff (h : CNF V) :
    ({ hard := h, soft := [] } : MaxSAT V).optimum = 0 ↔ h.Satisfiable := by
  rw [show (0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) from WithTop.coe_zero.symm, optimum_eq_coe_iff]
  exact ⟨fun ⟨⟨σ, hσ, _⟩, _⟩ => ⟨σ, hσ⟩, fun ⟨σ, hσ⟩ => ⟨⟨σ, hσ, rfl⟩, fun _ _ => Nat.zero_le _⟩⟩

/-- Unweighted MaxSAT view of a CNF formula: no hard clauses, each clause given unit weight. -/
@[expose] def unweighted (φ : CNF V) : MaxSAT V where
  hard := []
  soft := φ.map (·, 1)

@[simp]
theorem feasible_unweighted (φ : CNF V) (σ : V → Bool) : (unweighted φ).feasible σ := by
  simp [unweighted, feasible]

@[simp]
theorem totalWeight_unweighted (φ : CNF V) : (unweighted φ).totalWeight = φ.length := by
  simp [unweighted, totalWeight, List.map_map, Function.comp_def]

private theorem sum_map_pair_one {α : Type*} (l : List α) (f : α × ℕ → ℕ) (p : α → Bool)
    (hf : ∀ a, f (a, 1) = if p a then 1 else 0) :
    ((l.map (·, 1)).map f).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, hf, ih]
    cases p a <;> simp [Nat.add_comm]

theorem cost_unweighted (φ : CNF V) (σ : V → Bool) :
    (unweighted φ).cost σ = φ.countUnsat σ :=
  sum_map_pair_one φ _ _ fun c => by cases c.eval σ <;> rfl

theorem satisfiedWeight_unweighted (φ : CNF V) (σ : V → Bool) :
    (unweighted φ).satisfiedWeight σ = φ.countP (Clause.eval σ) :=
  sum_map_pair_one φ _ _ fun c => by cases c.eval σ <;> rfl

theorem optimum_unweighted_ne_top (φ : CNF V) : (unweighted φ).optimum ≠ ⊤ :=
  (optimum_ne_top_iff _).2 ⟨fun _ => false, by simp [unweighted]⟩

theorem optimum_unweighted_eq_zero_iff (φ : CNF V) :
    (unweighted φ).optimum = 0 ↔ φ.Satisfiable := by
  rw [show (0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) from WithTop.coe_zero.symm, optimum_eq_coe_iff]
  exact ⟨fun ⟨⟨σ, _, hc⟩, _⟩ => ⟨σ, CNF.countUnsat_eq_zero_iff.1 (cost_unweighted φ σ ▸ hc)⟩,
    fun ⟨σ, hσ⟩ => ⟨⟨σ, feasible_unweighted φ σ,
      by rwa [cost_unweighted, CNF.countUnsat_eq_zero_iff]⟩, fun _ _ => Nat.zero_le _⟩⟩

/-- Rename all variables of a MaxSAT instance along `f : V → W`, reusing `CNF.relabel`. -/
@[expose] def relabel {W : Type*} (f : V → W) (φ : MaxSAT V) : MaxSAT W where
  hard := φ.hard.relabel f
  soft := φ.soft.map fun cw => (cw.1.relabel f, cw.2)

@[simp]
theorem feasible_relabel {W : Type*} (f : V → W) (φ : MaxSAT V) (τ : W → Bool) :
    (φ.relabel f).feasible τ ↔ φ.feasible (τ ∘ f) := by
  simp [feasible, relabel]

@[simp]
theorem cost_relabel {W : Type*} (f : V → W) (φ : MaxSAT V) (τ : W → Bool) :
    (φ.relabel f).cost τ = φ.cost (τ ∘ f) := by
  simp [cost, relabel, List.map_map, Function.comp_def]

@[simp]
theorem satisfiedWeight_relabel {W : Type*} (f : V → W) (φ : MaxSAT V) (τ : W → Bool) :
    (φ.relabel f).satisfiedWeight τ = φ.satisfiedWeight (τ ∘ f) := by
  simp [satisfiedWeight, relabel, List.map_map, Function.comp_def]

theorem optimum_le_optimum_relabel {W : Type*} (f : V → W) (φ : MaxSAT V) :
    φ.optimum ≤ (φ.relabel f).optimum :=
  optimum_le_optimum_of_forall fun τ hτ =>
    ⟨τ ∘ f, (feasible_relabel f φ τ).1 hτ, (cost_relabel f φ τ).symm.le⟩

/-- Relabelling along an injective variable map preserves the MaxSAT optimum. -/
theorem optimum_relabel {W : Type*} {f : V → W} (hf : Function.Injective f) (φ : MaxSAT V) :
    (φ.relabel f).optimum = φ.optimum := by
  classical
  refine le_antisymm (optimum_le_optimum_of_forall fun σ hσ => ?_) (optimum_le_optimum_relabel f φ)
  have hcomp : Function.extend f σ (fun _ => false) ∘ f = σ := Function.extend_comp hf σ _
  exact ⟨_, (feasible_relabel f φ _).2 (hcomp ▸ hσ), by rw [cost_relabel, hcomp]⟩

theorem cost_le_of_sublist {φ ψ : MaxSAT V} (hs : φ.soft.Sublist ψ.soft) (σ : V → Bool) :
    φ.cost σ ≤ ψ.cost σ :=
  (hs.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- Adding hard clauses or additional soft clauses can only increase or leave unchanged the
optimum cost. -/
theorem optimum_le_of_sublist {φ ψ : MaxSAT V} (hh : ∀ c ∈ φ.hard, c ∈ ψ.hard)
    (hs : φ.soft.Sublist ψ.soft) : φ.optimum ≤ ψ.optimum :=
  optimum_le_optimum_of_forall fun τ hτ =>
    ⟨τ, (CNF.eval_eq_true_iff τ φ.hard).2 fun c hc =>
      (CNF.eval_eq_true_iff τ ψ.hard).1 hτ c (hh c hc), cost_le_of_sublist hs τ⟩

theorem optimum_le_append_hard (φ : MaxSAT V) (h' : CNF V) :
    φ.optimum ≤ ({ hard := φ.hard ++ h', soft := φ.soft } : MaxSAT V).optimum :=
  optimum_le_of_sublist (fun _ hc => List.mem_append_left _ hc) (List.Sublist.refl _)

theorem optimum_le_append_soft (φ : MaxSAT V) (s' : List (Clause V × ℕ)) :
    φ.optimum ≤ ({ hard := φ.hard, soft := φ.soft ++ s' } : MaxSAT V).optimum :=
  optimum_le_of_sublist (fun _ hc => hc) (List.sublist_append_left φ.soft s')

end MaxSAT

/-! ### Propositional weighted partial MaxSAT and Tseitin / Plaisted–Greenbaum translations -/

/-- A weighted partial MaxSAT instance over arbitrary propositions. -/
@[ext]
structure PropMaxSAT (Atom : Type*) where
  /-- Propositions that must evaluate to `true` under every feasible assignment. -/
  hard : List (Proposition Atom)
  /-- Soft propositions paired with non-negative integer weights. -/
  soft : List (Proposition Atom × ℕ)

namespace PropMaxSAT

variable {Atom : Type*}

/-- All hard and soft propositions of `ψ`. -/
@[expose] def allProps (ψ : PropMaxSAT Atom) : List (Proposition Atom) :=
  ψ.hard ++ ψ.soft.map Prod.fst

/-- Sum of syntactic sizes of all hard and soft propositions of `ψ`. -/
@[expose] def totalSize (ψ : PropMaxSAT Atom) : ℕ :=
  (ψ.allProps.map Proposition.size).sum

/-- All atom occurrences appearing in `ψ`. -/
@[expose] def atoms (ψ : PropMaxSAT Atom) : List Atom :=
  ψ.allProps.flatMap Proposition.atoms

/-- An atom valuation is feasible when every hard proposition holds. -/
@[expose] def feasible (ψ : PropMaxSAT Atom) (v : Atom → Bool) : Prop :=
  ∀ A ∈ ψ.hard, A.eval v = true

/-- Total weight of soft propositions falsified by `v`. -/
@[expose] def cost (ψ : PropMaxSAT Atom) (v : Atom → Bool) : ℕ :=
  (ψ.soft.map fun Aw => if Aw.1.eval v then 0 else Aw.2).sum

/-- Total weight of all soft propositions in `ψ`. -/
@[expose] def totalWeight (ψ : PropMaxSAT Atom) : ℕ :=
  (ψ.soft.map Prod.snd).sum

/-- Total weight of soft propositions satisfied by `v`. -/
@[expose] def satisfiedWeight (ψ : PropMaxSAT Atom) (v : Atom → Bool) : ℕ :=
  (ψ.soft.map fun Aw => if Aw.1.eval v then Aw.2 else 0).sum

theorem feasible_congr {ψ : PropMaxSAT Atom} {v w : Atom → Bool}
    (h : ∀ x ∈ ψ.atoms, v x = w x) : ψ.feasible v ↔ ψ.feasible w :=
  forall₂_congr fun A hA => by
    rw [Proposition.eval_congr fun x hx =>
      h x (List.mem_flatMap.2 ⟨A, List.mem_append_left _ hA, hx⟩)]

theorem cost_congr {ψ : PropMaxSAT Atom} {v w : Atom → Bool}
    (h : ∀ x ∈ ψ.atoms, v x = w x) : ψ.cost v = ψ.cost w :=
  congrArg List.sum (List.map_congr_left fun Aw hAw => by
    rw [Proposition.eval_congr fun x hx =>
      h x (List.mem_flatMap.2 ⟨Aw.1, List.mem_append_right _ (List.mem_map_of_mem hAw), hx⟩)])

/-- Minimum cost among feasible atom valuations of `ψ`, or `⊤` when `ψ.hard` is unsatisfiable. -/
noncomputable def optimum (ψ : PropMaxSAT Atom) : WithTop ℕ :=
  minCostOf ψ.feasible ψ.cost

theorem optimum_eq_top_iff (ψ : PropMaxSAT Atom) : ψ.optimum = ⊤ ↔ ¬ ∃ v, ψ.feasible v :=
  minCostOf_eq_top_iff ψ.feasible ψ.cost

theorem optimum_ne_top_iff (ψ : PropMaxSAT Atom) : ψ.optimum ≠ ⊤ ↔ ∃ v, ψ.feasible v := by
  rw [ne_eq, optimum_eq_top_iff, not_not]

theorem exists_feasible_cost_eq_optimum {ψ : PropMaxSAT Atom} (h : ∃ v, ψ.feasible v) :
    ∃ v : Atom → Bool, ψ.feasible v ∧ (ψ.cost v : WithTop ℕ) = ψ.optimum :=
  exists_feas_cost_eq_minCostOf h

theorem optimum_le_cost {ψ : PropMaxSAT Atom} {v : Atom → Bool} (hv : ψ.feasible v) :
    ψ.optimum ≤ (ψ.cost v : WithTop ℕ) :=
  minCostOf_le_cost hv

theorem le_optimum_iff {ψ : PropMaxSAT Atom} {k : ℕ} :
    (k : WithTop ℕ) ≤ ψ.optimum ↔ ∀ v : Atom → Bool, ψ.feasible v → k ≤ ψ.cost v :=
  le_minCostOf_iff

/-- Computable optimum for propositional MaxSAT instances over atoms with decidable equality. -/
@[expose] def computeOptimum [DecidableEq Atom] (ψ : PropMaxSAT Atom) : WithTop ℕ :=
  branchMinCost (fun v => ψ.hard.all fun A => A.eval v) ψ.cost ψ.atoms.eraseDups (fun _ => false)

theorem computeOptimum_eq_optimum [DecidableEq Atom] (ψ : PropMaxSAT Atom) :
    ψ.computeOptimum = ψ.optimum :=
  (branchMinCost_eq_minCostOf (fun v => ψ.hard.all fun A => A.eval v) ψ.cost ψ.atoms.eraseDups
    (fun h => Bool.eq_iff_iff.2 (by
      simpa only [List.all_eq_true, feasible] using
        (feasible_congr fun x hx => h x (List.mem_eraseDups.2 hx) : ψ.feasible _ ↔ ψ.feasible _)))
    (fun h => cost_congr fun x hx => h x (List.mem_eraseDups.2 hx)) _).trans
    (congrArg (minCostOf · ψ.cost) (funext fun _ => propext List.all_eq_true))

/-! #### Shared Tseitin / Plaisted–Greenbaum translation helpers -/

private theorem feasible_withDefs_tseitinExtend
    {defs : Proposition Atom → CNF (Atom ⊕ Proposition Atom)}
    {ψ : PropMaxSAT Atom} {v : Atom → Bool}
    (hdefs : CNF.eval (Proposition.tseitinExtend v) (ψ.allProps.flatMap defs) = true)
    (hv : ψ.feasible v) :
    MaxSAT.feasible
      ⟨ψ.allProps.flatMap defs ++ ψ.hard.map fun A => [(A.tseitinVar, true)],
        ψ.soft.map fun Aw => ([(Aw.1.tseitinVar, true)], Aw.2)⟩
      (Proposition.tseitinExtend v) := by
  simp only [MaxSAT.feasible, CNF.eval_append, Bool.and_eq_true, hdefs, true_and,
    CNF.eval_eq_true_iff, List.mem_map]
  rintro c ⟨A, hA, rfl⟩
  simpa [Proposition.tseitinExtend_tseitinVar] using hv A hA

private theorem cost_withDefs_tseitinExtend
    {defs : Proposition Atom → CNF (Atom ⊕ Proposition Atom)}
    (ψ : PropMaxSAT Atom) (v : Atom → Bool) :
    MaxSAT.cost
      ⟨ψ.allProps.flatMap defs ++ ψ.hard.map fun A => [(A.tseitinVar, true)],
        ψ.soft.map fun Aw => ([(Aw.1.tseitinVar, true)], Aw.2)⟩
      (Proposition.tseitinExtend v) = ψ.cost v := by
  simp [MaxSAT.cost, cost, List.map_map, Function.comp_def, Proposition.tseitinExtend_tseitinVar]

private theorem length_le_three_hard_withDefs
    {defs : Proposition Atom → CNF (Atom ⊕ Proposition Atom)}
    (hdefs : ∀ {A : Proposition Atom} {c}, c ∈ defs A → c.length ≤ 3)
    {ψ : PropMaxSAT Atom} {c : Clause (Atom ⊕ Proposition Atom)}
    (hc : c ∈ ψ.allProps.flatMap defs ++ ψ.hard.map fun A => [(A.tseitinVar, true)]) :
    c.length ≤ 3 := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hc
  exact hc.elim (fun ⟨_, _, hcA⟩ => hdefs hcA) fun ⟨_, _, h⟩ => by simp [← h]

private theorem length_le_three_soft_withDefs {ψ : PropMaxSAT Atom}
    {cw : Clause (Atom ⊕ Proposition Atom) × ℕ}
    (hcw : cw ∈ ψ.soft.map fun Aw => ([(Aw.1.tseitinVar, true)], Aw.2)) :
    cw.1.length ≤ 3 := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hcw
  simp

private theorem feasible_withDefs_elim
    {defs : Proposition Atom → CNF (Atom ⊕ Proposition Atom)}
    {ψ : PropMaxSAT Atom} {σ : Atom ⊕ Proposition Atom → Bool}
    (hσ : MaxSAT.feasible
      ⟨ψ.allProps.flatMap defs ++ ψ.hard.map fun A => [(A.tseitinVar, true)],
        ψ.soft.map fun Aw => ([(Aw.1.tseitinVar, true)], Aw.2)⟩ σ) :
    (∀ A ∈ ψ.allProps, (defs A).eval σ = true) ∧
      ∀ A ∈ ψ.hard, σ A.tseitinVar = true := by
  simp only [MaxSAT.feasible, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
    CNF.eval_map_eq_true_iff] at hσ
  exact ⟨hσ.1, fun A hA => by simpa using hσ.2 A hA⟩

private theorem optimum_withDefs_eq {M : MaxSAT (Atom ⊕ Proposition Atom)} {ψ : PropMaxSAT Atom}
    (hfwd : ∀ {v}, ψ.feasible v → M.feasible (Proposition.tseitinExtend v))
    (hcfwd : ∀ v, M.cost (Proposition.tseitinExtend v) = ψ.cost v)
    (hbwd : ∀ {σ}, M.feasible σ → ψ.feasible (σ ∘ Sum.inl))
    (hcbwd : ∀ {σ}, M.feasible σ → ψ.cost (σ ∘ Sum.inl) ≤ M.cost σ) :
    M.optimum = ψ.optimum :=
  le_antisymm
    (minCostOf_le_minCostOf fun v hv => ⟨Proposition.tseitinExtend v, hfwd hv, (hcfwd v).le⟩)
    (minCostOf_le_minCostOf fun σ hσ => ⟨σ ∘ Sum.inl, hbwd hσ, hcbwd hσ⟩)

/-! #### Tseitin translation -/

/-- The Tseitin translation of `ψ` into a clausal weighted partial MaxSAT instance: hard
definitional clauses for every hard and soft proposition, unit hard clauses for `ψ.hard`, and
unit soft clauses for `ψ.soft` preserving weights. -/
@[expose] def toTseitin (ψ : PropMaxSAT Atom) : MaxSAT (Atom ⊕ Proposition Atom) where
  hard := ψ.allProps.flatMap Proposition.tseitinDefs ++
    ψ.hard.map fun A => [(A.tseitinVar, true)]
  soft := ψ.soft.map fun Aw => ([(Aw.1.tseitinVar, true)], Aw.2)

theorem feasible_toTseitin_tseitinExtend {ψ : PropMaxSAT Atom} {v : Atom → Bool}
    (hv : ψ.feasible v) : ψ.toTseitin.feasible (Proposition.tseitinExtend v) :=
  feasible_withDefs_tseitinExtend (Proposition.eval_tseitinDefs_flatMap_tseitinExtend v _) hv

theorem cost_toTseitin_tseitinExtend (ψ : PropMaxSAT Atom) (v : Atom → Bool) :
    ψ.toTseitin.cost (Proposition.tseitinExtend v) = ψ.cost v :=
  cost_withDefs_tseitinExtend ψ v

theorem feasible_of_feasible_toTseitin {ψ : PropMaxSAT Atom}
    {σ : Atom ⊕ Proposition Atom → Bool} (hσ : ψ.toTseitin.feasible σ) :
    ψ.feasible (σ ∘ Sum.inl) :=
  let ⟨hdefs, hhard⟩ := feasible_withDefs_elim hσ
  fun A hA => (Proposition.eval_tseitinVar_of_eval_tseitinDefs
    (hdefs A (List.mem_append_left _ hA))).symm.trans (hhard A hA)

theorem cost_toTseitin_eq {ψ : PropMaxSAT Atom} {σ : Atom ⊕ Proposition Atom → Bool}
    (hσ : ψ.toTseitin.feasible σ) : ψ.toTseitin.cost σ = ψ.cost (σ ∘ Sum.inl) := by
  simp only [MaxSAT.cost, cost, toTseitin, List.map_map, Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun Aw hAw => by
    simp [Proposition.eval_tseitinVar_of_eval_tseitinDefs
      ((feasible_withDefs_elim hσ).1 Aw.1
        (List.mem_append_right _ (List.mem_map_of_mem hAw))), Function.comp_def])

/-- Under a feasible assignment for `ψ.toTseitin`, every variable appearing in `ψ.toTseitin`
carries the value assigned by `Proposition.tseitinExtend` to its atom restriction. -/
theorem eq_tseitinExtend_of_feasible_toTseitin {ψ : PropMaxSAT Atom}
    {σ : Atom ⊕ Proposition Atom → Bool} (hσ : ψ.toTseitin.feasible σ)
    {y : Atom ⊕ Proposition Atom} (hy : y ∈ ψ.toTseitin.vars) :
    σ y = Proposition.tseitinExtend (σ ∘ Sum.inl) y := by
  simp only [MaxSAT.feasible, toTseitin, CNF.eval_append, Bool.and_eq_true] at hσ
  have hunit {A : Proposition Atom} (hA : A ∈ ψ.allProps) (hyA : y = A.tseitinVar) :=
    Proposition.eq_tseitinExtend_of_eval_tseitinDefs
      ((CNF.eval_flatMap_eq_true_iff σ ψ.allProps Proposition.tseitinDefs).1 hσ.1 A hA) (.inl hyA)
  simp only [MaxSAT.vars, MaxSAT.softClauses, toTseitin, List.mem_append, List.map_map,
    CNF.mem_vars, List.mem_map] at hy
  rcases hy with ⟨c, hcdefs | ⟨A, hA, rfl⟩, b, hb⟩ | ⟨c, ⟨Aw, hAw, rfl⟩, b, hb⟩
  · exact Proposition.eq_tseitinExtend_of_eval_tseitinDefs_flatMap hσ.1
      (CNF.mem_vars.2 ⟨c, hcdefs, b, hb⟩)
  · exact hunit (List.mem_append_left _ hA) (Prod.mk.inj (List.mem_singleton.1 hb)).1
  · exact hunit (List.mem_append_right _ (List.mem_map_of_mem hAw))
      (Prod.mk.inj (List.mem_singleton.1 hb)).1

/-- Feasible assignments for `ψ.toTseitin` are uniquely determined on the variables of
`ψ.toTseitin` by their restriction to the atoms. -/
theorem eq_of_feasible_toTseitin {ψ : PropMaxSAT Atom}
    {σ τ : Atom ⊕ Proposition Atom → Bool}
    (hσ : ψ.toTseitin.feasible σ) (hτ : ψ.toTseitin.feasible τ)
    (hatoms : σ ∘ Sum.inl = τ ∘ Sum.inl) {y : Atom ⊕ Proposition Atom}
    (hy : y ∈ ψ.toTseitin.vars) : σ y = τ y := by
  rw [eq_tseitinExtend_of_feasible_toTseitin hσ hy,
    eq_tseitinExtend_of_feasible_toTseitin hτ hy, hatoms]

/-- **The Tseitin translation preserves the MaxSAT optimum.** -/
theorem optimum_toTseitin (ψ : PropMaxSAT Atom) : ψ.toTseitin.optimum = ψ.optimum :=
  optimum_withDefs_eq feasible_toTseitin_tseitinExtend (cost_toTseitin_tseitinExtend ψ)
    feasible_of_feasible_toTseitin fun hσ => (cost_toTseitin_eq hσ).ge

theorem length_hard_toTseitin_le (ψ : PropMaxSAT Atom) :
    ψ.toTseitin.hard.length ≤ 3 * ψ.totalSize + ψ.hard.length := by
  simpa only [toTseitin, totalSize, List.length_append, List.length_map] using
    Nat.add_le_add_right (Proposition.length_tseitinDefs_flatMap_le ψ.allProps) ψ.hard.length

@[simp]
theorem length_soft_toTseitin (ψ : PropMaxSAT Atom) : ψ.toTseitin.soft.length = ψ.soft.length := by
  simp [toTseitin]

theorem length_le_three_of_mem_toTseitin_hard {ψ : PropMaxSAT Atom}
    {c : Clause (Atom ⊕ Proposition Atom)} (hc : c ∈ ψ.toTseitin.hard) : c.length ≤ 3 :=
  length_le_three_hard_withDefs Proposition.length_le_three_of_mem_tseitinDefs hc

theorem length_le_three_of_mem_toTseitin_soft {ψ : PropMaxSAT Atom}
    {cw : Clause (Atom ⊕ Proposition Atom) × ℕ} (hcw : cw ∈ ψ.toTseitin.soft) :
    cw.1.length ≤ 3 :=
  length_le_three_soft_withDefs hcw

/-! #### Plaisted–Greenbaum translation -/

/-- The positive-polarity Plaisted–Greenbaum translation of `ψ` into a clausal weighted partial
MaxSAT instance. -/
@[expose] def toPlaistedGreenbaum (ψ : PropMaxSAT Atom) : MaxSAT (Atom ⊕ Proposition Atom) where
  hard := ψ.allProps.flatMap (Proposition.plaistedGreenbaumDefs true) ++
    ψ.hard.map fun A => [(A.tseitinVar, true)]
  soft := ψ.soft.map fun Aw => ([(Aw.1.tseitinVar, true)], Aw.2)

theorem feasible_toPlaistedGreenbaum_tseitinExtend {ψ : PropMaxSAT Atom} {v : Atom → Bool}
    (hv : ψ.feasible v) : ψ.toPlaistedGreenbaum.feasible (Proposition.tseitinExtend v) :=
  feasible_withDefs_tseitinExtend
    (Proposition.eval_plaistedGreenbaumDefs_flatMap_tseitinExtend v _) hv

theorem cost_toPlaistedGreenbaum_tseitinExtend (ψ : PropMaxSAT Atom) (v : Atom → Bool) :
    ψ.toPlaistedGreenbaum.cost (Proposition.tseitinExtend v) = ψ.cost v :=
  cost_withDefs_tseitinExtend ψ v

theorem feasible_of_feasible_toPlaistedGreenbaum {ψ : PropMaxSAT Atom}
    {σ : Atom ⊕ Proposition Atom → Bool} (hσ : ψ.toPlaistedGreenbaum.feasible σ) :
    ψ.feasible (σ ∘ Sum.inl) :=
  let ⟨hdefs, hhard⟩ := feasible_withDefs_elim hσ
  fun A hA => Proposition.eval_eq_of_eval_plaistedGreenbaumDefs
    (hdefs A (List.mem_append_left _ hA)) (hhard A hA)

/-- Under a feasible assignment for `ψ.toPlaistedGreenbaum`, the cost of its atom restriction
never exceeds the cost of the translated assignment. -/
theorem cost_le_cost_toPlaistedGreenbaum {ψ : PropMaxSAT Atom}
    {σ : Atom ⊕ Proposition Atom → Bool} (hσ : ψ.toPlaistedGreenbaum.feasible σ) :
    ψ.cost (σ ∘ Sum.inl) ≤ ψ.toPlaistedGreenbaum.cost σ := by
  simp only [cost, MaxSAT.cost, toPlaistedGreenbaum, List.map_map, Function.comp_def]
  refine List.sum_le_sum fun Aw hAw => ?_
  cases hvar : σ Aw.1.tseitinVar
  · by_cases hprop : Aw.1.eval (fun x => σ (.inl x)) = true <;> simp [hvar, hprop]
  · have hprop : Aw.1.eval (fun x => σ (.inl x)) = true :=
      Proposition.eval_eq_of_eval_plaistedGreenbaumDefs
        ((feasible_withDefs_elim hσ).1 Aw.1
          (List.mem_append_right _ (List.mem_map_of_mem hAw))) hvar
    simp [hvar, hprop]

/-- **The Plaisted–Greenbaum translation preserves the MaxSAT optimum.** -/
theorem optimum_toPlaistedGreenbaum (ψ : PropMaxSAT Atom) :
    ψ.toPlaistedGreenbaum.optimum = ψ.optimum :=
  optimum_withDefs_eq feasible_toPlaistedGreenbaum_tseitinExtend
    (cost_toPlaistedGreenbaum_tseitinExtend ψ)
    feasible_of_feasible_toPlaistedGreenbaum cost_le_cost_toPlaistedGreenbaum

/-- Unlike `PropMaxSAT.toTseitin`, feasible assignments for `PropMaxSAT.toPlaistedGreenbaum` are
not uniquely determined by their restriction to atoms even on all variables of the translation. -/
theorem not_forall_eq_of_feasible_toPlaistedGreenbaum [Nonempty Atom] :
    ¬ ∀ (ψ : PropMaxSAT Atom) (σ τ : Atom ⊕ Proposition Atom → Bool),
      ψ.toPlaistedGreenbaum.feasible σ → ψ.toPlaistedGreenbaum.feasible τ →
        σ ∘ Sum.inl = τ ∘ Sum.inl → ∀ y ∈ ψ.toPlaistedGreenbaum.vars, σ y = τ y := fun h =>
  Proposition.not_forall_eq_of_eval_plaistedGreenbaumCNF fun A σ τ hσ hτ hatoms y hy => by
    simp only [Proposition.plaistedGreenbaumCNF, CNF.eval_cons, Clause.eval_cons, Literal.eval_mk,
      Clause.eval_nil, Bool.or_false, beq_iff_eq, Bool.and_eq_true] at hσ hτ
    refine h ⟨[A], []⟩ σ τ (by simp [MaxSAT.feasible, toPlaistedGreenbaum, allProps, hσ.1, hσ.2])
      (by simp [MaxSAT.feasible, toPlaistedGreenbaum, allProps, hτ.1, hτ.2]) hatoms y ?_
    obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hy
    exact List.mem_append_left _ (CNF.mem_vars.2 ⟨c, (List.mem_cons.1 hc).elim
      (fun h => h ▸ List.mem_append_right _ (List.mem_map_of_mem List.mem_cons_self))
      fun hc => List.mem_append_left _
        (List.mem_flatMap.2 ⟨A, List.mem_append_left _ List.mem_cons_self, hc⟩), b, hb⟩)

theorem length_hard_toPlaistedGreenbaum_le (ψ : PropMaxSAT Atom) :
    ψ.toPlaistedGreenbaum.hard.length ≤ 2 * ψ.totalSize + ψ.hard.length := by
  simpa only [toPlaistedGreenbaum, totalSize, List.length_append, List.length_map] using
    Nat.add_le_add_right (Proposition.length_plaistedGreenbaumDefs_flatMap_le ψ.allProps)
      ψ.hard.length

@[simp]
theorem length_soft_toPlaistedGreenbaum (ψ : PropMaxSAT Atom) :
    ψ.toPlaistedGreenbaum.soft.length = ψ.soft.length := by
  simp [toPlaistedGreenbaum]

theorem length_le_three_of_mem_toPlaistedGreenbaum_hard {ψ : PropMaxSAT Atom}
    {c : Clause (Atom ⊕ Proposition Atom)} (hc : c ∈ ψ.toPlaistedGreenbaum.hard) :
    c.length ≤ 3 :=
  length_le_three_hard_withDefs Proposition.length_le_three_of_mem_plaistedGreenbaumDefs hc

theorem length_le_three_of_mem_toPlaistedGreenbaum_soft {ψ : PropMaxSAT Atom}
    {cw : Clause (Atom ⊕ Proposition Atom) × ℕ} (hcw : cw ∈ ψ.toPlaistedGreenbaum.soft) :
    cw.1.length ≤ 3 :=
  length_le_three_soft_withDefs hcw

end PropMaxSAT

end Cslib.Logic.PL
