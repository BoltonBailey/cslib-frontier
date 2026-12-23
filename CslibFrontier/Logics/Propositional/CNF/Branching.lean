/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BranchingVector
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import CslibFrontier.Logics.Propositional.CNF.Tautology
import CslibFrontier.Foundations.Data.List.Blocks

/-!
# Explicit SAT branching rules: covering vs. partitioning and sub-`2 ^ n` search trees

Branching SAT algorithms split a CNF formula `φ` into child formulas. Depending on the rule, child
branches either **cover** satisfying assignments (`CNF.CoversModels`: `φ.eval σ = true` iff some
branch evaluates to `true`, sufficient for decision and giving a subadditive model-count bound) or
**partition** them (`CNF.PartitionsModels`: every model of `φ` satisfies a unique branch and every
non-model satisfies none, conserving `modelCountOn` exactly across branches).

We package formula-level branching rules with their declared disposition (`CNF.BranchMode`,
`CNF.BranchRule`) and prove the exact disposition of three standard SAT rules:
* **Binary variable split** (`CNF.varSplitBranches v φ`): branching vector `[1, 1]`, partitions
  satisfying assignments (`CNF.partitionsModels_varSplitBranches`).
* **Naive clause literal cover** (`CNF.clauseCoverBranches c φ` for `c ∈ φ`): branching vector
  `[1, …, 1]`, covers satisfying assignments (`CNF.coversModels_clauseCoverBranches`), and fails to
  partition them in general, as witnessed on the single-clause formula `φ = [[l₁, l₂]]` whenever
  `l₁.1 ≠ l₂.1` (`CNF.not_partitionsModels_clauseCoverBranches_two`).
* **Disjoint prefix `k`-clause branching** (`CNF.clausePrefixBranches c φ` for `c ∈ φ`, fixing
  `[l₁]`, `[¬l₁, l₂]`, …, `[¬l₁, …, ¬l_{b-1}, l_b]`): partitions satisfying assignments
  (`CNF.partitionsModels_clausePrefixBranches`).

Eliminating assigned variables along disjoint prefix branches gives a terminating
`BranchingVector.BranchingTree` (`CNF.clausePrefixTree k` on `CNF.ClauseBranchState V`) with step
vector `prefixSteps b` (`b ≤ k`), conserving `modelCountOn`, deciding `Satisfiable` at its leaves,
and bounding the search tree by `(2 - (1 / 2) ^ k) ^ n` leaves (`< 2 ^ n` for `k ≥ 1`, `n ≥ 1`) and
`goldenBranchFactor ^ n` leaves for `2`-CNF.

## Main definitions

* `Cslib.Logic.PL.CNF.CoversModels`, `Cslib.Logic.PL.CNF.PartitionsModels`: covering and
  partitioning semantics for lists of child CNF formulas.
* `Cslib.Logic.PL.CNF.BranchMode`, `Cslib.Logic.PL.CNF.BranchRule`: branching rule specification
  recording covering vs. partitioning disposition.
* `Cslib.Logic.PL.CNF.varSplitBranches`, `Cslib.Logic.PL.CNF.clauseCoverBranches`,
  `Cslib.Logic.PL.CNF.clausePrefixBranches`: explicit SAT branching rules.
* `Cslib.Logic.PL.CNF.ClauseBranchState`, `Cslib.Logic.PL.CNF.clausePrefixTree`:
  variable-eliminating disjoint prefix `k`-clause `BranchingTree`.

## Main results

* `Cslib.Logic.PL.CNF.CoversModels.satisfiable_iff`,
  `Cslib.Logic.PL.CNF.CoversModels.modelCountOn_le_sum`,
  `Cslib.Logic.PL.CNF.PartitionsModels.modelCountOn_eq_sum`: decision equivalence, subadditivity,
  and exact count additivity.
* `Cslib.Logic.PL.CNF.partitionsModels_varSplitBranches`,
  `Cslib.Logic.PL.CNF.coversModels_clauseCoverBranches`,
  `Cslib.Logic.PL.CNF.not_partitionsModels_clauseCoverBranches_two`,
  `Cslib.Logic.PL.CNF.partitionsModels_clausePrefixBranches`: disposition of the three rules.
* `Cslib.Logic.PL.CNF.modelCountOn_eq_sum_clausePrefixTree_leaves`,
  `Cslib.Logic.PL.CNF.satisfiable_iff_exists_clausePrefixTree_leaf`,
  `Cslib.Logic.PL.CNF.leafCount_clausePrefixTree_le`,
  `Cslib.Logic.PL.CNF.leafCount_clausePrefixTree_two_le`: exact leaf count conservation,
  satisfiability equivalence, sub-`2 ^ n` `(2 - (1 / 2) ^ k) ^ n` bound, and golden-ratio `2`-CNF
  bound.

## References

* [F. V. Fomin, D. Kratsch, *Exact Exponential Algorithms*][FominKratsch2010]
-/

public section

namespace Cslib.Logic.PL.CNF

open Cslib.BranchingVector

variable {V : Type*}

/-! ### Covering vs. partitioning branch semantics -/

/-- `branches` **covers** the satisfying assignments of `φ`: an assignment satisfies `φ` if and only
if it satisfies at least one child formula in `branches`. -/
@[expose] def CoversModels (φ : CNF V) (branches : List (CNF V)) : Prop :=
  ∀ σ : V → Bool, φ.eval σ = true ↔ ∃ ψ ∈ branches, ψ.eval σ = true

/-- `branches` **partitions** the satisfying assignments of `φ`: every satisfying assignment of `φ`
satisfies a unique child formula in `branches`, and every non-satisfying assignment satisfies no
child formula. -/
@[expose] def PartitionsModels (φ : CNF V) (branches : List (CNF V)) : Prop :=
  ∀ σ : V → Bool, (branches.countP fun ψ : CNF V => ψ.eval σ) = if φ.eval σ then 1 else 0

/-- Whether a branching rule merely covers satisfying assignments or partitions them into pairwise
disjoint branches. -/
inductive BranchMode where
  /-- Every model of the parent satisfies at least one child, and every child model satisfies the
  parent (`CoversModels`). -/
  | covering
  /-- Every model of the parent satisfies a unique child, and non-models satisfy none
  (`PartitionsModels`). -/
  | partitioning
  deriving DecidableEq, Repr

/-- Formula-level SAT branching rule bundled with its declared `BranchMode` and soundness proof. -/
structure BranchRule (V : Type*) where
  /-- Declared solution-set disposition (`covering` or `partitioning`). -/
  mode : BranchMode
  /-- Domain of formulas on which the rule applies. -/
  valid : CNF V → Prop
  /-- Child formulas produced from an input formula. -/
  apply : CNF V → List (CNF V)
  /-- Verification of the declared disposition on `valid` formulas. -/
  sound : ∀ φ, valid φ →
    match mode with
    | .covering => CoversModels φ (apply φ)
    | .partitioning => PartitionsModels φ (apply φ)

/-- Every partitioning branching rule is in particular a covering branching rule. -/
theorem PartitionsModels.coversModels {φ : CNF V} {branches : List (CNF V)}
    (h : PartitionsModels φ branches) : CoversModels φ branches := fun σ => by
  rw [← List.countP_pos_iff, h σ]
  cases φ.eval σ <;> simp

/-- A covering branching rule preserves satisfiability (`φ.Satisfiable` iff some branch is
satisfiable). -/
theorem CoversModels.satisfiable_iff {φ : CNF V} {branches : List (CNF V)}
    (h : CoversModels φ branches) :
    φ.Satisfiable ↔ ∃ ψ ∈ branches, ψ.Satisfiable :=
  ⟨fun ⟨σ, hσ⟩ => ((h σ).mp hσ).imp fun _ ⟨hψ, hψσ⟩ => ⟨hψ, σ, hψσ⟩,
   fun ⟨ψ, hψ, σ, hψσ⟩ => ⟨σ, (h σ).mpr ⟨ψ, hψ, hψσ⟩⟩⟩

/-- A partitioning branching rule preserves satisfiability. -/
theorem PartitionsModels.satisfiable_iff {φ : CNF V} {branches : List (CNF V)}
    (h : PartitionsModels φ branches) :
    φ.Satisfiable ↔ ∃ ψ ∈ branches, ψ.Satisfiable :=
  h.coversModels.satisfiable_iff

private def extDeclared [DecidableEq V] (declared : Finset V) (σ : declared → Bool) (v : V) :
    Bool :=
  if hv : v ∈ declared then σ ⟨v, hv⟩ else false

private theorem modelCountOn_eq_sum_ite [DecidableEq V] (φ : CNF V) (declared : Finset V) :
    φ.modelCountOn declared =
      ∑ σ : declared → Bool, if φ.eval (extDeclared declared σ) then 1 else 0 :=
  Finset.card_filter _ _

private theorem sum_map_modelCountOn [DecidableEq V] (branches : List (CNF V))
    (declared : Finset V) :
    (branches.map fun ψ => ψ.modelCountOn declared).sum =
      ∑ σ : declared → Bool, branches.countP fun ψ : CNF V => ψ.eval (extDeclared declared σ) := by
  simp only [modelCountOn_eq_sum_ite, ← Finset.sum_list_sum_comm, ← List.length_filter_eq_sum,
    ← List.countP_eq_length_filter]

/-- **Subadditivity of covering rules.** If `CoversModels φ branches`, then
`φ.modelCountOn declared` is at most the sum of `ψ.modelCountOn declared` over `ψ ∈ branches`. -/
theorem CoversModels.modelCountOn_le_sum [DecidableEq V] {φ : CNF V} {branches : List (CNF V)}
    (h : CoversModels φ branches) (declared : Finset V) :
    φ.modelCountOn declared ≤ (branches.map fun ψ => ψ.modelCountOn declared).sum := by
  rw [modelCountOn_eq_sum_ite, sum_map_modelCountOn]
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs with heval <;> simp [Nat.succ_le_iff, List.countP_pos_iff, ← h _, heval]

/-- **Additivity of partitioning rules.** If `PartitionsModels φ branches`, then
`φ.modelCountOn declared` equals the sum of `ψ.modelCountOn declared` over `ψ ∈ branches`. -/
theorem PartitionsModels.modelCountOn_eq_sum [DecidableEq V] {φ : CNF V} {branches : List (CNF V)}
    (h : PartitionsModels φ branches) (declared : Finset V) :
    φ.modelCountOn declared = (branches.map fun ψ => ψ.modelCountOn declared).sum := by
  rw [modelCountOn_eq_sum_ite, sum_map_modelCountOn]
  exact Finset.sum_congr rfl fun σ _ => (h _).symm

/-! ### Explicit formula-level SAT branching rules -/

/-- **Binary variable split** on `v`: add the unit clause `[(v, true)]` or `[(v, false)]`. -/
@[expose] def varSplitBranches (v : V) (φ : CNF V) : List (CNF V) :=
  [[(v, true)] :: φ, [(v, false)] :: φ]

/-- Binary variable splitting partitions satisfying assignments on every formula. -/
theorem partitionsModels_varSplitBranches (v : V) (φ : CNF V) :
    PartitionsModels φ (varSplitBranches v φ) := fun σ => by
  simp only [varSplitBranches, List.countP_cons, List.countP_nil, eval_cons, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk]
  cases σ v <;> cases φ.eval σ <;> rfl

/-- Packaged `BranchRule` for binary variable splitting (`mode = .partitioning`). -/
@[expose] def varSplitRule (v : V) : BranchRule V where
  mode := .partitioning
  valid _ := True
  apply := varSplitBranches v
  sound φ _ := partitionsModels_varSplitBranches v φ

/-- **Naive clause literal cover** on `c`: one branch `[l] :: φ` per literal occurrence `l ∈ c`. -/
@[expose] def clauseCoverBranches (c : Clause V) (φ : CNF V) : List (CNF V) :=
  c.map fun l => [l] :: φ

/-- Naive clause literal branching covers satisfying assignments whenever `c ∈ φ`. -/
theorem coversModels_clauseCoverBranches {c : Clause V} {φ : CNF V} (hc : c ∈ φ) :
    CoversModels φ (clauseCoverBranches c φ) := fun σ => by
  simp only [clauseCoverBranches, List.mem_map, exists_exists_and_eq_and, eval_cons,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.and_eq_true, Literal.eval_eq_true_iff,
    ← and_assoc, exists_and_right, ← Clause.eval_eq_true_iff]
  exact (and_iff_right_of_imp fun hφ => (CNF.eval_eq_true_iff σ φ).mp hφ c hc).symm

/-- Packaged `BranchRule` for naive clause literal branching (`mode = .covering`). -/
@[expose] def clauseCoverRule (c : Clause V) : BranchRule V where
  mode := .covering
  valid φ := c ∈ φ
  apply := clauseCoverBranches c
  sound _ hc := coversModels_clauseCoverBranches hc

/-- **Naive clause literal branching does not partition models.** On `[ [l₁, l₂] ]` with distinct
variables `l₁.1 ≠ l₂.1`, setting both literals `true` satisfies both branches simultaneously. -/
theorem not_partitionsModels_clauseCoverBranches_two {l₁ l₂ : Literal V}
    (hne : l₁.1 ≠ l₂.1) :
    ¬ PartitionsModels [[l₁, l₂]] (clauseCoverBranches [l₁, l₂] [[l₁, l₂]]) := by
  classical
  intro hpart
  have hspec := hpart (Function.update (Function.update (fun _ => false) l₁.1 l₁.2) l₂.1 l₂.2)
  simp [clauseCoverBranches, eval_cons, eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_eq_true_iff, Function.update_of_ne hne] at hspec

/-- Disjoint literal prefixes `[l₁]`, `[¬l₁, l₂]`, …, `[¬l₁, …, ¬l_{b-1}, l_b]` of a clause `c`. -/
@[expose] def clausePrefixLitsList : Clause V → List (List (Literal V))
  | [] => []
  | l :: ls => [l] :: (clausePrefixLitsList ls).map (Std.Internal.Sat.Literal.negate l :: ·)

@[simp] theorem length_clausePrefixLitsList (c : Clause V) :
    (clausePrefixLitsList c).length = c.length := by
  induction c <;> simp only [clausePrefixLitsList, List.length_nil, List.length_cons,
    List.length_map, *]

/-- The prefix lengths of `clausePrefixLitsList c` form the branching vector `prefixSteps c.length`
(`[1, 2, …, c.length]`). -/
theorem map_length_clausePrefixLitsList (c : Clause V) :
    (clausePrefixLitsList c).map List.length = prefixSteps c.length := by
  have hshift : ∀ a n, (List.range' a n).map (· + 1) = List.range' (a + 1) n := fun a n =>
    Nat.rec (fun _ => rfl) (fun _ ih a => congrArg ((a + 1) :: ·) (ih (a + 1))) n a
  induction c with
  | nil => rfl
  | cons _ _ ih =>
    rw [clausePrefixLitsList, List.map_cons, List.length_singleton, List.length_cons, prefixSteps,
      List.range'_succ, ← hshift, ← prefixSteps, ← ih, List.map_map, List.map_map]
    rfl

/-- For any assignment `σ`, the number of prefixes in `clausePrefixLitsList c` satisfied by `σ` is
`1` when `c.eval σ = true` and `0` when `c.eval σ = false`. -/
theorem countP_all_clausePrefixLitsList (c : Clause V) (σ : V → Bool) :
    ((clausePrefixLitsList c).countP fun lits => lits.all (Literal.eval σ)) =
      if c.eval σ then 1 else 0 := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    cases hl : Literal.eval σ l <;>
      simp [clausePrefixLitsList, List.countP_map, Function.comp_def, Clause.eval_cons,
        Literal.eval_negate, hl, ih]

/-- **Disjoint prefix clause branching** (`[l₁]`, `[¬l₁, l₂]`, …) as formula-level unit-clause
extensions of `φ`. -/
@[expose] def clausePrefixBranches (c : Clause V) (φ : CNF V) : List (CNF V) :=
  (clausePrefixLitsList c).map fun lits => (lits.map (fun l => ([l] : Clause V)) ++ φ : CNF V)

@[local simp]
private theorem eval_map_singleton (lits : List (Literal V)) (σ : V → Bool) :
    CNF.eval σ (lits.map fun l => ([l] : Clause V)) = lits.all (Literal.eval σ) := by
  induction lits <;> simp [CNF.eval_cons, Clause.eval_cons, Clause.eval_nil, *]

private theorem map_fst_sublist_of_mem_clausePrefixLitsList {c : Clause V}
    {lits : List (Literal V)} (hlits : lits ∈ clausePrefixLitsList c) :
    List.Sublist (lits.map Prod.fst) (c.map Prod.fst) := by
  induction c generalizing lits with
  | nil => nomatch hlits
  | cons l ls ih =>
    rcases List.mem_cons.mp hlits with rfl | htail
    · exact .cons_cons l.1 (List.nil_sublist _)
    · obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp htail
      simpa [Std.Internal.Sat.Literal.negate] using List.Sublist.cons_cons l.1 (ih hrest)

/-- Whenever `c` holds on every model of `φ` (`∀ σ, φ.eval σ = true → c.eval σ = true`),
`clausePrefixBranches c φ` partitions the models of `φ`. -/
theorem partitionsModels_clausePrefixBranches_of_imp {c : Clause V} {φ : CNF V}
    (himp : ∀ σ : V → Bool, φ.eval σ = true → Clause.eval σ c = true) :
    PartitionsModels φ (clausePrefixBranches c φ) := fun σ => by
  cases hφ : φ.eval σ <;>
    simp [clausePrefixBranches, List.countP_map, Function.comp_def, hφ,
      countP_all_clausePrefixLitsList, himp]

/-- **Disjoint prefix clause branching partitions models** whenever `c ∈ φ`. -/
theorem partitionsModels_clausePrefixBranches {c : Clause V} {φ : CNF V} (hc : c ∈ φ) :
    PartitionsModels φ (clausePrefixBranches c φ) :=
  partitionsModels_clausePrefixBranches_of_imp fun σ hφ => (CNF.eval_eq_true_iff σ φ).mp hφ c hc

/-- Packaged `BranchRule` for disjoint prefix clause branching (`mode = .partitioning`). -/
@[expose] def clausePrefixRule (c : Clause V) : BranchRule V where
  mode := .partitioning
  valid φ := c ∈ φ
  apply := clausePrefixBranches c
  sound _ hc := partitionsModels_clausePrefixBranches hc

/-! ### Variable-eliminating disjoint prefix `k`-clause search tree -/

section Elimination

variable [DecidableEq V]

/-- Substitute a fixed literal `l = (v, b)` into `φ`: drop clauses containing `l` and delete `¬l`
from all remaining clauses. -/
@[expose] def substLit (l : Literal V) (φ : CNF V) : CNF V :=
  φ.filterMap fun c =>
    if l ∈ c then none else some (c.filter (· ≠ Std.Internal.Sat.Literal.negate l))

/-- The clauses of `substLit l φ` are the clauses of `φ` without `l`, with `¬l` deleted. -/
private theorem mem_substLit {l : Literal V} {φ : CNF V} {c' : Clause V}
    (hc' : c' ∈ substLit l φ) :
    ∃ c ∈ φ, l ∉ c ∧ c' = c.filter (· ≠ Std.Internal.Sat.Literal.negate l) := by
  obtain ⟨c, hc, hopt⟩ := List.mem_filterMap.1 hc'
  split_ifs at hopt with hmem
  exact ⟨c, hc, hmem, (Option.some.inj hopt).symm⟩

/-- A literal kept by `substLit l` in a clause without `l` has a variable other than `l.1`. -/
private theorem fst_ne_of_mem_filter {l l' : Literal V} {c : Clause V} (hmem : l ∉ c)
    (hl' : l' ∈ c.filter (· ≠ Std.Internal.Sat.Literal.negate l)) : l'.1 ≠ l.1 := by
  obtain ⟨hl'c, hne⟩ := List.mem_filter.mp hl'
  exact fun h => of_decide_eq_true hne
    (Prod.ext h (Bool.eq_not_of_ne fun hb => hmem (Prod.ext h hb ▸ hl'c)))

/-- Evaluating `substLit l φ` at `σ` agrees with evaluating `φ` at `Function.update σ l.1 l.2`. -/
theorem eval_substLit (l : Literal V) (φ : CNF V) (σ : V → Bool) :
    (substLit l φ).eval σ = φ.eval (Function.update σ l.1 l.2) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [Clause.eval_eq_true_iff]
  refine ⟨fun h c hc => ?_, fun h c' hc' => ?_⟩
  · by_cases hmem : l ∈ c
    · exact ⟨l, hmem, Function.update_self l.1 l.2 σ⟩
    · obtain ⟨l', hl', hσ'⟩ := h (c.filter (· ≠ Std.Internal.Sat.Literal.negate l))
        (List.mem_filterMap.mpr ⟨c, hc, by simp only [hmem, ↓reduceIte]⟩)
      exact ⟨l', (List.mem_filter.mp hl').1, by simpa [fst_ne_of_mem_filter hmem hl'] using hσ'⟩
  · obtain ⟨c, hc, hmem, rfl⟩ := mem_substLit hc'
    obtain ⟨l', hl', hupd⟩ := h c hc
    have hv : l'.1 ≠ l.1 := fun hv => hmem (Prod.ext hv (by simpa [hv] using hupd.symm) ▸ hl')
    exact ⟨l', List.mem_filter.mpr ⟨hl', decide_eq_true fun h => hv (congrArg Prod.fst h :)⟩,
      by simpa [hv] using hupd⟩

/-- Every variable occurring in `substLit l φ` belonged to `φ.vars.toFinset.erase l.1`. -/
theorem vars_substLit_subset (l : Literal V) (φ : CNF V) :
    (substLit l φ).vars.toFinset ⊆ φ.vars.toFinset.erase l.1 := by
  intro w hw
  obtain ⟨c', hc', b', hb'⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hw)
  obtain ⟨c, hc, hmem, rfl⟩ := mem_substLit hc'
  exact Finset.mem_erase.mpr ⟨fst_ne_of_mem_filter hmem hb',
    List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, b', (List.mem_filter.mp hb').1⟩)⟩

/-- `substLit l φ` eliminates every occurrence of `l.1`. -/
theorem notMem_vars_substLit (l : Literal V) (φ : CNF V) : l.1 ∉ (substLit l φ).vars := fun h =>
  (Finset.mem_erase.mp (vars_substLit_subset l φ (List.mem_toFinset.mpr h))).1 rfl

/-- `substLit` never increases maximum clause length. -/
theorem length_le_of_mem_substLit {l : Literal V} {φ : CNF V} {k : ℕ}
    (hk : ∀ c ∈ φ, c.length ≤ k) {c' : Clause V} (hc' : c' ∈ substLit l φ) :
    c'.length ≤ k := by
  obtain ⟨c, hc, -, rfl⟩ := mem_substLit hc'
  exact (List.length_filter_le _ c).trans (hk c hc)

/-- Adding `[l]` to `φ` on `U` (`l.1 ∈ U`) has the same model count as `substLit l φ` on
`U.erase l.1`. -/
theorem modelCountOn_cons_unit_eq_substLit {l : Literal V} {φ : CNF V} {U : Finset V}
    (hl : l.1 ∈ U) :
    CNF.modelCountOn (([l] : Clause V) :: φ) U = (substLit l φ).modelCountOn (U.erase l.1) := by
  let ins (b : Bool) (τ : U.erase l.1 → Bool) (u : U) : Bool :=
    if h : u.val = l.1 then b else τ ⟨u.val, Finset.mem_erase.mpr ⟨h, u.property⟩⟩
  have hext (b τ) :
      extDeclared U (ins b τ) = Function.update (extDeclared (U.erase l.1) τ) l.1 b := by
    funext v
    by_cases hv : v = l.1 <;> by_cases hvU : v ∈ U <;> simp [extDeclared, ins, hv, hvU, hl]
  rw [modelCountOn_eq_sum_ite, modelCountOn_eq_sum_ite, ← Fintype.sum_equiv
    ⟨fun p : Bool × (U.erase l.1 → Bool) => ins p.1 p.2,
     fun σ => (σ ⟨l.1, hl⟩, fun u => σ ⟨u.val, Finset.mem_of_mem_erase u.property⟩),
     fun ⟨_, _⟩ => Prod.ext (by simp [ins])
       (funext fun ⟨_, hv⟩ => by simp [ins, (Finset.mem_erase.mp hv).1]),
     fun _ => funext fun ⟨v, _⟩ => by by_cases h : v = l.1 <;> simp_all [ins]⟩ _ _ fun _ => rfl,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases hb : l.2 <;> simp [hext, eval_cons, Clause.eval_cons, Clause.eval_nil, eval_substLit,
    Literal.eval_eq_true_iff, hb]

/-- Sequentially substitute a list of literals into `φ`. -/
@[expose] def substLits (lits : List (Literal V)) (φ : CNF V) : CNF V :=
  lits.foldl (fun ψ l => substLit l ψ) φ

/-- Sequentially erase the variables of `lits` from `U`. -/
@[expose] def eraseLits (lits : List (Literal V)) (U : Finset V) : Finset V :=
  lits.foldl (fun S l => S.erase l.1) U

private theorem mem_erase_of_nodup {l : Literal V} {rest : List (Literal V)} {U : Finset V}
    (hnot : l.1 ∉ rest.map Prod.fst) (hsub : ∀ l' ∈ l :: rest, l'.1 ∈ U) :
    ∀ l' ∈ rest, l'.1 ∈ U.erase l.1 := fun l' hl' =>
  Finset.mem_erase.mpr ⟨fun h => hnot (List.mem_map.mpr ⟨l', hl', h⟩), hsub l' (.tail _ hl')⟩

/-- Erasing `lits` with distinct variables contained in `U` decreases `U.card` by `lits.length`. -/
theorem card_eraseLits_add {lits : List (Literal V)} {U : Finset V}
    (hnodup : (lits.map Prod.fst).Nodup) (hsub : ∀ l ∈ lits, l.1 ∈ U) :
    (eraseLits lits U).card + lits.length = U.card := by
  induction lits generalizing U with
  | nil => rfl
  | cons l rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [eraseLits, List.foldl_cons, List.length_cons, ← Nat.add_assoc, ← eraseLits,
      ih hnodup.2 (mem_erase_of_nodup hnodup.1 hsub),
      Finset.card_erase_add_one (hsub l (.head _))]

/-- `substLits` preserves `vars.toFinset ⊆ eraseLits lits U` when `φ.vars.toFinset ⊆ U`. -/
theorem vars_substLits_subset {lits : List (Literal V)} {φ : CNF V} {U : Finset V}
    (hvars : φ.vars.toFinset ⊆ U) :
    (substLits lits φ).vars.toFinset ⊆ eraseLits lits U := by
  induction lits generalizing φ U with
  | nil => exact hvars
  | cons l _ ih => exact ih ((vars_substLit_subset l φ).trans (Finset.erase_subset_erase l.1 hvars))

/-- `substLits` preserves clause-width bounds. -/
theorem length_le_of_mem_substLits {lits : List (Literal V)} {φ : CNF V} {k : ℕ}
    (hk : ∀ c ∈ φ, c.length ≤ k) :
    ∀ c' ∈ substLits lits φ, c'.length ≤ k := by
  induction lits generalizing φ with
  | nil => exact hk
  | cons l rest ih => exact ih fun _ hc' => length_le_of_mem_substLit hk hc'

private theorem substLit_map_units (l : Literal V) (rest : List (Literal V))
    (hnodup : l.1 ∉ rest.map Prod.fst) :
    substLit l (rest.map fun x => ([x] : Clause V)) = rest.map fun x => ([x] : Clause V) := by
  induction rest with
  | nil => rfl
  | cons l' rs ihr =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnodup
    have hne1 : l ≠ l' := fun h => hnodup.1 (congrArg Prod.fst h)
    have hne2 : l' ≠ Std.Internal.Sat.Literal.negate l :=
      fun h => hnodup.1 (congrArg Prod.fst h).symm
    simpa [substLit, hne1, hne2] using ihr hnodup.2

/-- Conjoining unit clauses `[l]` for `l ∈ lits` with distinct variables in `U` has the same model
count on `U` as `substLits lits φ` on `eraseLits lits U`. -/
theorem modelCountOn_append_units_eq_substLits {lits : List (Literal V)} {φ : CNF V} {U : Finset V}
    (hnodup : (lits.map Prod.fst).Nodup) (hsub : ∀ l ∈ lits, l.1 ∈ U) :
    CNF.modelCountOn (lits.map (fun l => ([l] : Clause V)) ++ φ) U =
      (substLits lits φ).modelCountOn (eraseLits lits U) := by
  induction lits generalizing φ U with
  | nil => rfl
  | cons l rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.map_cons, List.cons_append, modelCountOn_cons_unit_eq_substLit (hsub l (.head _)),
      substLit, List.filterMap_append, ← substLit, ← substLit, substLit_map_units l rest hnodup.1]
    exact ih hnodup.2 (mem_erase_of_nodup hnodup.1 hsub)

/-- Search-tree state for variable-eliminating CNF branching: remaining `unassigned` variables and
residual `formula`. -/
structure ClauseBranchState (V : Type*) where
  /-- Variables not yet fixed along the current branch. -/
  unassigned : Finset V
  /-- Residual CNF formula over `unassigned`. -/
  formula : CNF V

/-- Predicate selecting a non-tautological clause supported in `U` with deduplicated width in
`[1, k]`. -/
@[expose] def isPivotClause (k : ℕ) (U : Finset V) (c : Clause V) : Bool :=
  !isTautClause c && c.all (fun l => decide (l.1 ∈ U)) &&
    decide (1 ≤ c.dedup.length ∧ c.dedup.length ≤ k)

/-- First pivot clause of `s.formula`, if `[] ∉ s.formula`. -/
@[expose] def pivotClause (k : ℕ) (s : ClauseBranchState V) : Option (Clause V) :=
  if [] ∈ s.formula then none else s.formula.find? (isPivotClause k s.unassigned)

private theorem isPivotClause_eq_true {k : ℕ} {U : Finset V} {c : Clause V} :
    isPivotClause k U c = true ↔
      isTautClause c = false ∧ (∀ l ∈ c, l.1 ∈ U) ∧ 1 ≤ c.dedup.length ∧ c.dedup.length ≤ k := by
  simp only [isPivotClause, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, and_assoc]

private theorem pivotClause_spec {k : ℕ} {s : ClauseBranchState V} {c : Clause V}
    (hpiv : pivotClause k s = some c) :
    c ∈ s.formula ∧ c.dedup.length ≤ k ∧
      ∀ lits ∈ clausePrefixLitsList c.dedup,
        (lits.map Prod.fst).Nodup ∧ ∀ l ∈ lits, l.1 ∈ s.unassigned := by
  unfold pivotClause at hpiv
  split_ifs at hpiv
  obtain ⟨htaut, hallU, _, hlenk⟩ := isPivotClause_eq_true.mp (List.find?_some hpiv)
  refine ⟨List.mem_of_find?_eq_some hpiv, hlenk, fun lits hlits => ?_⟩
  have hsub := map_fst_sublist_of_mem_clausePrefixLitsList hlits
  refine ⟨hsub.nodup (nodup_map_fst_dedup_of_not_isTautClause htaut), fun l hl => ?_⟩
  obtain ⟨l', hl', heq⟩ := List.mem_map.mp (hsub.subset (List.mem_map_of_mem hl))
  exact heq ▸ hallU l' (List.mem_dedup.mp hl')

/-- **Disjoint prefix `k`-clause `BranchingTree`** on `ClauseBranchState V`, measured by
`s.unassigned.card` with branching vector `prefixSteps k = [1, 2, …, k]`. -/
@[expose] def clausePrefixTree (k : ℕ) : BranchingTree (ClauseBranchState V) where
  isLeaf s := (pivotClause k s).isNone
  children s :=
    match pivotClause k s with
    | none => []
    | some c =>
      (clausePrefixLitsList c.dedup).map fun lits =>
        { unassigned := eraseLits lits s.unassigned
          formula := substLits lits s.formula }
  measure s := s.unassigned.card
  steps := prefixSteps k
  steps_pos _ hd := prefixSteps_pos hd
  children_steps s hleaf := by
    cases hpiv : pivotClause k s with
    | none => simp [hpiv] at hleaf
    | some c =>
      obtain ⟨_, hlenk, hspec⟩ := pivotClause_spec hpiv
      refine ⟨prefixSteps c.dedup.length, prefixSteps_sublist hlenk, ?_⟩
      rw [← map_length_clausePrefixLitsList c.dedup, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff, List.forall₂_same]
      exact fun lits hlits => (card_eraseLits_add (hspec lits hlits).1 (hspec lits hlits).2).le

private theorem valid_preserved {k : ℕ} {u child : ClauseBranchState V}
    (hchild : child ∈ (clausePrefixTree k).children u)
    (hwid : ∀ c ∈ u.formula, c.length ≤ k)
    (hvars : u.formula.vars.toFinset ⊆ u.unassigned) :
    (∀ c ∈ child.formula, c.length ≤ k) ∧ child.formula.vars.toFinset ⊆ child.unassigned := by
  dsimp only [clausePrefixTree] at hchild
  cases hpiv : pivotClause k u <;> simp only [hpiv, List.not_mem_nil, List.mem_map] at hchild
  obtain ⟨_, _, rfl⟩ := hchild
  exact ⟨length_le_of_mem_substLits hwid, vars_substLits_subset hvars⟩

private theorem reachable_valid {k : ℕ} {s₀ u : ClauseBranchState V}
    (hreach : (clausePrefixTree k).Reachable s₀ u)
    (hwid₀ : ∀ c ∈ s₀.formula, c.length ≤ k)
    (hvars₀ : s₀.formula.vars.toFinset ⊆ s₀.unassigned) :
    (∀ c ∈ u.formula, c.length ≤ k) ∧ u.formula.vars.toFinset ⊆ u.unassigned := by
  induction hreach with
  | refl => exact ⟨hwid₀, hvars₀⟩
  | snoc _ _ hchild ih => exact valid_preserved hchild ih.1 ih.2

private theorem leaf_modelCountOn_eq {k : ℕ} {u : ClauseBranchState V}
    (hleaf : (clausePrefixTree k).isLeaf u = true)
    (hwid : ∀ c ∈ u.formula, c.length ≤ k)
    (hvars : u.formula.vars.toFinset ⊆ u.unassigned) :
    u.formula.modelCountOn u.unassigned =
      if [] ∈ u.formula then 0 else 2 ^ u.unassigned.card := by
  split_ifs with hnil
  · exact modelCountOn_eq_zero_of_nil_mem hnil _
  · dsimp only [clausePrefixTree] at hleaf
    have heval : ∀ σ : V → Bool, u.formula.eval σ = true := fun σ =>
      (CNF.eval_eq_true_iff σ u.formula).mpr fun c hc => eval_eq_true_of_isTautClause (by
        by_contra hnt
        obtain ⟨_, hl⟩ := List.exists_mem_of_ne_nil c fun h => hnil (h ▸ hc)
        exact Bool.false_ne_true (((by simpa [pivotClause, hnil] using hleaf :
            ∀ c ∈ u.formula, isPivotClause k u.unassigned c = false) c hc).symm.trans <|
          isPivotClause_eq_true.mpr ⟨Bool.eq_false_iff.mpr hnt,
            fun l hl => hvars (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)),
            List.length_pos_of_mem (List.mem_dedup.mpr hl),
            c.dedup_sublist.length_le.trans (hwid c hc)⟩)) σ
    simp [modelCountOn, heval]

/-- **Exact model-count conservation across `clausePrefixTree k`.** For `φ` with each raw
clause list of length `≤ k` (counting duplicates) and all variables in `declared`,
`φ.modelCountOn declared` equals the sum of leaf counts
`if [] ∈ l.formula then 0 else 2 ^ l.unassigned.card` over the leaves of `clausePrefixTree k`. -/
theorem modelCountOn_eq_sum_clausePrefixTree_leaves {k : ℕ} {φ : CNF V} {declared : Finset V}
    (hwid : ∀ c ∈ φ, c.length ≤ k) (hvars : φ.vars.toFinset ⊆ declared) :
    φ.modelCountOn declared =
      (((clausePrefixTree k).leaves { unassigned := declared, formula := φ }).map
        fun l => if [] ∈ l.formula then 0 else 2 ^ l.unassigned.card).sum := by
  rw [← (clausePrefixTree k).sum_leaves_eq (s := { unassigned := declared, formula := φ })
    (w := fun u => u.formula.modelCountOn u.unassigned) fun u _ hleaf => by
      dsimp only [clausePrefixTree] at hleaf ⊢
      cases hpiv : pivotClause k u with
      | none => simp [hpiv] at hleaf
      | some c =>
        obtain ⟨hc_mem, _, hspec⟩ := pivotClause_spec hpiv
        rw [(partitionsModels_clausePrefixBranches_of_imp fun σ hφ =>
            eval_dedup_clause c σ ▸ (CNF.eval_eq_true_iff σ u.formula).mp hφ c hc_mem
          ).modelCountOn_eq_sum u.unassigned, clausePrefixBranches, List.map_map, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun lits hlits =>
          modelCountOn_append_units_eq_substLits (hspec lits hlits).1 (hspec lits hlits).2)]
  refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
  obtain ⟨hwid_l, hvars_l⟩ :=
    reachable_valid ((clausePrefixTree k).reachable_of_mem_leaves hl) hwid hvars
  exact leaf_modelCountOn_eq ((clausePrefixTree k).isLeaf_of_mem_leaves hl) hwid_l hvars_l

/-- **Satisfiability equivalence across `clausePrefixTree k`.** For a formula `φ` with
each raw clause list of length `≤ k` (counting duplicates) and all variables in `declared`,
satisfiability is equivalent to some leaf of `clausePrefixTree k` containing no empty clause. -/
theorem satisfiable_iff_exists_clausePrefixTree_leaf {k : ℕ} {φ : CNF V} {declared : Finset V}
    (hwid : ∀ c ∈ φ, c.length ≤ k) (hvars : φ.vars.toFinset ⊆ declared) :
    φ.Satisfiable ↔
      ∃ l ∈ (clausePrefixTree k).leaves { unassigned := declared, formula := φ },
        [] ∉ l.formula := by
  rw [← modelCount_pos_iff,
    ← Nat.mul_pos_iff_of_pos_left (Nat.two_pow_pos (declared.card - φ.numVars)),
    ← modelCountOn_eq_mul_modelCount φ declared hvars,
    modelCountOn_eq_sum_clausePrefixTree_leaves hwid hvars, Nat.pos_iff_ne_zero]
  simp [List.sum_eq_zero_iff]

/-- **Sub-`2 ^ n` `k`-SAT branching-tree leaf bound.** For `k ≥ 1`, `clausePrefixTree k` expands any
state on `n = declared.card` unassigned variables into at most `(2 - (1 / 2) ^ k) ^ n` leaves. -/
theorem leafCount_clausePrefixTree_le {k : ℕ} (hk : 1 ≤ k) (s : ClauseBranchState V) :
    ((clausePrefixTree k).leafCount s : ℝ) ≤ (prefixBranchFactor k) ^ s.unassigned.card :=
  (clausePrefixTree k).leafCount_le_pow (one_lt_prefixBranchFactor hk).le
    (charSum_prefixSteps_le_one hk) s

/-- **Node-count bound for `clausePrefixTree k`.** For `k ≥ 1`, `clausePrefixTree k` visits at most
`(n + 1) * (2 - (1 / 2) ^ k) ^ n` total nodes on `n = s.unassigned.card` variables. -/
theorem nodeCount_clausePrefixTree_le {k : ℕ} (hk : 1 ≤ k) (s : ClauseBranchState V) :
    ((clausePrefixTree k).nodeCount s : ℝ) ≤
      (s.unassigned.card + 1 : ℝ) * (prefixBranchFactor k) ^ s.unassigned.card :=
  (clausePrefixTree k).nodeCount_le_mul_pow (one_lt_prefixBranchFactor hk).le
    (charSum_prefixSteps_le_one hk) s

/-- **Golden-ratio `2`-CNF branching-tree leaf bound.** For `k = 2`, `clausePrefixTree 2` expands
into at most `((1 + √5) / 2) ^ n` leaves (`goldenBranchFactor ^ s.unassigned.card`). -/
theorem leafCount_clausePrefixTree_two_le (s : ClauseBranchState V) :
    ((clausePrefixTree 2).leafCount s : ℝ) ≤ goldenBranchFactor ^ s.unassigned.card :=
  (clausePrefixTree 2).leafCount_le_pow one_lt_goldenBranchFactor.le charSum_fibonacci.le s

end Elimination

end Cslib.Logic.PL.CNF
