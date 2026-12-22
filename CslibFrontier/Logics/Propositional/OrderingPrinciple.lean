/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.FinRange
import CslibFrontier.Foundations.Relation.TopologicalOrder
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Ordering principle formulas (`GT_n` and `EGT_n`)

The **ordering principle** (also called the *graph tautology* `GT_n`,
`Cslib.Logic.PL.CNF.ordering`) encodes the negation of the combinatorial statement that every
finite strict partial order on `n ≥ 1` elements has a minimal element
[Krishnamurthy][Krishnamurthy1985] [Stålmarck][Stalmarck1996]. Its variables are pairs
`(i, j) : Fin n × Fin n`, read as "`i` strictly precedes `j`", and its clauses assert:

* **no minimum** (`Cslib.Logic.PL.CNF.orderingNoMinClause`): for every `j : Fin n`,
  `⋁_{i ≠ j} x_{i, j}` (`j` has a strictly smaller predecessor);
* **asymmetry** (`Cslib.Logic.PL.CNF.orderingAsymClause`): for `i < j`,
  `¬x_{i, j} ∨ ¬x_{j, i}`;
* **transitivity** (`Cslib.Logic.PL.CNF.orderingTransClause`): for pairwise distinct `i, j, k`,
  `¬x_{i, j} ∨ ¬x_{j, k} ∨ x_{i, k}`.

The wide clauses `orderingNoMinClause n j` have width `n - 1`. To study resolution width and
size–width tradeoffs on bounded-width formulas, Bonet and Galesi [BonetGalesi2001] introduced a
`3`-CNF extension of `GT_n`. Following the same chain-of-extension-variables convention as
`Cslib.Logic.PL.CNF.pigeonholeExt`, the **extended ordering principle** `EGT_n`
(`Cslib.Logic.PL.CNF.orderingExt`) replaces each wide no-minimum clause by a chain of clauses of
length at most `3` over variables `OrdExtVar n = (Fin n × Fin n) ⊕ (Fin n × Fin (n + 1))`, where
`inr (j, k)` reads "`j` has a predecessor with index `≥ k`":

* `inr (j, 0)` (`Cslib.Logic.PL.CNF.ordExtStartClause`);
* `¬inr (j, n)` (`Cslib.Logic.PL.CNF.ordExtStopClause`);
* `¬inr (j, k) ∨ inl (k, j) ∨ inr (j, k + 1)` for `k ≠ j`, and
  `¬inr (j, j) ∨ inr (j, j + 1)` for `k = j` (`Cslib.Logic.PL.CNF.ordExtStepClause`);
* asymmetry (`Cslib.Logic.PL.CNF.ordExtAsymClause`) and transitivity
  (`Cslib.Logic.PL.CNF.ordExtTransClause`) on `inl (i, j)`.

Both `ordering n` and `orderingExt n` are unsatisfiable for every `n ≥ 1`
(`Cslib.Logic.PL.CNF.not_satisfiable_ordering`,
`Cslib.Logic.PL.CNF.not_satisfiable_orderingExt`). Every clause of `orderingExt n` has length at
most `3` (`Cslib.Logic.PL.CNF.length_le_three_of_mem_orderingExt`), and `orderingExt n` mentions at
most `2 * n ^ 2` distinct variables (`Cslib.Logic.PL.CNF.card_vars_orderingExt_le`).

## Main definitions

* `Cslib.Logic.PL.CNF.orderingNoMinClause`, `Cslib.Logic.PL.CNF.orderingAsymClause`,
  `Cslib.Logic.PL.CNF.orderingTransClause`, `Cslib.Logic.PL.CNF.ordering`: the wide ordering
  principle `GT_n`.
* `Cslib.Logic.PL.CNF.OrdExtVar`, `Cslib.Logic.PL.CNF.ordExtStartClause`,
  `Cslib.Logic.PL.CNF.ordExtStopClause`, `Cslib.Logic.PL.CNF.ordExtStepClause`,
  `Cslib.Logic.PL.CNF.ordExtAsymClause`, `Cslib.Logic.PL.CNF.ordExtTransClause`,
  `Cslib.Logic.PL.CNF.orderingExt`: the `3`-CNF extended ordering principle `EGT_n`.
* `Cslib.Logic.PL.CNF.ordExtAssign`: truth assignment on `OrdExtVar n` induced by a rank function
  `r : Fin n → ℕ` and predecessor pointer `pred : Fin n → Fin n`.

## Main results

* `Cslib.Logic.PL.CNF.mem_ordering`, `Cslib.Logic.PL.CNF.not_satisfiable_ordering`,
  `Cslib.Logic.PL.CNF.satisfiable_ordering_iff`: membership and unsatisfiability of `GT_n`.
* `Cslib.Logic.PL.CNF.mem_orderingExt`, `Cslib.Logic.PL.CNF.length_le_three_of_mem_orderingExt`,
  `Cslib.Logic.PL.CNF.card_vars_orderingExt_le`, `Cslib.Logic.PL.CNF.not_satisfiable_orderingExt`,
  `Cslib.Logic.PL.CNF.satisfiable_orderingExt_iff`: `3`-CNF structure, variable count, and
  unsatisfiability of `EGT_n`.

## References

* [B. Krishnamurthy, *Short proofs for tricky formulas*][Krishnamurthy1985]
* [G. Stålmarck, *Short resolution proofs for a sequence of tricky formulas*][Stalmarck1996]
* [M. L. Bonet, N. Galesi, *Optimality of size-width tradeoffs for resolution*][BonetGalesi2001]
-/

public section

namespace Cslib.Logic.PL

namespace CNF

open Cslib.ForMathlib.Relation.Acyclic (of_trans_irrefl exists_minimal_mem)

variable {n : ℕ}

/-! ### The wide ordering principle `GT_n` -/

/-- The **no-minimum clause** of element `j`: `j` has a predecessor `i ≠ j`. -/
@[expose] def orderingNoMinClause (n : ℕ) (j : Fin n) : Clause (Fin n × Fin n) :=
  ((List.finRange n).filter (· ≠ j)).map fun i => ((i, j), true)

/-- The **asymmetry clause** of elements `i`, `j`: `i` and `j` do not both precede each other. -/
@[expose] def orderingAsymClause (i j : Fin n) : Clause (Fin n × Fin n) :=
  [((i, j), false), ((j, i), false)]

/-- The **transitivity clause** of elements `i`, `j`, `k`: if `i < j` and `j < k` then
`i < k`. -/
@[expose] def orderingTransClause (i j k : Fin n) : Clause (Fin n × Fin n) :=
  [((i, j), false), ((j, k), false), ((i, k), true)]

/-- The **wide ordering principle** `GT_n`: a strict partial order on `Fin n` with no minimal
element. -/
@[expose] def ordering (n : ℕ) : CNF (Fin n × Fin n) :=
  (List.finRange n).map (orderingNoMinClause n) ++
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => orderingAsymClause i j) ++
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (· ≠ i)).flatMap fun j =>
        ((List.finRange n).filter (fun k => k ≠ i ∧ k ≠ j)).map fun k =>
          orderingTransClause i j k)

/-- The clauses of `GT_n` are its no-minimum, asymmetry, and transitivity clauses. -/
theorem mem_ordering {c : Clause (Fin n × Fin n)} :
    c ∈ ordering n ↔
      (∃ j, c = orderingNoMinClause n j) ∨
      (∃ i j, i < j ∧ c = orderingAsymClause i j) ∨
      (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c = orderingTransClause i j k) := by
  simp only [ordering, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ((⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, j, hji, k, ⟨hki, hkj⟩, rfl⟩)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, hij, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j, k, hji.symm, hkj.symm, hki.symm, rfl⟩)
  · rintro (⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩)
    · exact Or.inl (Or.inl ⟨j, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, j, hij, rfl⟩)
    · exact Or.inr ⟨i, j, hij.symm, k, ⟨hik.symm, hjk.symm⟩, rfl⟩

/-- `orderingNoMinClause n j` evaluates to `true` under `σ` iff some `i ≠ j` satisfies
`σ (i, j) = true`. -/
@[simp] theorem eval_orderingNoMinClause (σ : Fin n × Fin n → Bool) (j : Fin n) :
    (orderingNoMinClause n j).eval σ = true ↔ ∃ i, i ≠ j ∧ σ (i, j) = true := by
  simp [orderingNoMinClause, Clause.eval_eq_true_iff]

/-- `orderingAsymClause i j` evaluates to `true` under `σ` iff at least one of `(i, j)` or
`(j, i)` is `false`. -/
@[simp] theorem eval_orderingAsymClause (σ : Fin n × Fin n → Bool) (i j : Fin n) :
    (orderingAsymClause i j).eval σ = true ↔ σ (i, j) = false ∨ σ (j, i) = false := by
  simp [orderingAsymClause]

/-- `orderingTransClause i j k` evaluates to `true` under `σ` iff `σ (i, j) = true` and
`σ (j, k) = true` imply `σ (i, k) = true`. -/
@[simp] theorem eval_orderingTransClause (σ : Fin n × Fin n → Bool) (i j k : Fin n) :
    (orderingTransClause i j k).eval σ = true ↔
      (σ (i, j) = true → σ (j, k) = true → σ (i, k) = true) := by
  cases h1 : σ (i, j) <;> cases h2 : σ (j, k) <;> cases h3 : σ (i, k) <;>
    simp [orderingTransClause, h1, h2, h3]

/-- **The semantics of `GT_n`**: an assignment satisfies `ordering n` iff it defines an asymmetric,
transitive relation on `Fin n` with no minimal element. -/
theorem eval_ordering_eq_true_iff (σ : Fin n × Fin n → Bool) :
    (ordering n).eval σ = true ↔
      (∀ j, ∃ i, i ≠ j ∧ σ (i, j) = true) ∧
      (∀ i j, i ≠ j → σ (i, j) = true → σ (j, i) = false) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → σ (i, j) = true → σ (j, k) = true → σ (i, k) = true) := by
  rw [eval_eq_true_iff]
  constructor
  · intro h
    refine ⟨fun j => (eval_orderingNoMinClause σ j).1 (h _ (mem_ordering.2 (.inl ⟨j, rfl⟩))),
      fun i j hne hij => ?_, fun i j k hij hjk hik h₁ h₂ => ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := (eval_orderingAsymClause σ i j).1
          (h _ (mem_ordering.2 (.inr (.inl ⟨i, j, hlt, rfl⟩))))
        simp_all
      · have := (eval_orderingAsymClause σ j i).1
          (h _ (mem_ordering.2 (.inr (.inl ⟨j, i, hlt, rfl⟩))))
        simp_all
    · exact (eval_orderingTransClause σ i j k).1
        (h _ (mem_ordering.2 (.inr (.inr ⟨i, j, k, hij, hjk, hik, rfl⟩)))) h₁ h₂
  · rintro ⟨hmin, hasym, htrans⟩ c hc
    rcases mem_ordering.1 hc with ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩
    · exact (eval_orderingNoMinClause σ j).2 (hmin j)
    · rw [eval_orderingAsymClause]
      cases hi : σ (i, j)
      · exact Or.inl rfl
      · exact Or.inr (hasym i j hij.ne hi)
    · exact (eval_orderingTransClause σ i j k).2 (htrans i j k hij hjk hik)

/-- An assignment that is asymmetric and transitive on distinct elements has a minimal element:
some `m` that no other element precedes. -/
theorem exists_forall_ne_not_precedes (hn : 1 ≤ n) (σ : Fin n × Fin n → Bool)
    (hasym : ∀ i j, i ≠ j → σ (i, j) = true → σ (j, i) = false)
    (htrans : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → σ (i, j) = true → σ (j, k) = true →
      σ (i, k) = true) :
    ∃ m, ∀ i, i ≠ m → σ (i, m) = false := by
  let r : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ σ (i, j) = true
  have : Std.Irrefl r := ⟨fun _ h => h.1 rfl⟩
  have : IsTrans (Fin n) r := ⟨fun i j k hij hjk => by
    have hik : i ≠ k := fun h => by
      subst h
      exact Bool.noConfusion (hjk.2.symm.trans (hasym i j hij.1 hij.2))
    exact ⟨hik, htrans i j k hij.1 hjk.1 hik hij.2 hjk.2⟩⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨m, -, hm⟩ := exists_minimal_mem (of_trans_irrefl (r := r)) hne
  exact ⟨m, fun i him => Bool.eq_false_iff.2 fun hi =>
    hm i (Finset.mem_univ i) (.single ⟨him, hi⟩)⟩

/-- **`GT_n` is unsatisfiable for `n ≥ 1`.** -/
theorem not_satisfiable_ordering (hn : 1 ≤ n) : ¬ (ordering n).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hmin, hasym, htrans⟩ := (eval_ordering_eq_true_iff σ).1 hσ
  obtain ⟨m, hm⟩ := exists_forall_ne_not_precedes hn σ hasym htrans
  obtain ⟨i, him, hi⟩ := hmin m
  exact absurd (hm i him) (by simp [hi])

/-- `GT_n` is satisfiable iff `n = 0`. -/
theorem satisfiable_ordering_iff : (ordering n).Satisfiable ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact not_satisfiable_ordering (Nat.one_le_iff_ne_zero.2 hn) h
  · rintro rfl
    exact ⟨fun _ => false, by simp [ordering]⟩

/-! ### The `3`-CNF extended ordering principle `EGT_n` -/

/-- The variables of the `3`-CNF extended ordering principle `EGT_n`: `inl (i, j)` reads "`i`
strictly precedes `j`", and `inr (j, k)` reads "`j` has a predecessor with index `≥ k`". -/
abbrev OrdExtVar (n : ℕ) : Type := (Fin n × Fin n) ⊕ (Fin n × Fin (n + 1))

/-- The **start clause** of element `j`: it has a predecessor with index `≥ 0`. -/
@[expose] def ordExtStartClause (n : ℕ) (j : Fin n) : Clause (OrdExtVar n) :=
  [(.inr (j, 0), true)]

/-- The **stop clause** of element `j`: it does not have a predecessor with index `≥ n`. -/
@[expose] def ordExtStopClause (n : ℕ) (j : Fin n) : Clause (OrdExtVar n) :=
  [(.inr (j, Fin.last n), false)]

/-- The **step clause** of element `j` at index `k`: if `j` has a predecessor `≥ k`, then either
`k` precedes `j` (when `k ≠ j`) or `j` has a predecessor `≥ k + 1`. -/
@[expose] def ordExtStepClause (j k : Fin n) : Clause (OrdExtVar n) :=
  if k = j then
    [(.inr (j, k.castSucc), false), (.inr (j, k.succ), true)]
  else
    [(.inr (j, k.castSucc), false), (.inl (k, j), true), (.inr (j, k.succ), true)]

/-- The **asymmetry clause** of elements `i`, `j` in `EGT_n`. -/
@[expose] def ordExtAsymClause (i j : Fin n) : Clause (OrdExtVar n) :=
  [(.inl (i, j), false), (.inl (j, i), false)]

/-- The **transitivity clause** of elements `i`, `j`, `k` in `EGT_n`. -/
@[expose] def ordExtTransClause (i j k : Fin n) : Clause (OrdExtVar n) :=
  [(.inl (i, j), false), (.inl (j, k), false), (.inl (i, k), true)]

/-- The **`3`-CNF extended ordering principle** `EGT_n`: each wide no-minimum clause of `GT_n` is
replaced by start, step, and stop clauses on extension variables. -/
@[expose] def orderingExt (n : ℕ) : CNF (OrdExtVar n) :=
  (List.finRange n).map (ordExtStartClause n) ++
    (List.finRange n).map (ordExtStopClause n) ++
    ((List.finRange n).flatMap fun j => (List.finRange n).map (ordExtStepClause j)) ++
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => ordExtAsymClause i j) ++
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (· ≠ i)).flatMap fun j =>
        ((List.finRange n).filter (fun k => k ≠ i ∧ k ≠ j)).map fun k =>
          ordExtTransClause i j k)

/-- The truth assignment on `OrdExtVar n` induced by a rank function `r : Fin n → ℕ` and
predecessor pointer `pred : Fin n → Fin n`: `inl (i, j)` is `true` iff `r i < r j`, and
`inr (j, k)` is `true` iff `k ≤ pred j`. -/
@[expose] def ordExtAssign (r : Fin n → ℕ) (pred : Fin n → Fin n) : OrdExtVar n → Bool
  | .inl (i, j) => decide (r i < r j)
  | .inr (j, k) => decide (k.val ≤ (pred j).val)

/-- The clauses of `EGT_n` are its start, stop, step, asymmetry, and transitivity clauses. -/
theorem mem_orderingExt {c : Clause (OrdExtVar n)} :
    c ∈ orderingExt n ↔
      (∃ j, c = ordExtStartClause n j) ∨
      (∃ j, c = ordExtStopClause n j) ∨
      (∃ j k, c = ordExtStepClause j k) ∨
      (∃ i j, i < j ∧ c = ordExtAsymClause i j) ∨
      (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c = ordExtTransClause i j k) := by
  simp only [orderingExt, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, k, rfl⟩) | ⟨i, j, hij, rfl⟩) |
      ⟨i, j, hji, k, ⟨hki, hkj⟩, rfl⟩))
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, k, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, k, hji.symm, hkj.symm, hki.symm, rfl⟩)))
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, k, hij, hjk, hik, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨j, k, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, j, hij, rfl⟩)
    · exact Or.inr ⟨i, j, hij.symm, k, ⟨hik.symm, hjk.symm⟩, rfl⟩

/-- **`EGT_n` is a `3`-CNF**: every clause has at most `3` literals. -/
theorem length_le_three_of_mem_orderingExt {c : Clause (OrdExtVar n)} (hc : c ∈ orderingExt n) :
    c.length ≤ 3 := by
  rcases mem_orderingExt.1 hc with
    ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, k, -, -, -, rfl⟩
  · simp [ordExtStartClause]
  · simp [ordExtStopClause]
  · unfold ordExtStepClause
    split_ifs <;> simp
  · simp [ordExtAsymClause]
  · simp [ordExtTransClause]

/-- No diagonal pair `.inl (i, i)` occurs as a variable in `EGT_n`. -/
private theorem not_mem_vars_orderingExt_diag (i : Fin n) :
    Sum.inl (i, i) ∉ (orderingExt n).vars := by
  intro hmem
  simp only [CNF.vars, List.mem_map, List.mem_flatten] at hmem
  obtain ⟨⟨v, b⟩, ⟨c, hc, hlc⟩, hveq⟩ := hmem
  dsimp only at hveq
  subst hveq
  rcases mem_orderingExt.1 hc with
    ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, rfl⟩ | ⟨a, b', hab, rfl⟩ | ⟨a, b', d, hab, hbd, had, rfl⟩
  · simp [ordExtStartClause] at hlc
  · simp [ordExtStopClause] at hlc
  · unfold ordExtStepClause at hlc
    split_ifs at hlc with hkj
    · simp at hlc
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        reduceCtorEq, false_and, Sum.inl.injEq, false_or, or_false] at hlc
      exact hkj (hlc.1.1.symm.trans hlc.1.2)
  · simp only [ordExtAsymClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      Sum.inl.injEq] at hlc
    rcases hlc with ⟨⟨h₁, h₂⟩, -⟩ | ⟨⟨h₁, h₂⟩, -⟩
    · exact hab.ne (h₁.symm.trans h₂)
    · exact hab.ne (h₂.symm.trans h₁)
  · simp only [ordExtTransClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      Sum.inl.injEq] at hlc
    rcases hlc with ⟨⟨h₁, h₂⟩, -⟩ | ⟨⟨h₁, h₂⟩, -⟩ | ⟨⟨h₁, h₂⟩, -⟩
    · exact hab (h₁.symm.trans h₂)
    · exact hbd (h₁.symm.trans h₂)
    · exact had (h₁.symm.trans h₂)

/-- **`EGT_n` has at most `2 * n ^ 2` variables**: at most `n * (n - 1)` off-diagonal order
variables plus `n * (n + 1)` extension variables. -/
theorem card_vars_orderingExt_le (n : ℕ) : (orderingExt n).vars.toFinset.card ≤ 2 * n ^ 2 := by
  let diag : Finset (OrdExtVar n) := Finset.univ.image fun i : Fin n => Sum.inl (i, i)
  have hsub : (orderingExt n).vars.toFinset ⊆ Finset.univ \ diag := by
    intro v hv
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ v, ?_⟩
    simp only [diag, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, rfl⟩
    exact not_mem_vars_orderingExt_diag i (List.mem_toFinset.1 hv)
  have hdiag : diag.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  have huniv : (Finset.univ : Finset (OrdExtVar n)).card = n * n + n * (n + 1) := by
    simp [OrdExtVar]
  have hpow : n * n + n * (n + 1) = 2 * n ^ 2 + n := by
    simp [sq, Nat.mul_add, Nat.two_mul]
    omega
  finset_card

/-- Following the step chain from `k` to `n` finds a predecessor `i ≥ k` of `j` whenever
`σ (.inr (j, k)) = true` and `σ` satisfies `EGT_n`. -/
private theorem exists_pred_of_ext {σ : OrdExtVar n → Bool}
    (hσ : (orderingExt n).eval σ = true) (j : Fin n) :
    ∀ k : Fin (n + 1), σ (.inr (j, k)) = true → ∃ i : Fin n, i ≠ j ∧ σ (.inl (i, j)) = true := by
  have hclause := (eval_eq_true_iff σ (orderingExt n)).1 hσ
  intro k
  induction hn : n - k.val generalizing k with
  | zero =>
    intro hk
    have hlast : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hlast
    have hstop := hclause _ (mem_orderingExt.2 (.inr (.inl ⟨j, rfl⟩)))
    simp [ordExtStopClause, hk] at hstop
  | succ d ih =>
    intro hk
    have hkn : k.val < n := by omega
    let k' : Fin n := ⟨k.val, hkn⟩
    have hkcast : k'.castSucc = k := Fin.ext rfl
    have hstep := hclause _ (mem_orderingExt.2 (.inr (.inr (.inl ⟨j, k', rfl⟩))))
    unfold ordExtStepClause at hstep
    split_ifs at hstep with hkj
    · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, hkcast, hk,
        Bool.or_eq_true, Bool.false_eq_true, false_or,
        show (true == false) = false from rfl, beq_true] at hstep
      exact ih k'.succ (by simp [k']; omega) hstep
    · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval, hkcast, hk,
        Bool.or_eq_true, Bool.false_eq_true, false_or,
        show (true == false) = false from rfl, beq_true] at hstep
      rcases hstep with hpred | hnext
      · exact ⟨k', hkj, hpred⟩
      · exact ih k'.succ (by simp [k']; omega) hnext

/-- **`EGT_n` is unsatisfiable for `n ≥ 1`.** -/
theorem not_satisfiable_orderingExt (hn : 1 ≤ n) : ¬ (orderingExt n).Satisfiable := by
  rintro ⟨σ, hσ⟩
  apply not_satisfiable_ordering hn
  refine ⟨fun p => σ (.inl p), (eval_ordering_eq_true_iff _).2 ?_⟩
  have hclause := (eval_eq_true_iff σ (orderingExt n)).1 hσ
  refine ⟨fun j => ?_, fun i j hne hij => ?_, fun i j k hij hjk hik h₁ h₂ => ?_⟩
  · have hstart := hclause _ (mem_orderingExt.2 (.inl ⟨j, rfl⟩))
    simp only [ordExtStartClause, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Literal.eval, beq_true] at hstart
    exact exists_pred_of_ext hσ j 0 hstart
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hclause _ (mem_orderingExt.2 (.inr (.inr (.inr (.inl ⟨i, j, hlt, rfl⟩)))))
      simp_all [ordExtAsymClause]
    · have := hclause _ (mem_orderingExt.2 (.inr (.inr (.inr (.inl ⟨j, i, hlt, rfl⟩)))))
      simp_all [ordExtAsymClause]
  · have := hclause _ (mem_orderingExt.2 (.inr (.inr (.inr (.inr ⟨i, j, k, hij, hjk, hik, rfl⟩)))))
    simp_all [ordExtTransClause]

/-- `EGT_n` is satisfiable iff `n = 0`. -/
theorem satisfiable_orderingExt_iff : (orderingExt n).Satisfiable ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    exact not_satisfiable_orderingExt (Nat.one_le_iff_ne_zero.2 hn) h
  · rintro rfl
    exact ⟨fun _ => false, by simp [orderingExt]⟩

end CNF

end Cslib.Logic.PL
