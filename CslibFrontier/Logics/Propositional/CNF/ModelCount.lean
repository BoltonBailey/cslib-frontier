/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.List.SelectDistinct
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting satisfying assignments

`CNF.modelCount φ` is the number of satisfying assignments of a formula `φ` in conjunctive normal
form: the assignments of the variables occurring in `φ` (`CNF.vars`) that satisfy it. Variables
not occurring in `φ` are not counted, so the count does not depend on the type of variables.
Relabelling results are in `CNF.ModelCount.Relabel`. As a function of the formula this is the
counting problem `#SAT` [Valiant][Valiant1979].

The distinct variables of `φ` in order of their first occurrence are listed by `CNF.distinctVars`,
of length `CNF.numVars` (`CNF.length_distinctVars`), and the literal occurrences with their clause
and position indices are listed by `occurrences`. On any list of variables `vs`,
`bitsAssignment vs i` assigns to the variable at position `j` of `vs` the binary digit `j` of `i`,
so satisfiability of a formula whose variables lie in `vs` is a search over `i < 2 ^ |vs|`
(`CNF.satisfiable_iff_exists_bitsAssignment`).

Counts are usually computed through a map `f` from assignments to some finite type: if two
satisfying assignments have the same image exactly when they agree on the variables of `φ`, then
`φ` has as many satisfying assignments as there are images of satisfying assignments
(`CNF.modelCount_eq_card_filter`). A formula has a satisfying assignment exactly when its count
is positive (`CNF.modelCount_pos_iff`), and exactly one when every satisfying assignment agrees
with a given one on the variables of the formula (`CNF.modelCount_eq_one_iff`).

## Main definitions

* `Cslib.Logic.PL.CNF.numVars`: the number of distinct variables of a formula.
* `Cslib.Logic.PL.CNF.distinctVars`: the distinct variables of a formula, in order of first
  occurrence.
* `Cslib.Logic.PL.Occurrence`, `Cslib.Logic.PL.occurrences`: the occurrences of literals in a
  formula.
* `Cslib.Logic.PL.bitsAssignment`: the assignment numbered by `i` on a list of variables.
* `Cslib.Logic.PL.CNF.extendAssignment`: an assignment of the variables of a formula, extended by
  `false` to all variables.
* `Cslib.Logic.PL.CNF.modelCount`: the number of satisfying assignments.

## Main results

* `Cslib.Logic.PL.CNF.mem_distinctVars`, `Cslib.Logic.PL.CNF.nodup_distinctVars`,
  `Cslib.Logic.PL.CNF.distinctVars_toFinset`, `Cslib.Logic.PL.CNF.length_distinctVars`:
  `φ.distinctVars` lists the `φ.numVars` variables of `φ` without repetition.
* `Cslib.Logic.PL.mem_occurrences`, `Cslib.Logic.PL.mk_mem_occurrences_of_mem_zipIdx`,
  `Cslib.Logic.PL.map_occurrences`, `Cslib.Logic.PL.variable_mem_of_mem_occurrences`,
  `Cslib.Logic.PL.exists_occurrence_of_mem_vars`,
  `Cslib.Logic.PL.length_occurrences`, `Cslib.Logic.PL.count_map_clause_occurrences`: the literal
  occurrences of `φ`, their variables and the number in each clause.
* `Cslib.Logic.PL.exists_lt_two_pow_bitsAssignment_eq`,
  `Cslib.Logic.PL.CNF.satisfiable_iff_exists_bitsAssignment`: satisfiability is a search over
  `2 ^ |vs|` numbered assignments.
* `Cslib.Logic.PL.CNF.modelCount_le_two_pow_numVars`: at most `2 ^ φ.numVars` satisfying
  assignments.
* `Cslib.Logic.PL.CNF.modelCount_eq_card_filter`: counting satisfying assignments through a map.
* `Cslib.Logic.PL.CNF.modelCount_pos_iff`, `Cslib.Logic.PL.CNF.modelCount_eq_one_iff`.

## References

* [L. Valiant, *The complexity of computing the permanent*][Valiant1979]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 2.3][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Logic.PL

open Cslib.Complexity

variable {V : Type*}

/-- An occurrence of a literal in a formula: its clause, its position in the clause, and the
literal. -/
@[ext]
structure Occurrence (V : Type*) where
  /-- The index of the clause containing the occurrence. -/
  clause : ℕ
  /-- The position of the occurrence in its clause. -/
  pos : ℕ
  /-- The literal at this position. -/
  lit : Literal V
  deriving DecidableEq, Inhabited, Repr

/-- The occurrences of literals in a formula. -/
def occurrences (φ : CNF V) : List (Occurrence V) :=
  φ.zipIdx.flatMap fun c => c.1.zipIdx.map fun l => ⟨c.2, l.2, l.1⟩

/-- An indexed clause of `φ` and an indexed literal of that clause form an occurrence. -/
theorem mk_mem_occurrences_of_mem_zipIdx {φ : CNF V} {c : Clause V} {i j : ℕ} {l : Literal V}
    (hc : (c, i) ∈ φ.zipIdx) (hl : (l, j) ∈ c.zipIdx) : ⟨i, j, l⟩ ∈ occurrences φ :=
  List.mem_flatMap.mpr ⟨(c, i), hc, List.mem_map.mpr ⟨(l, j), hl, rfl⟩⟩

/-- Membership in `occurrences φ` as valid clause and literal indices. -/
theorem mem_occurrences {φ : CNF V} {o : Occurrence V} :
    o ∈ occurrences φ ↔ ∃ (h₁ : o.clause < φ.length) (h₂ : o.pos < φ[o.clause].length),
      o.lit = φ[o.clause][o.pos] := by
  obtain ⟨i, j, l⟩ := o
  simp only [eq_comm (a := l)]
  simp [occurrences, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]

/-- The variables of the occurrences, in order, are the variables of the formula. -/
theorem map_occurrences (φ : CNF V) : (occurrences φ).map (fun o => o.lit.1) = φ.vars := by
  have h1 (l : Clause V) : (l.zipIdx.map fun x => x.1.1) = l.map Prod.fst :=
    (List.map_map (f := Prod.fst) (g := Prod.fst)).symm.trans (by rw [List.zipIdx_map_fst])
  simp only [occurrences, CNF.vars, List.map_flatten, List.flatMap_def, List.map_map,
    Function.comp_def, h1]
  exact congrArg List.flatten ((List.map_map (f := Prod.fst) (g := List.map Prod.fst)).symm.trans
    (by rw [List.zipIdx_map_fst]))

/-- The variable named by an indexed literal occurrence occurs in the formula. -/
theorem variable_mem_of_mem_occurrences {φ : CNF V} {o : Occurrence V}
    (ho : o ∈ occurrences φ) : o.lit.1 ∈ φ.vars :=
  map_occurrences φ ▸ List.mem_map_of_mem ho

/-- Every variable occurrence of a formula is the variable of one of its literal occurrences. -/
theorem exists_occurrence_of_mem_vars {φ : CNF V} {v : V} (hv : v ∈ φ.vars) :
    ∃ o ∈ occurrences φ, o.lit.1 = v :=
  List.mem_map.mp (map_occurrences φ ▸ hv)

/-- A formula has one occurrence for each occurrence of a variable. -/
theorem length_occurrences (φ : CNF V) : (occurrences φ).length = φ.vars.length := by
  rw [← map_occurrences, List.length_map]

private theorem count_map_clause_flatMap_zipIdx (φ : CNF V) (i : ℕ) : ∀ s,
    (((φ.zipIdx s).flatMap fun c => c.1.zipIdx.map fun l => (⟨c.2, l.2, l.1⟩ : Occurrence V)).map
      Occurrence.clause).count i = if s ≤ i then (φ.getD (i - s) []).length else 0 := by
  induction φ with
  | nil => simp
  | cons c φ ih =>
    intro s
    simp only [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.map_map,
      List.count_append, ih, Function.comp_def, List.map_const', List.count_replicate,
      List.length_zipIdx]
    grind

/-- Clause `i` has one occurrence for each of its literals; an out-of-range clause has none. -/
theorem count_map_clause_occurrences (φ : CNF V) (i : ℕ) :
    ((occurrences φ).map Occurrence.clause).count i = (φ.getD i []).length := by
  simpa [occurrences] using count_map_clause_flatMap_zipIdx φ i 0

variable [DecidableEq V]

/-- The number of distinct variables of a formula. -/
def CNF.numVars (φ : CNF V) : ℕ := φ.vars.toFinset.card

/-- A formula has at most as many distinct variables as occurrences of variables. -/
theorem CNF.numVars_le_length_vars (φ : CNF V) : φ.numVars ≤ φ.vars.length :=
  List.toFinset_card_le _

/-- A formula with `m` clauses of at most `k` literals has at most `k * m` variables. -/
theorem CNF.numVars_le_mul_length {k : ℕ} {φ : CNF V} (h : ∀ c ∈ φ, c.length ≤ k) :
    φ.numVars ≤ k * φ.length :=
  φ.numVars_le_length_vars.trans (CNF.length_vars_le_mul_length h)

/-- The variables of `φ` without repetitions, in the order of their first occurrences. -/
def CNF.distinctVars (φ : CNF V) : List V :=
  selectDistinct φ.vars (List.replicate φ.vars.length true)

/-- The distinct variables of `φ` are the variables of `φ`. -/
theorem CNF.mem_distinctVars {φ : CNF V} {v : V} : v ∈ φ.distinctVars ↔ v ∈ φ.vars :=
  mem_selectDistinct_replicate

/-- `φ.distinctVars` lists each variable once. -/
theorem CNF.nodup_distinctVars (φ : CNF V) : φ.distinctVars.Nodup :=
  nodup_selectDistinct _ _

/-- The finite set of distinct variables of `φ` is the finite set of variables of `φ`. -/
theorem CNF.distinctVars_toFinset (φ : CNF V) : φ.distinctVars.toFinset = φ.vars.toFinset :=
  Finset.ext fun _ => by simp [CNF.mem_distinctVars]

/-- A formula has `numVars` distinct variables. -/
theorem CNF.length_distinctVars (φ : CNF V) : φ.distinctVars.length = φ.numVars :=
  length_selectDistinct_replicate φ.vars

/-- The assignment numbered by `i` on the list of variables `vs`: the variable at position `j` of
`vs` takes the binary digit `j` of `i`. -/
def bitsAssignment (vs : List V) (i : ℕ) (v : V) : Bool := i.testBit (vs.idxOf v)

/-- **Every assignment is numbered.** The assignments of the variables of a duplicate-free list
`vs` are the numbered assignments `bitsAssignment vs i` for `i < 2 ^ |vs|`. -/
theorem exists_lt_two_pow_bitsAssignment_eq {vs : List V} (σ : V → Bool) :
    ∃ i < 2 ^ vs.length, ∀ v ∈ vs, bitsAssignment vs i v = σ v :=
  ⟨(BitVec.ofBoolListLE (vs.map σ)).toNat, (BitVec.isLt _).trans_eq (by simp), fun v hv => by
    simp [bitsAssignment, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE,
      List.getD_eq_getElem?_getD, hv]⟩

/-- **Satisfiability by exhaustive search.** A formula whose variables are all in the list `vs` is
satisfiable exactly when it is satisfied by an assignment numbered by some `i < 2 ^ |vs|`. -/
theorem CNF.satisfiable_iff_exists_bitsAssignment {φ : CNF V} {vs : List V}
    (hφ : ∀ v ∈ φ.vars, v ∈ vs) :
    φ.Satisfiable ↔ ∃ i < 2 ^ vs.length, φ.eval (bitsAssignment vs i) = true :=
  ⟨fun ⟨σ, hσ⟩ => let ⟨i, hi, h⟩ := exists_lt_two_pow_bitsAssignment_eq (vs := vs) σ
    ⟨i, hi, (CNF.eval_congr fun v hv => h v (hφ v hv)).trans hσ⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

/-- The numbered assignment `bitsAssignment vs i` looks up the binary digit of `i` in `i.bits` at
the index of `v` in `vs`, defaulting to `false`. -/
theorem bitsAssignment_eq_getD (vs : List V) (i : ℕ) (v : V) :
    bitsAssignment vs i v = i.bits.getD (vs.idxOf v) false :=
  Nat.testBit_eq_inth _ _

/-- The assignment of all variables extending an assignment `τ` of the variables of `φ` by
`false`. -/
def CNF.extendAssignment (φ : CNF V) (τ : φ.vars.toFinset → Bool) (v : V) : Bool :=
  if h : v ∈ φ.vars.toFinset then τ ⟨v, h⟩ else false

/-- `φ.extendAssignment τ` agrees with `τ` on every variable occurring in `φ`. -/
theorem CNF.extendAssignment_of_mem {φ : CNF V} (τ : φ.vars.toFinset → Bool) {v : V}
    (hv : v ∈ φ.vars) : φ.extendAssignment τ v = τ ⟨v, List.mem_toFinset.2 hv⟩ := by
  simp [CNF.extendAssignment, hv]

/-- **The number of satisfying assignments** of `φ`: the assignments of the variables occurring
in `φ` that satisfy it. -/
def CNF.modelCount (φ : CNF V) : ℕ :=
  (Finset.univ.filter fun τ : φ.vars.toFinset → Bool => φ.eval (φ.extendAssignment τ) = true).card

/-- A formula has at most `2 ^ φ.numVars` satisfying assignments of its occurring variables. -/
theorem CNF.modelCount_le_two_pow_numVars (φ : CNF V) : φ.modelCount ≤ 2 ^ φ.numVars := by
  simpa only [CNF.modelCount, CNF.numVars, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] using Finset.card_filter_le Finset.univ
    fun τ : φ.vars.toFinset → Bool => φ.eval (φ.extendAssignment τ) = true

/-- An assignment of all variables satisfies `φ` exactly when its restriction to the variables of
`φ`, extended by `false`, does. -/
theorem CNF.eval_extendAssignment_restrict (φ : CNF V) (σ : V → Bool) :
    φ.eval (φ.extendAssignment fun v => σ v) = φ.eval σ :=
  CNF.eval_congr fun _ hv => CNF.extendAssignment_of_mem _ hv

attribute [local simp] CNF.extendAssignment_of_mem CNF.eval_extendAssignment_restrict

/-- **Counting satisfying assignments through a map.** Let `f` send assignments to a finite type
so that two satisfying assignments have the same image exactly when they agree on the variables
of `φ`. Then the satisfying assignments of `φ` are as many as the images of satisfying
assignments, described by `P`. -/
theorem CNF.modelCount_eq_card_filter {ι : Type*} [Fintype ι] {φ : CNF V}
    (f : (V → Bool) → ι) (P : ι → Prop) [DecidablePred P]
    (hf : ∀ σ τ, φ.eval σ = true → φ.eval τ = true → (f σ = f τ ↔ ∀ v ∈ φ.vars, σ v = τ v))
    (hP : ∀ i, P i ↔ ∃ σ, φ.eval σ = true ∧ f σ = i) :
    φ.modelCount = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun τ _ => f (φ.extendAssignment τ)) (by grind)
    (fun τ₁ h₁ τ₂ h₂ h => funext fun ⟨v, hv⟩ => ?_) fun i hi => ?_
  · have hv' := List.mem_toFinset.1 hv
    simpa [hv'] using (hf _ _ (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2).1 h v hv'
  · obtain ⟨σ, hσ, rfl⟩ := (hP i).1 (Finset.mem_filter.1 hi).2
    exact ⟨fun v => σ v, by simp [hσ], (hf _ _ (by simp [hσ]) hσ).2 fun _ hv => by simp [hv]⟩

/-- A formula has a satisfying assignment exactly when its count is positive. -/
theorem CNF.modelCount_pos_iff {φ : CNF V} : 0 < φ.modelCount ↔ φ.Satisfiable := by
  rw [CNF.modelCount, Finset.card_pos, Finset.filter_nonempty_iff]
  exact ⟨fun ⟨_, _, h⟩ => ⟨_, h⟩, fun ⟨σ, hσ⟩ => ⟨fun v => σ v, Finset.mem_univ _, by simp [hσ]⟩⟩

/-- A formula has exactly one satisfying assignment when some assignment satisfies it and every
satisfying assignment agrees with it on the variables of the formula. -/
theorem CNF.modelCount_eq_one_iff {φ : CNF V} :
    φ.modelCount = 1 ↔ ∃ σ : V → Bool, φ.eval σ = true ∧
      ∀ τ : V → Bool, φ.eval τ = true → ∀ v ∈ φ.vars, τ v = σ v := by
  rw [CNF.modelCount, Finset.card_eq_one]
  simp only [Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨τ₀, hτ₀, h⟩ => ⟨_, hτ₀, fun τ hτ v hv => ?_⟩,
    fun ⟨σ, hσ, h⟩ => ⟨fun v => σ v, by simp [hσ], fun τ hτ => funext fun ⟨v, hv⟩ => ?_⟩⟩
  · simpa [hv] using congrFun (h (fun v => τ v) (by simp [hτ])) ⟨v, List.mem_toFinset.2 hv⟩
  · simpa [List.mem_toFinset.1 hv] using h _ hτ v (List.mem_toFinset.1 hv)

end Cslib.Logic.PL
