/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# SAT belongs to NP

The existing verifier is polynomial-time on the framed binary encoding of CNF formulas and raw
certificate bits. It looks up each variable's first occurrence, so arbitrary binary variable
labels do not inflate certificates. Repeated variables read the same certificate position.

Together with `Cslib.Complexity.SAT.isVerifier`, this proves membership in `NP`
[Arora and Barak, Section 2.3][AroraBarak09]. Combined with the tableau reduction in
`CslibFrontier/Computability/Complexity/CookLevin/PolyTime.lean`, this gives
`Cslib.Complexity.CookLevin.SAT_npComplete` in
`CslibFrontier/Computability/Complexity/CookLevin/Completeness.lean`.

## Main definitions

* `Cslib.Complexity.cnfDecoder`: the total decoder of formulas, along `encCNF`.
* `Cslib.Complexity.SAT.encOccurrence`: encoding of a literal occurrence for natural-number
  variables.

## Main results

* `Cslib.Complexity.SAT.computableInPolyTime_all`,
  `Cslib.Complexity.SAT.computableInPolyTime_flatMap`,
  `Cslib.Complexity.SAT.computableInPolyTime_cons`: `fun_prop` rules for clause scans, clause-wise
  compilation and clause prepending under `encCNF`.
* `Cslib.Complexity.SAT.computableInPolyTime_assignment'`: compositional `fun_prop` rule for
  `SAT.assignment`.
* `Cslib.Complexity.SAT.computableInPolyTime_verifier`: the verifier is polynomial-time.
* `Cslib.Complexity.SAT.isVerifier_of_eval`: verifier correctness for any assignment-based CNF
  semantics depending only on occurring variables.
* `Cslib.Complexity.SAT.isVerifier_guard`: verifier correctness for syntax-guarded subsets of
  `SAT`.
* `Cslib.Complexity.SAT.computableInPolyTime_distinctVars`,
  `Cslib.Complexity.SAT.computableInPolyTime_numVars`,
  `Cslib.Complexity.SAT.computableInPolyTime_occurrences`: distinct variables, their unary count,
  and literal occurrences for natural-number variables.
* `Cslib.Complexity.SAT.computableInPolyTime_clause_length`,
  `Cslib.Complexity.SAT.computableInPolyTime_length`,
  `Cslib.Complexity.SAT.computableInPolyTime_vars_length`: literal, clause and
  variable-occurrence counts for natural-number variables, in unary (`fun_prop` versions of the
  generic `Cslib.Logic.PL.CNF` lemmas).
* `Cslib.Complexity.computableInPolyTime_all_length_le`: checking that every clause has at most
  `k` literals, the guard of `k`-SAT, is polynomial-time.
* `Cslib.Complexity.all_vars_count_le_iff`,
  `Cslib.Complexity.computableInPolyTime_all_vars_count_le`: checking that every variable occurs at
  most `k` times is polynomial-time and characterizes the global occurrence bound.
* `Cslib.Complexity.SAT.mem_NP`: satisfiability belongs to NP.
* `Cslib.Complexity.UNSAT_mem_coNP`: unsatisfiability belongs to coNP.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Formulas in conjunctive normal form are decoded along their encoding `encCNF`. -/
def cnfDecoder : Decoder encCNF := .list (.list (.pair .nat .bool))

namespace SAT

/-- Listing the variables in order of occurrence is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vars :
    ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
  (CNF.computableInPolyTime_vars encNat)

/-- Listing the distinct variables in order of first occurrence is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_distinctVars :
    ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
  CNF.computableInPolyTime_distinctVars encNat

/-- The number of distinct variables of a formula, in unary, is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_numVars :
    ComputableInPolyTime (CNF.numVars (V := ℕ)) encCNF encUnary :=
  CNF.computableInPolyTime_numVars encNat

/-- Encoding of a literal occurrence: unary clause and position indices with a binary-numbered
literal. -/
abbrev encOccurrence : Occurrence ℕ ↪ List Bool :=
  Cslib.Logic.PL.encOccurrence encNat

/-- Enumerating the literal occurrences of a CNF formula is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_occurrences :
    ComputableInPolyTime (occurrences (V := ℕ)) encCNF (encList encOccurrence) :=
  Cslib.Logic.PL.computableInPolyTime_occurrences encNat

/-- The number of literals of a polynomial-time clause, in unary, is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_clause_length {α : Type} {input : α ↪ List Bool}
    {c : α → Clause ℕ}
    (hc : ComputableInPolyTime c input (encList (encProd encNat encBool))) :
    ComputableInPolyTime (fun a => (c a).length) input encUnary :=
  Clause.computableInPolyTime_length hc

/-- The number of clauses of a polynomial-time formula, in unary, is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_length {α : Type} {input : α ↪ List Bool} {φ : α → CNF ℕ}
    (hφ : ComputableInPolyTime φ input encCNF) :
    ComputableInPolyTime (fun a => (φ a).length) input encUnary :=
  CNF.computableInPolyTime_length (encV := encNat) hφ

/-- The number of variable occurrences of a polynomial-time formula, in unary, is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vars_length {α : Type} {input : α ↪ List Bool}
    {φ : α → CNF ℕ} (hφ : ComputableInPolyTime φ input encCNF) :
    ComputableInPolyTime (fun a => (φ a).vars.length) input encUnary :=
  CNF.computableInPolyTime_vars_length (encV := encNat) hφ

/-- Checking a polynomial-time clause predicate on every clause of a polynomial-time CNF formula
is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_all {α : Type} {input : α ↪ List Bool}
    {φ : α → CNF ℕ} {P : α → Clause ℕ → Bool}
    (hφ : ComputableInPolyTime φ input encCNF)
    (hP : ComputableInPolyTime (fun p : α × Clause ℕ => P p.1 p.2)
      (encProd input (encClause encNat)) encBool) :
    ComputableInPolyTime (fun a => (φ a).all (P a)) input encBool :=
  ComputableInPolyTime.allWithInput hφ hP

/-- Replacing each clause of a polynomial-time CNF formula by a polynomial-time CNF formula and
flattening is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_flatMap {α : Type} {input : α ↪ List Bool}
    {φ : α → CNF ℕ} {f : α → Clause ℕ → CNF ℕ}
    (hφ : ComputableInPolyTime φ input encCNF)
    (hf : ComputableInPolyTime (fun p : α × Clause ℕ => f p.1 p.2)
      (encProd input (encClause encNat)) encCNF) :
    ComputableInPolyTime (fun a => (φ a).flatMap (f a)) input encCNF :=
  ComputableInPolyTime.flatMapWithInput hφ hf

/-- Prepending a polynomial-time clause to a polynomial-time CNF formula is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_cons {α : Type} {input : α ↪ List Bool}
    {c : α → Clause ℕ} {φ : α → CNF ℕ}
    (hc : ComputableInPolyTime c input (encClause encNat))
    (hφ : ComputableInPolyTime φ input encCNF) :
    ComputableInPolyTime (fun a => c a :: φ a) input encCNF :=
  ComputableInPolyTime.cons' hc hφ

/-- Reading the certificate at the first occurrence of a variable is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_assignment :
    ComputableInPolyTime (fun p : (CNF ℕ × List Bool) × ℕ => assignment p.1.1 p.1.2 p.2)
      (encProd (encProd encCNF encBits) encNat) encBool := by
  fun_prop [assignment]

/-- Reading the certificate assignment on polynomial-time formula, certificate, and variable
functions is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_assignment' {α : Type} {input : α ↪ List Bool}
    {φ : α → CNF ℕ} {w : α → List Bool} {v : α → ℕ}
    (hφ : ComputableInPolyTime φ input encCNF)
    (hw : ComputableInPolyTime w input encBits)
    (hv : ComputableInPolyTime v input encNat) :
    ComputableInPolyTime (fun a => assignment (φ a) (w a) (v a)) input encBool :=
  computableInPolyTime_assignment.comp ((hφ.prod hw).prod hv)

/-- Evaluating a literal with the certificate assignment is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_literal :
    ComputableInPolyTime
      (fun p : (CNF ℕ × List Bool) × Literal ℕ => Literal.eval (assignment p.1.1 p.1.2) p.2)
      (encProd (encProd encCNF encBits) (encProd encNat encBool)) encBool :=
  Literal.computableInPolyTime_eval (encV := encNat) (by fun_prop) (by fun_prop)

/-- Evaluating a clause with the certificate assignment is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_clause :
    ComputableInPolyTime
      (fun p : (CNF ℕ × List Bool) × Clause ℕ => Clause.eval (assignment p.1.1 p.1.2) p.2)
      (encProd (encProd encCNF encBits) (encList (encProd encNat encBool))) encBool :=
  Clause.computableInPolyTime_eval (encV := encNat) (by fun_prop) (by fun_prop)

/-- The SAT verifier is polynomial-time, including on certificates of arbitrary length. -/
@[fun_prop]
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encProd encCNF encBits) encBool := by
  fun_prop [verifier]

/-- **First-occurrence verifier for assignment-based CNF semantics.** Any formula semantics
`eval : (ℕ → Bool) → CNF ℕ → Bool` depending only on the occurring variables `φ.vars` is verified
on `{φ | ∃ σ, eval σ φ = true}` by evaluating `eval` under `SAT.assignment`, with certificates of
length `|encCNF φ|`. -/
theorem isVerifier_of_eval {eval : (ℕ → Bool) → CNF ℕ → Bool}
    (hcongr : ∀ {σ τ : ℕ → Bool} {φ : CNF ℕ},
      (∀ v ∈ φ.vars, σ v = τ v) → eval σ φ = eval τ φ) :
    ∀ φ, φ ∈ {ψ : CNF ℕ | ∃ σ, eval σ ψ = true} ↔
      ∃ w : List Bool, w.length = Polynomial.X.eval (encCNF φ).length ∧
        eval (assignment φ w) φ = true :=
  mem_iff_exists_certificate_of_padding (A := {ψ : CNF ℕ | ∃ σ, eval σ ψ = true})
    (V := fun x => eval (assignment x.1 x.2) x.1) (fun _ _ _ h => ⟨_, h⟩) fun φ ⟨τ, hτ⟩ =>
      ⟨φ.vars.map τ, by simpa only [Polynomial.eval_X, List.length_map] using length_vars_le φ,
        fun _ => (hcongr fun _ hv => assignment_vars_map_append φ τ _ hv).trans hτ⟩

/-- Guarding `SAT.verifier` by a Boolean syntax check verifies any CNF language whose membership
is `check φ = true ∧ φ ∈ SAT`. -/
theorem isVerifier_guard {L : Set (CNF ℕ)} {check : CNF ℕ → Bool}
    (hL : ∀ φ, φ ∈ L ↔ check φ = true ∧ φ ∈ SAT) :
    ∀ φ, φ ∈ L ↔ ∃ w : List Bool, w.length = Polynomial.X.eval (encCNF φ).length ∧
      (check φ && verifier (φ, w)) = true :=
  (Set.ext hL : L = {φ | check φ = true ∧ φ ∈ SAT}) ▸
    mem_iff_exists_certificate_guard check isVerifier

/-- Satisfiability is in NP, with certificates of length equal to the encoded formula length. -/
theorem mem_NP : SAT ∈ NP encCNF :=
  Cslib.Complexity.mem_NP.2 ⟨Polynomial.X, verifier, computableInPolyTime_verifier, isVerifier⟩

end SAT

/-- Checking that every clause has at most `k` literals is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_all_length_le (k : ℕ) :
    ComputableInPolyTime (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ k)) encCNF
      encBool := by
  fun_prop

/-- Checking that every occurring variable appears at most `k` times characterizes a global
occurrence bound of `k`. -/
theorem all_vars_count_le_iff (φ : CNF ℕ) (k : ℕ) :
    (φ.vars.all fun v => decide (φ.vars.count v ≤ k)) = true ↔ ∀ v, φ.vars.count v ≤ k := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h v => if hm : v ∈ φ.vars then h v hm else by simp [List.count_eq_zero.mpr hm],
    fun h v _ => h v⟩

/-- Checking that every variable occurs at most `k` times in a polynomial-time CNF formula is
polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_all_vars_count_le {α : Type} {input : α ↪ List Bool}
    {φ : α → CNF ℕ} (k : ℕ) (hφ : ComputableInPolyTime φ input encCNF) :
    ComputableInPolyTime (fun a => (φ a).vars.all fun v => decide ((φ a).vars.count v ≤ k))
      input encBool :=
  (by fun_prop : ComputableInPolyTime
    (fun ψ : CNF ℕ => ψ.vars.all fun v => decide (ψ.vars.count v ≤ k)) encCNF encBool).comp hφ

/-- Unsatisfiability is in coNP. -/
theorem UNSAT_mem_coNP : UNSAT ∈ coNP encCNF := by
  simpa only [mem_coNP, ← compl_SAT, compl_compl] using SAT.mem_NP

end Cslib.Complexity
