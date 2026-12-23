/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine, Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine, Anton Kovsharov, Christian Reitwiessner
-/

-- module: exempt (reduces non-exposed CNF.ofStdSat)
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.SAT
import CslibFrontier.Computability.Complexity.Problems.SAT.Declared
import CslibFrontier.Computability.Complexity.Problems.SAT.Space
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.Data.MvPolynomial.DisjointVars
import CslibFrontier.Logics.Propositional.Algebraic.CNF.Counting
import CslibFrontier.Logics.Propositional.CNF.ExactlyOne
import CslibFrontier.Logics.Propositional.CNF.Gadgets
import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Logics.Propositional.CNF.PolynomialTests
import CslibFrontier.Logics.Propositional.CNF.Simplification
import CslibFrontier.Logics.Propositional.CNF.StdSat
import CslibFrontier.Logics.Propositional.CNF.TwoBoundary
import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
import CslibFrontier.Logics.Propositional.ClauseSet.Basic
import CslibFrontier.Logics.Propositional.DNF
import CslibFrontier.Logics.Propositional.QBF
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# CNF, DNF, QBF, gadget, algebraic counting, and polynomial-test checks

Consolidated behavioral and boundary tests for propositional normal forms, unit propagation,
gadgets, and algebraic SAT counting.
-/

namespace CslibFrontierTests.CNF

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity

/-- `(x₀ ∨ ¬x₁) ∧ x₁`. -/
def φ : CNF ℕ := [[(0, true), (1, false)], [(1, true)]]

/-- `(x₀ ∨ ¬x₁) ∧ x₁`, its verifier, and relabelling invariance. -/
example :
    φ.eval (fun _ => true) = true ∧
    φ.eval (fun v => v == 0) = false ∧
    φ.vars = [0, 1, 1] ∧
    SAT.verifier (φ, [true, true]) = true ∧
    SAT.verifier (φ, [false, false]) = false ∧
    φ ∈ SAT ∧
    ((φ.relabel (· + 7)).Satisfiable ↔ φ.Satisfiable) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨fun _ => true, rfl⟩,
    CNF.satisfiable_relabel (add_left_injective 7) φ⟩

/-- Exactly one of three variables. -/
example :
    (CNF.exactlyOne [0, 1, 2]).eval (fun v => v == 1) = true ∧
    (CNF.exactlyOne [0, 1, 2]).eval (fun v => v != 0) = false ∧
    (CNF.exactlyOne [0, 1, 2]).eval (fun _ => false) = false := by
  decide

/-! ### Clause sets -/

/-- `φ`, its clause set, and `ClauseSet.toCNF` have the same solutions. -/
example :
    φ.toClauseSet.Sat (fun _ => true) ∧
    ¬ φ.toClauseSet.Sat (fun v => v == 0) ∧
    φ.toClauseSet.toCNF.eval (fun _ => true) = true :=
  ⟨(CNF.sat_toClauseSet_iff φ _).2 rfl,
    by rw [CNF.sat_toClauseSet_iff]; decide,
    (ClauseSet.eval_toCNF_eq_true_iff _ _).2 ((CNF.sat_toClauseSet_iff φ _).2 rfl)⟩

/-! ### Parity constraints -/

/-- The parity of `x₀, x₁` is odd under `x₀ ↦ true, x₁ ↦ false`, so the constraint for odd parity
holds and the one for even parity fails. -/
example :
    (CNF.parityOnEq ({0, 1} : Finset ℕ) true).eval (fun v => v == 0) = true ∧
    (CNF.parityOnEq ({0, 1} : Finset ℕ) false).eval (fun v => v == 0) = false :=
  ⟨(CNF.eval_parityOnEq_eq_true_iff _ _ _).2 (by decide), by
    rw [Bool.eq_false_iff, ne_eq, CNF.eval_parityOnEq_eq_true_iff]
    decide⟩

/-! ### Disjunctive normal form -/

/-- `(x₀ ∧ ¬x₁) ∨ x₁`. -/
def δ : DNF ℕ := [[(0, true), (1, false)], [(1, true)]]

/-- Evaluation of `δ` and negation of every literal into a CNF formula for `¬δ`. -/
example :
    δ.eval (fun v => v == 0) = true ∧
    δ.eval (fun _ => false) = false ∧
    CNF.eval (fun _ => false) δ.negate = true :=
  ⟨rfl, rfl, by rw [DNF.eval_negate]; rfl⟩

/-! ### Quantified Boolean formulas -/

/-- `∀ x₀, ∃ x₁, x₀ ↔ x₁` is closed and true; `∃ x₀, x₀ ∧ ¬x₀` is closed and false. -/
def θ : QBF ℕ :=
  .all 0 (.ex 1 (.or (.and (.var 0) (.var 1)) (.and (.not (.var 0)) (.not (.var 1)))))

example :
    θ.Closed ∧
    θ.eval (fun _ => false) = true ∧
    (QBF.ex 0 (.and (.var 0) (.not (.var 0)))).eval (fun _ => true) = false ∧
    θ.eval (fun v => v == 0) = true :=
  ⟨by decide, by decide, by decide,
    (QBF.eval_eq_of_closed (by decide) (fun v => v == 0) (fun _ => false)).trans (by decide)⟩

/-- CSLib logical operator typeclasses (`⊤`, `⊥`, `¬`, `∧`, `∨`, `→`, `↔`, `⋀`) on `QBF`. -/
example :
    (⊤ : QBF ℕ) = .top ∧
    (⊥ : QBF ℕ) = .bot ∧
    (¬θ) = θ.not ∧
    (θ ∧ ⊤) = θ.and .top ∧
    (θ ∨ ⊤) = θ.or .top ∧
    (θ → ⊤) = θ.imp .top ∧
    (θ ↔ ⊤) = θ.iff .top ∧
    QBF.conj [θ, ⊤] = ⋀[θ, ⊤] ∧
    θ = .all 0 (.ex 1 (.var 0 ↔ .var 1)) ∧
    (⋀([⊤, ¬⊥, ⊥ → ⊤] : List (QBF ℕ))).eval (fun _ => false) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, QBF.conj_eq_finiteAnd [θ, ⊤], rfl, rfl⟩

end CslibFrontierTests.CNF

namespace CslibFrontierTests.CNFBasics

open Cslib.Logic.PL Cslib.Complexity

/-! ### `Std.Internal.Sat.CNF` and `Fin n` model-counting controls -/

private def stdFinFormula : Std.Internal.Sat.CNF (Fin 3) :=
  let c0 := Std.Internal.Sat.CNF.Clause.unit (0 : Fin 3) true
  let c1 := (Std.Internal.Sat.CNF.Clause.unit (0 : Fin 3) false).add (1 : Fin 3) true
  ((Std.Internal.Sat.CNF.empty).add c0).add c1

example : CNF.toStdSat (CNF.ofStdSat stdFinFormula) = stdFinFormula :=
  CNF.toStdSat_ofStdSat stdFinFormula

example : (CNF.ofStdSat stdFinFormula).numVars = 2 := by
  decide

example : (CNF.ofStdSat stdFinFormula).modelCountOn Finset.univ = 2 := by
  decide

example : Fintype.card {a : Fin 3 → Bool // stdFinFormula.eval a = true} = 2 := by
  rw [CNF.card_eval_ofStdSat_eq_modelCountOn]
  decide

example : Fintype.card {a : Fin 3 → Bool // stdFinFormula.eval a = true} =
    2 ^ (3 - (CNF.ofStdSat stdFinFormula).numVars) * (CNF.ofStdSat stdFinFormula).modelCount :=
  CNF.card_eval_eq_two_pow_mul_modelCount stdFinFormula

private def stdNatUnsat : Std.Internal.Sat.CNF ℕ :=
  (Std.Internal.Sat.CNF.empty.add (.unit 0 true)).add (.unit 0 false)

example : ¬(CNF.ofStdSat stdNatUnsat.relabelFin).Satisfiable := by
  rw [CNF.satisfiable_ofStdSat_relabelFin_iff, ← CNF.unsat_iff_not_satisfiable_ofStdSat,
    Std.Internal.Sat.CNF.unsat_iff_not_sat]
  intro σ hσ
  have h1 := Std.Internal.Sat.CNF.sat_of_mem hσ (c := .unit 0 true) (by simp [stdNatUnsat])
  have h2 := Std.Internal.Sat.CNF.sat_of_mem hσ (c := .unit 0 false) (by simp [stdNatUnsat])
  simp only [Std.Internal.Sat.CNF.Clause.sat_unit_iff] at h1 h2
  rw [h1] at h2
  exact Bool.noConfusion h2

/-! ### General `CNF.restrict` branching and variable-elimination controls -/

private def branchingFormula : CNF ℕ :=
  [[(0, true), (1, true)], [(2, true)]]

example :
    branchingFormula.modelCountOn (Finset.range 3) =
      (branchingFormula.restrict 0 false).modelCountOn ((Finset.range 3).erase 0) +
        (branchingFormula.restrict 0 true).modelCountOn ((Finset.range 3).erase 0) :=
  CNF.modelCountOn_eq_add_restrict branchingFormula (Finset.range 3) (by decide)

example : (branchingFormula.restrict 0 true).numVars = 1 := by
  decide

example : (branchingFormula.restrict 0 true).occurrences 0 = 0 :=
  CNF.occurrences_restrict_self branchingFormula 0 true

example : branchingFormula.modelCount = 3 := by
  rw [CNF.modelCount_eq_add_restrict_of_mem_vars branchingFormula (v := 0) (by decide)]
  decide

/-! ### Simplification, subsumption, and deduplication bounds -/

private def noisyFormula : CNF ℕ :=
  [[(0, true), (0, true)], [(0, true), (1, false)], [(2, true), (2, false)], [(0, true)]]

example : CNF.Sparsification.countingNormalize noisyFormula = [[(0, true)]] := by
  decide

example : noisyFormula.modelCountOn (Finset.range 3) = 4 := by
  rw [← CNF.Sparsification.modelCountOn_countingNormalize noisyFormula (Finset.range 3)]
  decide

example :
    noisyFormula.modelCount =
      2 ^ (noisyFormula.numVars - (CNF.Sparsification.countingNormalize noisyFormula).numVars) *
        (CNF.Sparsification.countingNormalize noisyFormula).modelCount :=
  CNF.Sparsification.modelCount_countingNormalize noisyFormula

example :
    (CNF.Sparsification.normalize noisyFormula).vars.length ≤ noisyFormula.vars.length ∧
      (CNF.Sparsification.normalize noisyFormula).occurrences 1 ≤ noisyFormula.occurrences 1 :=
  ⟨CNF.Sparsification.vars_length_normalize_le noisyFormula,
   CNF.Sparsification.occurrences_normalize_le noisyFormula 1⟩

/-! ### Unit propagation cascade and conflict controls -/

private def cascadeSat : CNF ℕ :=
  [[(0, true)], [(0, false), (1, false)], [(1, true), (2, true)]]

example : cascadeSat.unitTrail = [(0, true), (1, false), (2, true)] := by
  decide

example : cascadeSat.unitPropagate = [] := by
  decide

example : cascadeSat.modelCountOn (Finset.range 3) = 1 := by
  rw [CNF.modelCountOn_unitPropagate_of_vars_subset cascadeSat (by decide)]
  decide

example : cascadeSat.unitPropagate.findUnit? = none :=
  CNF.findUnit?_unitPropagate cascadeSat

private def cascadeUnsat : CNF ℕ :=
  [[(0, true)], [(0, false), (1, true)], [(0, false), (1, false)]]

example : ¬cascadeUnsat.Satisfiable :=
  CNF.not_satisfiable_of_nil_mem_unitPropagate (by decide)

private def partialDrop : CNF ℕ :=
  [[(0, true)], [(0, true), (1, true)]]

example : partialDrop.modelCount = 2 := by
  rw [CNF.modelCount_unitPropagate partialDrop]
  decide

/-! ### DeclaredCNF round-trip and malformed-word rejection controls -/

private def goodDeclared : DeclaredCNF where
  numVars := 2
  formula := [[(0, true), (1, false)]]

private def outOfRangeDeclared : DeclaredCNF where
  numVars := 1
  formula := [[(1, true)]]

private theorem encDeclaredCNF_ne_malformed :
    ∀ x : DeclaredCNF, encDeclaredCNF x ≠ [true, false] := by
  rintro ⟨n, φ⟩ h
  rw [encDeclaredCNF_apply] at h
  change Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary encCNF (n, φ) = [true, false] at h
  rw [Turing.MultiTapeTM.encProd_apply, Turing.MultiTapeTM.encUnary_apply] at h
  cases n with
  | zero =>
    have hc := congrArg List.head? h
    simp [Cslib.Encoding.delimit] at hc
  | succ k =>
    have htail := congrArg (List.getD · 1 true) h
    simp [Cslib.Encoding.delimit, List.replicate_succ] at htail

example : declaredCNFDecoder.decode (encDeclaredCNF goodDeclared) = goodDeclared :=
  declaredCNFDecoder_decode_enc goodDeclared

example : declaredCNFCode (encDeclaredCNF goodDeclared) = true := by
  rw [declaredCNFCode_encDeclaredCNF]
  decide

example : declaredCNFCode (encDeclaredCNF outOfRangeDeclared) = false := by
  rw [declaredCNFCode_encDeclaredCNF]
  decide

example : ¬∃ x : DeclaredCNF, x.WellFormed ∧ encDeclaredCNF x = [true, false] := by
  rintro ⟨x, _, hx⟩
  exact encDeclaredCNF_ne_malformed x hx

example : declaredCNFCode [true, false] = false := by
  rw [Bool.eq_false_iff, ne_eq, declaredCNFCode_eq_true_iff]
  rintro ⟨x, _, hx⟩
  exact encDeclaredCNF_ne_malformed x hx

example : (DeclaredCNF.ofStdSat stdFinFormula).modelCount = 2 := by
  rw [DeclaredCNF.modelCount_ofStdSat stdFinFormula, CNF.card_eval_ofStdSat_eq_modelCountOn]
  decide

/-! ### Strict `Equiv` transport controls (`equivStdSat`, `restrictModelsEquiv`, `modelsSplitEquiv`)
-/

example (c : Clause ℕ) : Clause.equivStdSat.symm (Clause.equivStdSat c) = c := by
  simp

example (φ : CNF ℕ) : CNF.equivStdSat.symm (CNF.equivStdSat φ) = φ := by
  simp

example
    (σ : {σ : ↥((Finset.range 3).erase 0) → Bool //
      (branchingFormula.restrict 0 true).eval
        (fun u => if h : u ∈ (Finset.range 3).erase 0 then σ ⟨u, h⟩ else false) = true}) :
    (CNF.restrictModelsEquiv branchingFormula (Finset.range 3) (by decide) true σ).val
        ⟨0, by decide⟩ = true ∧
      ((CNF.modelsSplitEquiv branchingFormula (Finset.range 3) (by decide)).symm
        ⟨(CNF.modelsSplitEquiv branchingFormula (Finset.range 3) (by decide) (Sum.inr σ)).val,
         (CNF.modelsSplitEquiv branchingFormula (Finset.range 3) (by decide)
           (Sum.inr σ)).property⟩) =
        Sum.inr σ := by
  refine ⟨by simp, ?_⟩
  have hzero :
      (CNF.modelsSplitEquiv branchingFormula (Finset.range 3) (by decide) (Sum.inr σ)).val
        ⟨0, by decide⟩ = true := by
    simp
  rw [CNF.modelsSplitEquiv_symm_of_eq_true _ _ _ _ hzero]
  congr 1
  ext ⟨u, hu⟩
  simp

example
    (σ : {σ : ↥((Finset.range 3).erase 0) → Bool //
      (branchingFormula.restrict 0 false).eval
        (fun u => if h : u ∈ (Finset.range 3).erase 0 then σ ⟨u, h⟩ else false) = true})
    (h1 : 1 ∈ Finset.range 3) :
    (CNF.restrictModelsEquiv branchingFormula (Finset.range 3) (by decide) false σ).val ⟨1, h1⟩ =
      σ.val ⟨1, by decide⟩ := by
  simp

end CslibFrontierTests.CNFBasics

namespace CslibFrontierTests.CNFGadgets

open Cslib.Logic.PL

private def equalityGadget : CNF (Unit ⊕ Unit) :=
  [[(.inl (), false), (.inr (), true)], [(.inr (), false), (.inl (), true)]]

private def conflict (b : Bool) : CNF (Unit ⊕ Unit) := [[(.inl (), b)]]

-- Shared boundary variables with distinct private variables, repeated sites, individually
-- satisfiable gadgets conflicting on a shared variable, and empty gadget lists.
example (b : Bool) :
    CNF.glue [false, true] (fun _ => equalityGadget) =
      [[(.inl (), false), (.inr (false, ()), true)],
        [(.inr (false, ()), false), (.inl (), true)],
        [(.inl (), false), (.inr (true, ()), true)],
        [(.inr (true, ()), false), (.inl (), true)]] ∧
    (CNF.glue [false, true] (fun _ => equalityGadget)).Satisfiable ∧
    (CNF.glue [false, true] (fun _ => equalityGadget)).vars.length = 8 ∧
    CNF.glue [false, false] (fun _ => equalityGadget) =
      CNF.glue [false] (fun _ => equalityGadget) ++
        CNF.glue [false] (fun _ => equalityGadget) ∧
    (conflict b).Satisfiable ∧
    ¬(CNF.glue [false, true] conflict).Satisfiable ∧
    (CNF.glue ([] : List Empty) (fun _ => equalityGadget)).Satisfiable := by
  refine ⟨rfl, ⟨fun _ => false, by decide⟩, by decide, rfl,
    ⟨fun _ => b, by cases b <;> decide⟩, ?_, ⟨fun _ => false, rfl⟩⟩
  rintro ⟨σ, hσ⟩
  have h := (CNF.eval_glue [false, true] conflict σ).mp hσ
  have hf : σ (.inl ()) = false := by
    simpa [conflict, CNF.eval, Clause.eval, Literal.eval] using h false (by simp)
  have ht : σ (.inl ()) = true := by
    simpa [conflict, CNF.eval, Clause.eval, Literal.eval] using h true (by simp)
  exact Bool.false_ne_true (hf.symm.trans ht)

end CslibFrontierTests.CNFGadgets

namespace CslibFrontierTests.CNFTwoBoundary

open Cslib.Logic.PL Cslib.Logic.PL.TwoBoundary

private def repeatedPositive : Fin 2 → DNF (Fin 1) :=
  fun _ => [[(0, true)]]

example : Fintype.card {σ : Fin 1 ⊕ Fin 1 → Bool //
    (query [] 1 repeatedPositive false).eval σ = true} = 3 := by
  decide +kernel

example : Fintype.card {σ : Fin 1 ⊕ Fin 1 → Bool //
    (query [] 1 repeatedPositive true).eval σ = true} = 2 := by
  decide +kernel

example : Fintype.card {x : Fin 1 → Bool //
    CNF.eval x ([] : CNF (Fin 1)) = true ∧
      ∀ j, DNF.eval x (repeatedPositive j) = true} = 1 := by
  decide +kernel

example : query ([] : CNF (Fin 0)) 0 (fun _ => [[]]) false = [] := by
  decide +kernel

example : query ([] : CNF (Fin 0)) 0 (fun _ => [[]]) true = [[]] := by
  decide +kernel

example : query ([] : CNF (Fin 1)) 0 (fun _ => []) false = [] ∧
    query ([] : CNF (Fin 1)) 0 (fun _ => []) true = [] := by
  decide +kernel

-- The second variable is declared but does not occur. Both settings of it are counted.
private def conditionsWithUnused : Fin 2 → DNF (Fin 2) := fun _ => [[(0, true)]]

example :
    Fintype.card {σ : Fin 2 ⊕ Fin 1 → Bool //
      (query [] 1 conditionsWithUnused false).eval σ = true} -
      Fintype.card {σ : Fin 2 ⊕ Fin 1 → Bool //
        (query [] 1 conditionsWithUnused true).eval σ = true} = 2 := by
  rw [← counting_identity [] conditionsWithUnused]
  decide +kernel

end CslibFrontierTests.CNFTwoBoundary


namespace CslibFrontierTests.CNFPolynomialTests

open Finset Cslib.BitString Cslib.Logic.PL

/-! ### Clause-falsification monomials: empty, tautological, and repeated-literal clauses -/

/-- A tautological clause containing `(0, true)` and `(0, false)` compiles to `∅`, even when
another variable is present. -/
def tautClause : Clause (Fin 2) := [(0, true), (1, true), (0, false)]

/-- Repeated literals in `(x₀ ∨ x₀ ∨ ¬x₁)` collapse to the two monomials `{1}` and `{0, 1}`
(`x₁ + x₀ x₁`), strictly below the uncollapsed `2 ^ 3 = 8` bound. -/
def dupClause : Clause (Fin 2) := [(0, true), (0, true), (1, false)]

example (σ : Fin 2 → Bool) :
    Clause.falsifyMonomials ([] : Clause (Fin 2)) = {∅} ∧
    tautClause.falsifyMonomials = ∅ ∧
    (∑ M ∈ tautClause.falsifyMonomials, monomial (ZMod 2) M σ = 0 ∧
      bitVal (ZMod 2) (!tautClause.eval σ) = 0) ∧
    dupClause.falsifyMonomials = {{1}, {0, 1}} ∧
    (#dupClause.falsifyMonomials = 2 ∧ #dupClause.falsifyMonomials < 2 ^ dupClause.length) ∧
    (∑ M ∈ dupClause.falsifyMonomials, monomial (ZMod 2) M ![false, true] = 1 ∧
      ∑ M ∈ dupClause.falsifyMonomials, monomial (ZMod 2) M ![true, true] = 0) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  have h0 : tautClause.falsifyMonomials = ∅ :=
    Clause.falsifyMonomials_eq_empty_of_tautology (v := 0) (by decide) (by decide)
  rw [← Clause.sum_falsifyMonomials, h0]
  simp

/-! ### Mod-`2` monomial cancellation across clauses in a parity row -/

/-- Two-clause 2-CNF `(x₀ ∨ ¬x₁) ∧ (¬x₁)` on three declared variables (`Fin 3`, with `x₂` unused):
clause `0` has falsification monomials `{{1}, {0, 1}}` and clause `1` has `{{1}}`. -/
def cancelFormula : CNF (Fin 3) :=
  [[(0, true), (1, false)], [(1, false)]]

/-- A test list with repeated clause index `((0, true), (1, true), (0, true))` cancels clause `0`
in `testRow`, leaving weight `1 ≤ 3` and monomial set `{{1}}`. -/
def cancelTestList : Fin 3 → Fin cancelFormula.length × Bool :=
  ![(⟨0, by decide⟩, true), (⟨1, by decide⟩, true), (⟨0, by decide⟩, true)]

example :
    cancelFormula.parityRowMonomials ![true, true] = {{0, 1}} ∧
    (cancelFormula.eval ![false, true, false] = false ∧
      (∀ e, cancelFormula.violations ![false, true, false] e = true) ∧
      ∑ M ∈ cancelFormula.parityRowMonomials ![true, true],
        monomial (ZMod 2) M ![false, true, false] = 0) ∧
    (cancelFormula.parityRowMonomials (![true, false] + ![false, true]) =
      symmDiff (cancelFormula.parityRowMonomials ![true, false])
        (cancelFormula.parityRowMonomials ![false, true]) ∧
      symmDiff (cancelFormula.parityRowMonomials ![true, false])
        (cancelFormula.parityRowMonomials ![false, true]) = {{0, 1}}) ∧
    (weight (testRow cancelTestList) = 1 ∧
      cancelFormula.parityRowMonomials (testRow cancelTestList) = {{1}}) :=
  ⟨by decide, by decide, ⟨CNF.parityRowMonomials_add _ _ _, by decide⟩, by decide⟩

/-! ### Exact `N(A) = #F + D(A)` decomposition and common-zero agreement with `modelCountOn` -/

/-- `cancelFormula` (`(x₀ ∨ ¬x₁) ∧ ¬x₁` on `Fin 3`, with `x₂` free) has `4` satisfying assignments
(`x₁ = false`, any `x₀, x₂`). Under `![true, true]`, `6` assignments pass (`4` satisfying plus `2`
nonsatisfying); adding `![false, true]` eliminates the remaining bad assignments. -/
example :
    (cancelFormula.modelCountOn Finset.univ = 4 ∧
      #{σ : Fin 3 → Bool |
          ∀ r ∈ ([![true, true]] : List (Fin cancelFormula.length → Bool)),
            ∑ M ∈ cancelFormula.parityRowMonomials r, monomial (ZMod 2) M σ = 0} = 6 ∧
      #{σ : Fin 3 → Bool |
          cancelFormula.eval σ = false ∧
            PassesTests cancelFormula.violations [![true, true]] σ} = 2) ∧
    (#{σ : Fin 3 → Bool |
        ∀ r ∈ ([![true, true], ![false, true]] : List (Fin cancelFormula.length → Bool)),
          ∑ M ∈ cancelFormula.parityRowMonomials r, monomial (ZMod 2) M σ = 0} =
      cancelFormula.modelCountOn Finset.univ ∧
      cancelFormula.modelCountOn Finset.univ = 4 ∧
      cancelFormula.modelCount = 2) := by
  decide

/-- Zero-variable (`Fin 0`) boundary: the empty formula has `modelCountOn Finset.univ = 1`, while
the contradictory formula `[[]]` has `0` satisfying assignments and `1` nonsatisfying assignment
accepted by `[]` (eliminated by `[![true]]`). -/
def emptyFin0 : CNF (Fin 0) := []

def unsatFin0 : CNF (Fin 0) := [[]]

example :
    emptyFin0.modelCountOn Finset.univ = 1 ∧
      unsatFin0.modelCountOn Finset.univ = 0 ∧
      #{σ : Fin 0 → Bool |
          ∀ r ∈ ([] : List (Fin unsatFin0.length → Bool)),
            ∑ M ∈ unsatFin0.parityRowMonomials r, monomial (ZMod 2) M σ = 0} =
        unsatFin0.modelCountOn Finset.univ +
          #{σ : Fin 0 → Bool |
              unsatFin0.eval σ = false ∧
                PassesTests unsatFin0.violations [] σ} ∧
      #{σ : Fin 0 → Bool |
          ∀ r ∈ ([![true]] : List (Fin unsatFin0.length → Bool)),
            ∑ M ∈ unsatFin0.parityRowMonomials r, monomial (ZMod 2) M σ = 0} = 0 := by
  decide

/-! ### End-to-end greedy run with `CNF.card_commonZeros_greedy` and `CNF.greedy_system_bounds` -/

/-- Concrete greedy run on `x₀` over `Fin 1`: `CNF.card_commonZeros_greedy` recovers
`unitFormula.modelCountOn Finset.univ = 1`, and `CNF.greedy_system_bounds` certifies `≤ 6`
equations of degree `≤ 1` and sparsity `≤ 2`. -/
def unitFormula : CNF (Fin 1) := [[(0, true)]]

def unitList : Fin 1 → Fin unitFormula.length × Bool := fun _ => (⟨0, by decide⟩, true)

def unitRows (i : ℕ) : List (Fin unitFormula.length → Bool) :=
  List.replicate i (testRow unitList)

theorem numPassing_unitRows (i : ℕ) :
    numPassing unitFormula.violations (unitRows i ++ [testRow unitList]) = 1 := by
  have hacc : ∀ σ : Fin 1 → Bool,
      PassesTests unitFormula.violations (unitRows i ++ [testRow unitList]) σ ↔
        testRow unitList ⬝ᵥ unitFormula.violations σ = false := by
    intro σ
    simp only [PassesTests, unitRows, List.mem_append, List.mem_replicate, List.mem_singleton]
    exact ⟨fun h => h _ (Or.inr rfl), fun h _ hr => hr.elim (fun ⟨_, h'⟩ => h' ▸ h) (· ▸ h)⟩
  simp only [numPassing, hacc]
  decide

example :
    #{σ : Fin 1 → Bool |
        ∀ r ∈ unitRows (3 * Fintype.card (Fin 1)),
          ∑ M ∈ unitFormula.parityRowMonomials r, monomial (ZMod 2) M σ = 0} =
      unitFormula.modelCountOn Finset.univ ∧
    unitFormula.modelCountOn Finset.univ = 1 ∧
    (((unitRows (3 * Fintype.card (Fin 1))).map unitFormula.parityRowMonomials).length ≤
      6 * Fintype.card (Fin 1) ∧
      ∀ eq ∈ (unitRows (3 * Fintype.card (Fin 1))).map unitFormula.parityRowMonomials,
        (∀ M ∈ eq, M ⊆ unitFormula.vars.toFinset ∧ #M ≤ 1) ∧ #eq ≤ max 0 1 * 2 ^ 1) := by
  refine ⟨CNF.card_commonZeros_greedy unitFormula (P := 1) (by decide) le_rfl unitRows
      (fun σ _ h => by
        have hσ : σ = ![false] := by
          funext i
          fin_cases i
          simpa [unitFormula, CNF.eval, Clause.eval, Literal.eval] using h
        subst hσ
        decide)
      (fun _ => unitList) (fun _ => List.replicate_succ' ..)
      (fun i _ => by
        rw [numPassing_unitRows, numPassing_eq]
        exact le_add_of_le_left (by decide)),
    by decide,
    CNF.greedy_system_bounds unitFormula (k := 1) (D₀ := 0) (P := 1) (by decide) unitRows
      (by decide) (by simp [unitRows]) (fun _ => unitList) (fun _ => List.replicate_succ' ..)
      le_rfl⟩

end CslibFrontierTests.CNFPolynomialTests

namespace CslibFrontierTests.BooleanQuotientSAT

section BooleanQuotientTests

open MvPolynomial Cslib.BitString
open Cslib.ForMathlib.MvPolynomial (X_mem_restrictDegree)

/-- Squaring a variable collapses in the Boolean-cube quotient over `ℤ`. -/
example :
    Ideal.Quotient.mk (boolIdeal (Fin 2) ℤ) (X 0 ^ 2 * X 1) =
      Ideal.Quotient.mk (boolIdeal (Fin 2) ℤ) (X 0 * X 1) := by
  apply (boolQuotientAlgEquiv (Fin 2) ℤ).injective
  funext x
  rw [boolQuotientAlgEquiv_mk, boolQuotientAlgEquiv_mk, map_mul, map_pow, map_mul, eval_X,
    eval_X, bitPoint]
  cases x 0 <;> simp [bitVal]

local instance : Fact (1 < 4) := ⟨by decide⟩

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem three_mul_X_mem_restrictDegree :
    (3 * X 0 : MvPolynomial (Fin 1) (ZMod 4)) ∈ restrictDegree (Fin 1) (ZMod 4) 1 := by
  have hsmul : (3 * X 0 : MvPolynomial (Fin 1) (ZMod 4)) = (3 : ZMod 4) • X 0 := by
    rw [Algebra.smul_def, map_ofNat]
  rw [hsmul]
  exact Submodule.smul_mem _ (3 : ZMod 4) (X_mem_restrictDegree le_rfl 0)

/-- Over the non-reduced ring `ZMod 4`, multilinear representatives remain unique modulo
`boolIdeal`: `X 0 ^ 3 + 2 * X 0 ^ 2` reduces uniquely to `3 * X 0` in `restrictDegree`. -/
example :
    (3 * X 0 : MvPolynomial (Fin 1) (ZMod 4)) ∈ restrictDegree (Fin 1) (ZMod 4) 1 ∧
      ((X 0 ^ 3 + 2 * X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 4)) - 3 * X 0) ∈
        boolIdeal (Fin 1) (ZMod 4) ∧
      ∀ q ∈ restrictDegree (Fin 1) (ZMod 4) 1,
        ((X 0 ^ 3 + 2 * X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 4)) - q) ∈
          boolIdeal (Fin 1) (ZMod 4) → q = 3 * X 0 := by
  have hmem := three_mul_X_mem_restrictDegree
  have hsub :
      ((X 0 ^ 3 + 2 * X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 4)) - 3 * X 0) ∈
        boolIdeal (Fin 1) (ZMod 4) := by
    rw [mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, eval_X, bitPoint]
    cases x 0 <;> decide
  refine ⟨hmem, hsub, fun q hq hqsub => ?_⟩
  obtain ⟨r, _, huniq⟩ :=
    existsUnique_mem_restrictDegree_sub_mem_boolIdeal
      (X 0 ^ 3 + 2 * X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 4))
  exact (huniq q ⟨hq, hqsub⟩).trans (huniq _ ⟨hmem, hsub⟩).symm

/-- `boolIdeal` is radical over `ℚ`, `ℤ`, and `ZMod 2`, and is NOT radical over `ZMod 4` where
`(2 * X 0) ^ 2 = 0` lies in the ideal while `2 * X 0` does not vanish at `1`. -/
example :
    (boolIdeal (Fin 2) ℚ).IsRadical ∧
      (boolIdeal (Fin 2) ℤ).IsRadical ∧
      (boolIdeal (Fin 2) (ZMod 2)).IsRadical ∧
      ¬ (boolIdeal (Fin 1) (ZMod 4)).IsRadical := by
  refine ⟨boolIdeal_isRadical, boolIdeal_isRadical, boolIdeal_isRadical, fun hrad => ?_⟩
  have hsq : ((2 * X 0 : MvPolynomial (Fin 1) (ZMod 4)) ^ 2) ∈ boolIdeal (Fin 1) (ZMod 4) := by
    rw [mem_boolIdeal_iff_forall_eval_bitPoint]
    intro x
    simp only [map_pow, map_mul, map_ofNat, eval_X, bitPoint]
    cases x 0 <;> decide
  have hmem := hrad ⟨2, hsq⟩
  have h2 := mem_boolIdeal_iff_forall_eval_bitPoint.1 hmem (fun _ => true)
  simp only [map_mul, map_ofNat, eval_X, bitPoint, bitVal, ↓reduceIte, mul_one] at h2
  exact absurd h2 (by decide)

/-- Dimension of the Boolean-cube quotient and multilinear space over `ℚ`. -/
example :
    Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ boolIdeal (Fin 2) ℚ) = 4 ∧
      Module.finrank ℚ (restrictDegree (Fin 2) ℚ 1) = 4 := by
  rw [finrank_boolQuotient, finrank_restrictDegree_one]
  norm_num

/-- Forward and inverse `restrictDegreeOneLinearEquiv` and `restrictDegreeOneQuotientEquiv`
evaluations and canonical representatives work across the `module` boundary. -/
example (p : restrictDegree (Fin 1) (ZMod 4) 1) (x : Fin 1 → Bool) :
    restrictDegreeOneLinearEquiv (Fin 1) (ZMod 4) p x = eval (bitPoint x) p.val ∧
      ((restrictDegreeOneLinearEquiv (Fin 1) (ZMod 4)).symm (fun y => if y 0 then 3 else 0) :
        MvPolynomial (Fin 1) (ZMod 4)) =
        multilinearExtension (fun y => if y 0 then 3 else 0) ∧
      restrictDegreeOneQuotientEquiv (Fin 1) (ZMod 4) p =
        Ideal.Quotient.mk (boolIdeal (Fin 1) (ZMod 4)) p.val ∧
      ((restrictDegreeOneQuotientEquiv (Fin 1) (ZMod 4)).symm
          (Ideal.Quotient.mk (boolIdeal (Fin 1) (ZMod 4)) (X 0 ^ 3 + 2 * X 0 ^ 2)) :
        MvPolynomial (Fin 1) (ZMod 4)) = 3 * X 0 := by
  refine ⟨restrictDegreeOneLinearEquiv_apply p x,
    coe_restrictDegreeOneLinearEquiv_symm _,
    restrictDegreeOneQuotientEquiv_apply p, ?_⟩
  rw [coe_restrictDegreeOneQuotientEquiv_symm_mk]
  refine eq_of_mem_restrictDegree_of_forall_eval_bitPoint
    (multilinearExtension_mem_restrictDegree _) three_mul_X_mem_restrictDegree fun y => ?_
  rw [eval_multilinearExtension]
  simp only [map_add, map_pow, map_mul, map_ofNat, eval_X, bitPoint]
  cases y 0 <;> decide

end BooleanQuotientTests

section AlgebraicCountingTests

open MvPolynomial Cslib.BitString Cslib.Logic.PL

private def unsatFin1 : CNF (Fin 1) := [[(0, true)], [(0, false)]]

private def sparseFin3 : CNF (Fin 3) := [[(0, true), (1, false)]]

local instance : Fact (1 < 4) := ⟨by decide⟩

/-- An unsatisfiable formula yields `1 ∈ span F ⊔ boolIdeal` over `ℚ`, its satisfaction indicator
lies in `boolIdeal`, and its Boolean-cube sum is `0`. -/
example :
    (1 : MvPolynomial (Fin 1) ℚ) ∈
        Ideal.span {p | p ∈ unsatFin1.toBoolPolys ℚ} ⊔ boolIdeal (Fin 1) ℚ ∧
      unsatFin1.satIndicatorPoly ℚ ∈ boolIdeal (Fin 1) ℚ ∧
      Ideal.Quotient.mk (boolIdeal (Fin 1) ℚ) (unsatFin1.satIndicatorPoly ℚ) = 0 ∧
      (∑ x : Fin 1 → Bool,
        MvPolynomial.eval (bitPoint (R := ℚ) x) (unsatFin1.satIndicatorPoly ℚ)) = 0 := by
  have hunsat : ¬ unsatFin1.Satisfiable := by
    rintro ⟨σ, hσ⟩
    have h0 := (CNF.eval_eq_true_iff σ unsatFin1).1 hσ [(0, true)] (by simp [unsatFin1])
    have h1 := (CNF.eval_eq_true_iff σ unsatFin1).1 hσ [(0, false)] (by simp [unsatFin1])
    cases hσ0 : σ 0 <;> simp [Clause.eval, Literal.eval, hσ0] at h0 h1
  have h1 : (1 : MvPolynomial (Fin 1) ℚ) ∈
      Ideal.span {p | p ∈ unsatFin1.toBoolPolys ℚ} ⊔ boolIdeal (Fin 1) ℚ :=
    CNF.one_mem_span_toBoolPolys_sup_boolIdeal_iff.2 hunsat
  have hind : unsatFin1.satIndicatorPoly ℚ ∈ boolIdeal (Fin 1) ℚ :=
    (CNF.satIndicatorPoly_mem_boolIdeal_iff unsatFin1).2 hunsat
  have hmk : Ideal.Quotient.mk (boolIdeal (Fin 1) ℚ) (unsatFin1.satIndicatorPoly ℚ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 hind
  have hsum :
      (∑ x : Fin 1 → Bool,
        MvPolynomial.eval (bitPoint (R := ℚ) x) (unsatFin1.satIndicatorPoly ℚ)) = 0 := by
    rw [CNF.sum_eval_satIndicatorPoly]
    have hmc : unsatFin1.modelCount = 0 := by
      by_contra hne
      exact hunsat (CNF.modelCount_pos_iff.1 (Nat.pos_of_ne_zero hne))
    simp [hmc]
  exact ⟨h1, hind, hmk, hsum⟩

/-- On a 3-variable CNF whose clauses only touch variables `0` and `1`:
* `distinctVars` enumeration recovers `modelCount = 3`,
* the full `Fin 3 → Bool` cube sum over `ℤ` equals `2 ^ (3 - 2) * 3 = 6`,
* the clause polynomial annihilates `satIndicatorPoly` modulo `boolIdeal`, and
* `satIndicatorPoly` does not lie in `boolIdeal (Fin 3) (ZMod 4)`. -/
example :
    sparseFin3.numVars = 2 ∧
      sparseFin3.modelCount = 3 ∧
      (sparseFin3.satIndicatorPoly ℤ).totalDegree ≤ 2 ∧
      (∑ x : Fin 3 → Bool,
        MvPolynomial.eval (bitPoint (R := ℤ) x) (sparseFin3.satIndicatorPoly ℤ)) = 6 ∧
      [(0, true), (1, false)] ∈ sparseFin3 ∧
      Clause.toBoolPoly ℤ [(0, true), (1, false)] * sparseFin3.satIndicatorPoly ℤ ∈
        boolIdeal (Fin 3) ℤ ∧
      sparseFin3.satIndicatorPoly (ZMod 4) ∉ boolIdeal (Fin 3) (ZMod 4) := by
  have hdistinct : sparseFin3.distinctVars = [0, 1] := by decide
  have hnv : sparseFin3.numVars = 2 := by
    rw [← CNF.length_distinctVars, hdistinct]
    rfl
  have hmc : sparseFin3.modelCount = 3 := by
    have hsum := sparseFin3.sum_range_eval_satIndicatorPoly_distinctVars (R := ℤ)
    rw [hnv, hdistinct] at hsum
    have b0 : sparseFin3.eval (bitsAssignment [0, 1] 0) = true := by decide
    have b1 : sparseFin3.eval (bitsAssignment [0, 1] 1) = true := by decide
    have b2 : sparseFin3.eval (bitsAssignment [0, 1] 2) = false := by decide
    have b3 : sparseFin3.eval (bitsAssignment [0, 1] 3) = true := by decide
    have hev :
        (∑ i ∈ Finset.range (2 ^ 2),
          MvPolynomial.eval (bitPoint (R := ℤ) (bitsAssignment [0, 1] i))
            (sparseFin3.satIndicatorPoly ℤ)) = 3 := by
      rw [show (2 ^ 2 : ℕ) = 4 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      simp only [CNF.eval_satIndicatorPoly, b0, b1, b2, b3, Bool.false_eq_true, ↓reduceIte]
      norm_num
    have heqz : (sparseFin3.modelCount : ℤ) = 3 := hsum.symm.trans hev
    exact_mod_cast heqz
  have hdeg : (sparseFin3.satIndicatorPoly ℤ).totalDegree ≤ 2 :=
    (CNF.totalDegree_satIndicatorPoly_le_mul (w := 2) fun c hc => by
      simp only [sparseFin3, List.mem_singleton] at hc
      subst hc
      decide).trans (by simp [sparseFin3])
  have hfull :
      (∑ x : Fin 3 → Bool,
        MvPolynomial.eval (bitPoint (R := ℤ) x) (sparseFin3.satIndicatorPoly ℤ)) = 6 := by
    rw [CNF.sum_eval_satIndicatorPoly, hnv, hmc]
    norm_num
  have hc : ([(0, true), (1, false)] : Clause (Fin 3)) ∈ sparseFin3 := by simp [sparseFin3]
  have hann := CNF.toBoolPoly_mul_satIndicatorPoly_mem_boolIdeal (R := ℤ) hc
  have hnotmem : sparseFin3.satIndicatorPoly (ZMod 4) ∉ boolIdeal (Fin 3) (ZMod 4) := by
    rw [← CNF.satisfiable_iff_satIndicatorPoly_notMem_boolIdeal]
    exact CNF.modelCount_pos_iff.1 (by omega)
  exact ⟨hnv, hmc, hdeg, hfull, hc, hann, hnotmem⟩

end AlgebraicCountingTests

section PolySpaceSATTests

open Cslib.Logic.PL Cslib.Complexity

private def gapFormula : CNF ℕ := [[(10, true), (3, false)]]

private def uniqueFormula : CNF ℕ := [[(4, true)], [(7, false)]]

private def unsatNatFormula : CNF ℕ := [[(0, true)], [(0, false)]]

/-- Concrete `CNF ℕ` counts via `streamAcceptCount SAT.distinctVerifier φ φ.numVars` and
complexity endpoints `SAT / UNSAT / USAT ∈ PSPACE encCNF` and `#SAT` in polynomial space. -/
example :
    gapFormula.numVars = 2 ∧
      streamAcceptCount SAT.distinctVerifier gapFormula gapFormula.numVars = 3 ∧
      streamAcceptCount SAT.distinctVerifier uniqueFormula uniqueFormula.numVars = 1 ∧
      streamAcceptCount SAT.distinctVerifier ([] : CNF ℕ) (CNF.numVars ([] : CNF ℕ)) = 1 ∧
      streamAcceptCount SAT.distinctVerifier unsatNatFormula unsatNatFormula.numVars = 0 ∧
      gapFormula ∈ SAT ∧
      gapFormula ∉ USAT ∧
      uniqueFormula ∈ USAT ∧
      unsatNatFormula ∈ UNSAT ∧
      SAT ∈ PSPACE encCNF ∧
      UNSAT ∈ PSPACE encCNF ∧
      USAT ∈ PSPACE encCNF ∧
      Turing.MultiTapeTM.ComputableInPolySpace SharpSAT encCNF Turing.MultiTapeTM.encNat := by
  have hg_nv : gapFormula.numVars = 2 := by
    rw [← CNF.length_distinctVars]
    decide
  have hu_nv : uniqueFormula.numVars = 2 := by
    rw [← CNF.length_distinctVars]
    decide
  have huns_nv : unsatNatFormula.numVars = 1 := by
    rw [← CNF.length_distinctVars]
    decide
  have hstream_gap :
      streamAcceptCount SAT.distinctVerifier gapFormula gapFormula.numVars = 3 := by
    rw [hg_nv]
    decide
  have hstream_unique :
      streamAcceptCount SAT.distinctVerifier uniqueFormula uniqueFormula.numVars = 1 := by
    rw [hu_nv]
    decide
  have hstream_empty :
      streamAcceptCount SAT.distinctVerifier ([] : CNF ℕ) (CNF.numVars ([] : CNF ℕ)) = 1 := by
    have hnv0 : CNF.numVars ([] : CNF ℕ) = 0 := by
      rw [← CNF.length_distinctVars]
      rfl
    rw [hnv0]
    decide
  have hstream_unsat :
      streamAcceptCount SAT.distinctVerifier unsatNatFormula unsatNatFormula.numVars = 0 := by
    rw [huns_nv]
    decide
  have hsharp_gap : SharpSAT gapFormula = 3 :=
    (SAT.streamAcceptCount_distinctVerifier_eq gapFormula).symm.trans hstream_gap
  have hsharp_unique : SharpSAT uniqueFormula = 1 :=
    (SAT.streamAcceptCount_distinctVerifier_eq uniqueFormula).symm.trans hstream_unique
  have hsharp_unsat : SharpSAT unsatNatFormula = 0 :=
    (SAT.streamAcceptCount_distinctVerifier_eq unsatNatFormula).symm.trans hstream_unsat
  exact ⟨hg_nv, hstream_gap, hstream_unique, hstream_empty, hstream_unsat,
    SharpSAT.mem_SAT_iff.2 (by omega),
    fun h => by rw [SharpSAT.mem_USAT_iff, hsharp_gap] at h; omega,
    SharpSAT.mem_USAT_iff.2 hsharp_unique,
    fun h => by have := SharpSAT.mem_SAT_iff.1 h; omega,
    SAT.mem_PSPACE_of_enumeration,
    UNSAT.mem_PSPACE_of_enumeration,
    USAT.mem_PSPACE_of_enumeration,
    SharpSAT.computableInPolySpace_numVars⟩

end PolySpaceSATTests

end CslibFrontierTests.BooleanQuotientSAT
