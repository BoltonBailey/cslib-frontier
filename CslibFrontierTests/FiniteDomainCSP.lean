/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CSP.ToBoolean
import CslibFrontier.Computability.Complexity.FineGrained.CountingFiniteCSP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import CslibFrontier.Computability.Complexity.Problems.CSP.Basic
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.EqualityContraction
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.InvPol
import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction

/-!
# Finite-domain CSP and exact-arity CSP tests

Consolidated unit tests for finite-domain CSP compilation, model counting, and exact-arity
reductions.
-/

set_option linter.privateModule false

/-! ## Finite-domain CSP unit tests -/
namespace Section_FiniteCSP
open Cslib.Logic.PL
open Cslib.BitString
open Cslib.Complexity
open Turing.MultiTapeTM
open SubexponentialSAT

namespace CslibFrontierTests.FiniteCSP

private def requiresTrue : CSP Unit ℕ := [⟨(), [0]⟩]

private def trueSem (_ : Unit) (xs : List Bool) : Bool := xs == [true]

example : requiresTrue.modelCountOn trueSem ∅ (fun _ => false) = 0 := by decide
example : requiresTrue.modelCountOn trueSem ∅ (fun _ => true) = 1 := by decide
example : requiresTrue.modelCountOn trueSem {0} (fun _ => false) =
    requiresTrue.modelCountOn trueSem {0} (fun _ => true) :=
  CSP.modelCountOn_eq_of_coverage _ _ (by decide) _ _

-- Bit width computation
example : CSP.bitWidth 1 = 1 := by decide
example : CSP.bitWidth 2 = 1 := by decide
example : CSP.bitWidth 3 = 2 := by decide
example : CSP.bitWidth 4 = 2 := by decide
example : CSP.bitWidth 5 = 3 := by decide
example : CSP.bitWidth 8 = 3 := by decide

-- Binary encoding round-trips
example : lowBits 2 0 = [false, false] := by decide
example : lowBits 2 1 = [true, false] := by decide
example : lowBits 2 2 = [false, true] := by decide
example : lowBits 2 3 = [true, true] := by decide
example : lsbValue [true, false] = 1 := by decide
example : lsbValue [false, true] = 2 := by decide
example : lsbValue (lowBits 3 5) = 5 := by decide

/-- Disequality semantics over `Fin q`. -/
def semNeq (q : ℕ) : Unit → List (Fin q) → Bool
  | (), [c1, c2] => c1 != c2
  | (), _ => false

/-- Triangle graph K₃ 3-coloring CSP instance. -/
def triangleCSP : CSP Unit ℕ :=
  [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [0, 2]⟩]

/-- Path graph P₃ 3-coloring CSP instance. -/
def pathCSP : CSP Unit ℕ :=
  [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩]

-- Model counts directly on finite-domain CSP
example : triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) = 6 := by decide
example : pathCSP.modelCountOn (semNeq 3) (Finset.range 3) = 12 := by decide
example : triangleCSP.modelCountOn (semNeq 2) (Finset.range 3) = 0 := by decide

-- Model counts on compiled Boolean CSP
example :
    (triangleCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3))
      (Finset.range 6) = 6 := by
  decide

example :
    (pathCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3)) (Finset.range 6) = 12 := by
  decide

example :
    (triangleCSP.toBoolean 2 3).modelCountOn (CSP.semBoolean 2 (semNeq 2))
      (Finset.range 3) = 0 := by
  decide

-- Model count equivalence theorem application
example :
    (triangleCSP.toBoolean 3 3).modelCountOn (CSP.semBoolean 3 (semNeq 3)) (Finset.range 6) =
    triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) :=
  CSP.modelCountOn_toBoolean 3 3 (semNeq 3) triangleCSP (by decide)

-- Width and variable bounds
example : (triangleCSP.toBoolean 3 3).all (fun c => c.scope.length ≤ 4) = true := by decide
example : (triangleCSP.toBoolean 3 3).vars.all (fun v => decide (v < 6)) = true := by decide
example : CSP.validDeclaredCSP 4 6 (triangleCSP.toBoolean 3 3) = true := by decide

-- Satisfiability and unsatisfiability checks
example : 0 < triangleCSP.modelCountOn (semNeq 3) (Finset.range 3) := by decide
example : triangleCSP.modelCountOn (semNeq 2) (Finset.range 3) = 0 := by decide

-- Satisfiability equivalence and variable count bound on compiled Boolean CSP
example :
    (triangleCSP.toBoolean 3 3).Satisfiable (CSP.semBoolean 3 (semNeq 3)) ↔
    triangleCSP.Satisfiable (semNeq 3) :=
  CSP.satisfiable_toBoolean 3 3 (semNeq 3) triangleCSP (by decide)

example : (triangleCSP.toBoolean 3 3).numVars ≤ 3 * CSP.bitWidth 3 :=
  CSP.numVars_toBoolean_le (by decide)

-- Polynomial-time compilation and compiled encoding length bound
example :
    ComputableInPolyTime (fun x : DeclaredCSP Unit => x.formula.toBoolean 3 x.numVars)
      (encDeclaredCSP encUnit)
      (encCSP (encSilentOption encUnit) encNat) :=
  CSP.computableInPolyTime_toBoolean encUnit 3

example :
    ComputableInPolyTime
      (fun x : DeclaredCSP Unit =>
        { numVars := x.numVars * CSP.bitWidth 3
          formula := x.formula.toBoolean 3 x.numVars : DeclaredCSP (Option Unit) })
      (encDeclaredCSP encUnit)
      (encDeclaredCSP (encSilentOption encUnit)) :=
  CSP.computableInPolyTime_toBooleanDeclared encUnit 3

example :
    PolyBounded
      (fun x : DeclaredCSP Unit => (encDeclaredCSP encUnit x).length)
      (fun x : DeclaredCSP Unit =>
        (encDeclaredCSP (encSilentOption encUnit)
          { numVars := x.numVars * CSP.bitWidth 3
            formula := x.formula.toBoolean 3 x.numVars }).length) :=
  CSP.polyBounded_length_toBooleanDeclared encUnit 3

-- Native declared-variable exact counting on `Fin 3` (graph 3-coloring)
example :
    ∃ (count : DeclaredCSP Unit → ℕ) (T S : DeclaredCSP Unit → ℕ) (A c e a b_space : ℕ),
      ComputableInOWithOutput count (encDeclaredCSP encUnit) encNat T S ∧
      (∀ x, count x = if CSP.validDeclaredCSP 2 x.numVars x.formula then
        x.formula.modelCountOn (semNeq 3) (Finset.range x.numVars) else 0) ∧
      (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale x.numVars) *
        (((encDeclaredCSP encUnit x).length : ℝ) + 1) ^ e) + c) ∧
      (∀ x, S x ≤ a * ((encDeclaredCSP encUnit x).length + 1) ^ b_space) :=
  CSP.exists_declaredCounter_finiteDomain encUnit 3 2 (semNeq 3)

-- Native occurring-variable exact counting on `Fin 3`
example :
    ∃ (count : CSP Unit ℕ → ℕ) (T S : CSP Unit ℕ → ℕ) (A c e a b_space : ℕ),
      ComputableInOWithOutput count (encCSP encUnit encNat) encNat T S ∧
      (∀ F : CSP Unit ℕ, (∀ c ∈ F, c.scope.length ≤ 2) → count F = F.modelCount (semNeq 3)) ∧
      (∀ F : CSP Unit ℕ, (T F : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) * interpolationScale F.numVars) *
        (((encCSP encUnit encNat F).length : ℝ) + 1) ^ e) + c) ∧
      (∀ F : CSP Unit ℕ, S F ≤ a * ((encCSP encUnit encNat F).length + 1) ^ b_space) :=
  CSP.exists_modelCounter_finiteDomain encUnit encNat 3 2 (semNeq 3)

-- Subexponential-time decision for bounded-arity CSP on `Fin 3`
example : DecidableInSubexpTime (CSP.KCSP 2 (semNeq 3)) (encCSP encUnit encNat) CSP.numVars :=
  CSP.decidableInSubexpTime_finiteDomainKCSP encUnit encNat 3 2 (semNeq 3)

end CslibFrontierTests.FiniteCSP
end Section_FiniteCSP

/-! ## Finite-domain exact-arity CSP unit tests -/
namespace Section_FiniteDomainCSP
namespace CslibFrontierTests.FiniteDomainCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.FinCSP Turing.MultiTapeTM

/-- Binary disequality (`K₃`) constraint language on `Fin 3`. -/
private def neqArity : Unit → ℕ := fun _ ↦ 2

private def neqSem : Unit → List (Fin 3) → Bool
  | (), [a, b] => a != b
  | (), _ => false

/-- Binary equality constraint language on `Fin 3`. -/
private def eqSem : Unit → List (Fin 3) → Bool
  | (), [a, b] => a == b
  | (), _ => false

-- Shared definition check: `ExactCSPSAT Bool` agrees definitionally with `CSPSAT`.
example {Rel : Type} (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) :
    ExactCSPSAT Bool arity sem = CSPSAT arity sem :=
  rfl

-- 3-coloring of `K₃` is satisfiable; a self-loop or malformed scope is rejected.
example : [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [0, 2]⟩] ∈ ExactCSPSAT (Fin 3) neqArity neqSem := by
  refine ⟨by decide, fun v ↦ ⟨v % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  decide

example : [⟨(), [7, 7]⟩] ∉ ExactCSPSAT (Fin 3) neqArity neqSem := by
  rintro ⟨_, σ, hσ⟩
  simp [CSP.eval, Constraint.eval, neqSem] at hσ

example : [⟨(), [0]⟩] ∉ ExactCSPSAT (Fin 3) neqArity (fun _ _ ↦ true) := by
  rintro ⟨hwf, _⟩
  have h := hwf ⟨(), [0]⟩ (by simp)
  norm_num [neqArity] at h

-- Empty domain: even the empty conjunction has no assignment `ℕ → Empty`.
example : ([] : CSP Unit ℕ) ∉ ExactCSPSAT Empty neqArity (fun _ _ ↦ true) := by
  rintro ⟨_, σ, _⟩
  exact (σ 0).elim

-- Connected-component equality contraction: undirected symmetry, transitive chains, isolated
-- vertices, and out-of-range endpoints ignored.
example : eqRepTable 4 [(0, 2), (2, 1)] = [0, 0, 0, 3] := by decide
example : eqRepTable 3 [(0, 5), (5, 2)] = [0, 1, 2] := by decide

-- Finite-domain Inv–Pol: the diagonal equality relation on `Fin 3` is preserved by all operations.
example : Nonempty (PPDefEq neqArity neqSem
    ({a : Fin 2 → Fin 3 | a 0 = a 1} : Set (Fin 2 → Fin 3))) := by
  refine exists_ppDefEq_of_polymorphisms neqArity neqSem _ ⟨fun _ ↦ 0, rfl⟩ ?_
  intro k _ f _ a ha
  exact congrArg f (funext fun j ↦ ha j)

-- Core witness: `K₃` disequality on `Fin 3` is a core.
private theorem isCore_neq : IsCore neqArity neqSem := by
  intro e he
  have hinj : Function.Injective e := by
    intro x y hxy
    by_contra hne
    have hmem : (fun i : Fin (neqArity ()) ↦ if i.val = 0 then x else y) ∈
        CSP.relation neqArity neqSem () := by
      rw [CSP.mem_relation_iff]
      simp [neqArity, neqSem, List.ofFn_succ, hne]
    have hres := CSP.mem_relation_iff.mp (he () (fun _ i ↦ if i.val = 0 then x else y)
      (fun _ ↦ hmem))
    simp [neqArity, neqSem, List.ofFn_succ, hxy] at hres
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

-- Non-core witness: binary equality on `Fin 3` admits a constant (non-bijective) endomorphism.
example : ¬ IsCore neqArity eqSem := by
  intro hcore
  have hconst : CSP.HasPolymorphism neqArity eqSem (fun _ : Fin 1 → Fin 3 ↦ (0 : Fin 3)) := by
    intro r _ _
    cases r
    rw [CSP.mem_relation_iff]
    simp [neqArity, eqSem, List.ofFn_succ]
  have hbij := hcore (fun _ ↦ 0) hconst
  have h01 : (0 : Fin 3) = 1 := hbij.1 rfl
  exact absurd h01 (by decide)

-- Empty-relation source language for exercising `polyTimeReducible_of_polymorphisms_all_arities`:
-- `false` is the empty unary relation; `true` is binary disequality on `Fin 3`.
private def emptyAndNeqArity : Bool → ℕ
  | false => 1
  | true => 2

private def emptyAndNeqSem : Bool → List (Fin 3) → Bool
  | false, _ => false
  | true, [a, b] => a != b
  | true, _ => false

example : CSP.relation emptyAndNeqArity emptyAndNeqSem false = ∅ := by
  ext a
  simp [emptyAndNeqSem]

-- `polyTimeReducible_of_polymorphisms_all_arities` reduces `emptyAndNeq` (containing an empty
-- source relation) to `neq` because `neq` has no nullary polymorphism.
example (encUnit : Unit ↪ List Bool) :
    PolyTimeReducible (encCSP encBool encNat) (encCSP encUnit encNat)
      (ExactCSPSAT (Fin 3) emptyAndNeqArity emptyAndNeqSem)
      (ExactCSPSAT (Fin 3) neqArity neqSem) := by
  refine polyTimeReducible_of_polymorphisms_all_arities encBool encUnit
    emptyAndNeqArity emptyAndNeqSem neqArity neqSem ?_
  intro k f hf r
  cases r with
  | true => exact hf ()
  | false =>
    cases k with
    | zero =>
      exfalso
      let mat : Fin 0 → Fin (neqArity ()) → Fin 3 := fun j ↦ j.elim0
      have hbad := hf () mat (fun j ↦ j.elim0)
      rw [CSP.mem_relation_iff] at hbad
      have hconst : (fun i : Fin (neqArity ()) ↦ f (fun j ↦ mat j i)) = fun _ ↦ f Fin.elim0 :=
        funext fun _ ↦ congrArg f (funext fun j ↦ j.elim0)
      rw [hconst] at hbad
      simp [neqArity, neqSem, List.ofFn_succ] at hbad
    | succ k' =>
      intro a ha
      have h0 := CSP.mem_relation_iff.mp (ha 0)
      simp [emptyAndNeqSem] at h0

-- Contrast on the nullary boundary: every positive-arity polymorphism of `eqSem` vacuously
-- preserves the empty relation, whereas the nullary constant `0` preserves `eqSem` but not `∅`.
example : ¬ (∀ (k : ℕ) (f : (Fin k → Fin 3) → Fin 3),
    CSP.HasPolymorphism neqArity eqSem f →
    CSP.HasPolymorphism emptyAndNeqArity emptyAndNeqSem f) := by
  intro hall
  have hconst : CSP.HasPolymorphism neqArity eqSem (fun _ : Fin 0 → Fin 3 ↦ (0 : Fin 3)) := by
    intro r _ _
    cases r
    rw [CSP.mem_relation_iff]
    simp [neqArity, eqSem, List.ofFn_succ]
  have hbad := hall 0 (fun _ ↦ 0) hconst false (fun j ↦ j.elim0) (fun j ↦ j.elim0)
  rw [CSP.mem_relation_iff] at hbad
  simp [emptyAndNeqSem] at hbad

-- Core-with-constants reduction on `K₃` (`Fin 3`).
example (encUnit : Unit ↪ List Bool) (encFin3 : Fin 3 ↪ List Bool) :
    PolyTimeReducible (encCSP (encSum encUnit encFin3) encNat) (encCSP encUnit encNat)
      (ExactCSPSAT (Fin 3) (arityWithConsts neqArity) (semWithConsts neqSem))
      (ExactCSPSAT (Fin 3) neqArity neqSem) :=
  polyTimeReducible_core_with_constants encUnit encFin3 neqArity neqSem isCore_neq

end CslibFrontierTests.FiniteDomainCSP
end Section_FiniteDomainCSP
