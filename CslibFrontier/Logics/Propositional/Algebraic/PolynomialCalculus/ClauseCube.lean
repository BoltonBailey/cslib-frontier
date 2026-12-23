/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.StandardMonomials
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BooleanQuotient

/-!
# Clause functions on the cube

Small facts about the functions on the Boolean cube defined by clause polynomials, used by the
degree lower bounds from boundary expansion (`GraphFunctionalPigeonhole.lean`,
`GraphOrderingDegree.lean`, `GraphPigeonholeDegree.lean`):

* `Cslib.Logic.PL.PC.evalCubeHom_toBoolPoly_apply`: the function of a clause is `0` where the clause
  holds and `1` where it fails.
* `Cslib.Logic.PL.PC.cubeDerivable_le_cubeDerivableModulo`: derivability on the cube from some
  axioms implies derivability modulo any ideal from more.
* `Cslib.Logic.PL.PC.restrictOn_evalCubeHom_toBoolPoly_eq_zero` and
  `Cslib.Logic.PL.PC.restrictOn_evalCubeHom_toBoolPoly_eq_self`: restricting some variables
  (`restrictOn`) sends the function of a clause to `0` when the clause holds under every
  assignment that agrees with the restriction, and leaves it unchanged when the clause has the
  same value under every such assignment. These are the two cases a respectful assignment needs
  for the background clauses of a clustered representation
  (`Cslib.Logic.PL.PC.ClusteredAxioms.IsRespectful`).
-/

public section

namespace Cslib.Logic.PL.PC

open Cslib.BitString Cslib.Logic.PL.Algebraic

variable {𝕜 : Type*} [CommRing 𝕜]

/-- The function of a clause on the cube is `0` where the clause holds and `1` where it fails. -/
theorem evalCubeHom_toBoolPoly_apply {V : Type*} (c : Clause V) (x : V → Bool) :
    evalCubeHom V 𝕜 (c.toBoolPoly 𝕜) x = if c.eval x then 0 else 1 := by
  simp [Clause.eval_toBoolPoly]

/-- A restriction under which a clause holds for every assignment sends its function to `0`. -/
theorem restrictOn_evalCubeHom_toBoolPoly_eq_zero {V : Type*} [DecidableEq V] {D : Finset V}
    {b : V → Bool} {c : Clause V} (h : ∀ x, c.eval (D.piecewise b x) = true) :
    restrictOn 𝕜 D b (evalCubeHom V 𝕜 (c.toBoolPoly 𝕜)) = 0 := by
  funext x
  simp [restrictOn_apply, Clause.eval_toBoolPoly, h x]

/-- A restriction under which a clause keeps its value leaves its function unchanged. -/
theorem restrictOn_evalCubeHom_toBoolPoly_eq_self {V : Type*} [DecidableEq V] {D : Finset V}
    {b : V → Bool} {c : Clause V} (h : ∀ x, c.eval (D.piecewise b x) = c.eval x) :
    restrictOn 𝕜 D b (evalCubeHom V 𝕜 (c.toBoolPoly 𝕜)) = evalCubeHom V 𝕜 (c.toBoolPoly 𝕜) := by
  funext x
  simp [restrictOn_apply, Clause.eval_toBoolPoly, h x]

/-- Derivability on the cube from some axioms implies derivability modulo any ideal from more. -/
theorem cubeDerivable_le_cubeDerivableModulo {V : Type*} {I : Ideal ((V → Bool) → 𝕜)}
    {F F' : Set ((V → Bool) → 𝕜)} {k : ℕ} (h : F ⊆ F') :
    cubeDerivable F k ≤ cubeDerivableModulo I F' k := by
  rw [← cubeDerivableModulo_bot]
  refine cubeDerivableModulo_le (fun f hf q hq hqf => ?_) fun _ p hp q hq hqp => ?_
  · obtain rfl := sub_eq_zero.1 (Ideal.mem_bot.1 hqf)
    exact mem_cubeDerivableModulo_of_sub_mem (Set.insert_subset_insert h hf) hq
      (by rw [sub_self]; exact I.zero_mem)
  · obtain rfl := sub_eq_zero.1 (Ideal.mem_bot.1 hqp)
    exact mem_cubeDerivableModulo_of_sub_bitVal_mul_mem hp hq (by rw [sub_self]; exact I.zero_mem)

end Cslib.Logic.PL.PC
