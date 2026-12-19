/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multigraph.CutSpace
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
public import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
public import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Psatz
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander

/-!
# Expander Tseitin `Ω(n)` degree lower bound for static Sherali–Adams

Composes the `0/1` Positivstellensatz Tseitin degree lower bound
(`SOS.Psatz.minBalancedCut_le_of_tseitinFormula` in
`CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Tseitin`) with the `SA ≤ Psatz`
simulation (`SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf`) to obtain unconditional `Ω(n)`
Sherali–Adams degree lower bounds for Tseitin formulas on `120`-regular expanders.

## Main results

* `Cslib.Logic.PL.SheraliAdams.minBalancedCut_le_of_tseitinFormula`: linear Sherali–Adams degree
  lower bound `e(G) ≤ 2 K d` for Tseitin CNF formulas.
* `Cslib.Logic.PL.SheraliAdams.exists_forall_refutableInDegree_tseitin_le`: unconditional
  `n / 4320000 = Ω(n)` Sherali–Adams degree lower bound on constant-degree expanders.

## References

* [D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*][Grigoriev2001]
* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open Finset SOS.Psatz

/-- **Linear Sherali–Adams degree lower bound for Tseitin CNF formulas**: on a connected
multigraph with at least two vertices and maximum non-loop vertex degree `K`, every static
Sherali–Adams refutation over a strictly ordered commutative ring of `CNF.tseitinFormula ends χ`
has degree `d` satisfying `Multigraph.minBalancedCut ends ≤ 2 * K * d`. -/
theorem minBalancedCut_le_of_tseitinFormula
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {ends : E → Sym2 V} (hG : (Multigraph.toSimpleGraph ends).Connected)
    (hV : 2 ≤ Fintype.card V) {K : ℕ}
    (hdeg : ∀ v, #(Multigraph.incidence ends v) ≤ K) {χ : V → Bool}
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {d : ℕ}
    (h : RefutableInDegree (cnfIneqs (CNF.tseitinFormula ends χ)) (booleanAxioms E R) d) :
    Multigraph.minBalancedCut ends ≤ 2 * K * d :=
  SOS.Psatz.minBalancedCut_le_of_tseitinFormula hG hV hdeg
    (SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf h)

/-- **Linear Sherali–Adams degree lower bound on constant-degree expanders**: for every `n ≥ 2`
there is an unsatisfiable CNF formula on at most `120 n` variables with at most `2 ^ 120 · n`
clauses of width at most `120` whose static Sherali–Adams refutations over every strictly ordered
commutative ring (`ℤ` included) require degree at least `n / 4320000` (`n ≤ 4320000 * d`). -/
theorem exists_forall_refutableInDegree_tseitin_le :
    ∀ n ≥ 2, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.width ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (d : ℕ),
        RefutableInDegree (cnfIneqs φ) (booleanAxioms (Fin m) R) d →
          n ≤ 4320000 * d := by
  intro n hn
  obtain ⟨m, hm, ends, χ, hdeg, hG, he, hlen, -, hw, hunsat⟩ :=
    Tseitin.exists_expander_tseitinFormula n hn
  refine ⟨m, hm, CNF.tseitinFormula ends χ, hlen, hw, hunsat, fun R _ _ _ d hd => ?_⟩
  have hcut := minBalancedCut_le_of_tseitinFormula hG (by simpa using hn) hdeg hd
  have hmul : (n : ℕ∞) ≤ 18000 * (2 * 120 * (d : ℕ∞)) :=
    he.trans (mul_le_mul_right hcut 18000)
  have hnat : n ≤ 18000 * (2 * 120 * d) := by exact_mod_cast hmul
  omega

end Cslib.Logic.PL.SheraliAdams
