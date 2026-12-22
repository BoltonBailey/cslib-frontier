# Logics & Proof Complexity Guide (`CslibFrontier/Logics/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/statements.md](../../policy/statements.md),
[policy/taste.md](../../policy/taste.md), and
[canonical-spines.md](../../manual/canonical-spines.md#propositional-proof-complexity).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| CNF, DNF & Tseitin | [CNF.lean](Propositional/CNF.lean), [CNF/PolyTime.lean](Propositional/CNF/PolyTime.lean), [DNF/ModelCount.lean](Propositional/DNF/ModelCount.lean), [Tseitin.lean](Propositional/Tseitin.lean) | `Literal`, `Clause`, `CNF`, `CNF.Satisfiable`, `Term.varWidth` (distinct variables; vs. `Clause.width` literals in `Resolution/Proof.lean`) |
| Resolution & CDCL | [Resolution/Proof.lean](Propositional/Resolution/Proof.lean), [CDCLSimulation.lean](Propositional/Resolution/CDCLSimulation.lean), [BinaryStone.lean](Propositional/Resolution/Regular/BinaryStone.lean) | `CNF.IsProof`, `RefutableInSize`, `RefutableInWidth`, `relatesWithinSteps_fail_of_refutableInSize` |
| Frege & Extended Frege | [Frege.lean](Propositional/Frege.lean), [Frege/Completeness.lean](Propositional/Frege/Completeness.lean), [Pigeonhole.lean](Propositional/Frege/Pigeonhole.lean), [ExtendedFrege.lean](Propositional/ExtendedFrege.lean), [CookReckhow.lean](Propositional/ExtendedFrege/CookReckhow.lean) | `Frege.IsProof`, `DerivableInLines` vs. `DerivableInSymbolSize`, `exists_frege_refutation_pigeonhole_poly`, `EF.RefutableInSize` |
| Cutting Planes | [CuttingPlanes.lean](Propositional/CuttingPlanes.lean), [Interpolation.lean](Propositional/CuttingPlanes/Interpolation.lean), [CoefficientSize.lean](Propositional/CuttingPlanes/CoefficientSize.lean) | `Ineq`, `CuttingPlanes.IsProof`, `RefutableInSize` (lines) vs. coefficient bit-size, `IsProof.exists_monotone_circuit` |
| Algebraic & SOS | [PolynomialCalculus/Proof.lean](Propositional/Algebraic/PolynomialCalculus/Proof.lean), [Nullstellensatz/Proof.lean](Propositional/Algebraic/Nullstellensatz/Proof.lean), [SumOfSquares/Basic.lean](Propositional/Algebraic/SumOfSquares/Basic.lean) | `PC.{IsProof,size,degree}`, `NS.{IsProof,size,degree}`, `SOS.{Refutation,RefutableInDegree,PseudoExpectation}` |
| Finite-model & SO logic | [FirstOrder/Basic.lean](FirstOrder/Basic.lean), [Ordered/Basic.lean](FirstOrder/Ordered/Basic.lean), [BoundedDegree.lean](FirstOrder/Locality/BoundedDegree.lean), [SecondOrder/Basic.lean](SecondOrder/Basic.lean) | `closeAll`, `numericStructure`, `hanfRank`, `gaifmanRank`, `isHanfLocalAt_formula`, `SecondOrder.BoundedFormula` |

## Conventions, Hubs & Automation

- **One calculus per proof system:** Reuse canonical `Resolution`, `Frege`, `EF`, `CuttingPlanes`,
  `PC`, `NS`, and `SOS` definitions rather than parallel syntax trees; pass Boolean axioms in `F`
  explicitly for algebraic/SOS systems and distinguish lines vs. symbols vs. monomials.
- **High-fan-in hubs:** `Propositional/CNF.lean`, `CNF/{PolyTime,ModelCount,Eval}.lean`,
  `Resolution/Proof.lean`, and `FirstOrder/Ordered/Basic.lean` (check with
  [check_hub_impact.py](../../scripts/check_hub_impact.py)). Keep lower-bound families in leaves.
- **Tactics & helpers:** Use `fo_simp`, `fo_qf`, and `fo_reduction` (`fo_realize` / `FirstOrder`
  in `Tactic/FirstOrder.lean`), `FODefinable` (`Tactic/FOOperator.lean`), and `List.foldl_max_le`
  ([FoldMax.lean](../Foundations/Data/List/FoldMax.lean)).

## Golden-Path Exemplars

- **Clause-length normal forms & `scoped grind`:**
  [BinaryStone.lean](Propositional/Resolution/Regular/BinaryStone.lean) proves `stoneNeq_length`
  and clause-length bounds once with `scoped grind`, while sibling [XorPath.lean](Propositional/Resolution/Regular/Internal/XorPath.lean)
  replaces custom downward induction with `Nat.decreasingInduction`.
- **`scoped grind` Frege & PB proofs:** [DMFrege.lean](Propositional/Frege/TreeKEval/DMFrege.lean),
  [DPEmitter.lean](Propositional/PseudoBoolean/DPEmitter.lean).
