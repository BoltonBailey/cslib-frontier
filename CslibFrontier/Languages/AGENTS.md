# Languages & Semantics Guide (`CslibFrontier/Languages/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/taste.md](../../policy/taste.md),
[manual/canonical-spines.md](../../manual/canonical-spines.md), and
[manual/workflows/probabilistic-workflows.md](../../manual/workflows/probabilistic-workflows.md).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| Probabilistic & oracle programs | [Probabilistic/Basic.lean](Probabilistic/Basic.lean), [Probabilistic/OracleComp.lean](Probabilistic/OracleComp.lean), [Probabilistic/Oracle.lean](Probabilistic/Oracle.lean) | `ProbComp`, `OracleSpec`, `OracleComp`, `ProbOracleComp`, `evalWith`, `interpret`, `substitute`, `sample` |
| Monadic normalization sets | [Probabilistic/Norm.lean](Probabilistic/Norm.lean), [Probabilistic/Oracle/Norm.lean](Probabilistic/Oracle/Norm.lean), [Probabilistic/Oracle/InterpNorm.lean](Probabilistic/Oracle/InterpNorm.lean) | `pmf_norm`, `runWith_norm`, `interp_norm` (never combine `runWith_norm` and `interp_norm` in the same `simp` call) |
| SQL semantics | [SQL/Query.lean](SQL/Query.lean), [SQL/Equiv.lean](SQL/Equiv.lean), [SQL/JoinSize.lean](SQL/JoinSize.lean), [SQL/Typing.lean](SQL/Typing.lean) | `evalRow`, `filterRows`, three-valued `Equiv`, `eval_join_eqCols_length_eq_joinSize` |
| Lambda calculus & PTS | [LambdaCalculus/PureTypeSystem/Confluence.lean](LambdaCalculus/PureTypeSystem/Confluence.lean) | `Parallel`, `Parallel.complete`, full $\beta$-confluence (`beta_confluent`) |
| Digital & electrical circuits | [Digital/Circuit.lean](Digital/Circuit.lean), [Digital/Fault.lean](Digital/Fault.lean), [Electrical/BodeFano.lean](Electrical/BodeFano.lean), [Electrical/LosslessTwoPort.lean](Electrical/LosslessTwoPort.lean) | `FaultEffect`, `faultyGate`, `PositiveReal.integral_returnLoss_parallelRC_le`, `PhasorPortBehavior.powerBalance` |

## Layering, Hubs & Automation

- **High-fan-in probabilistic hubs:** `Probabilistic/Norm.lean`,
  `Probabilistic/Oracle/Norm.lean`, `Probabilistic/Oracle/InterpNorm.lean`,
  `Probabilistic/Oracle/Simulation.lean`, and `Probabilistic/Oracle/QueryCount/Combinators.lean`
  sit underneath `Crypto/` and `Computability/Probabilistic/` (check live fan-out with
  [check_hub_impact.py](../../scripts/check_hub_impact.py)). Keep core monad lemmas minimal and
  avoid adding heavy imports to `Probabilistic/`.
- **Author probabilistic programs with `do` notation:** Use `pmf_norm` for closed `ProbComp`/`PMF`
  normalization, choose either `interp_norm` (keeping `OracleComp.interpret`) or `runWith_norm`
  (folding into `ProbOracleComp.runWith`), and reach for `pmf_swap` and `supp_cases`
  ([Tactic/AGENTS.md](../Tactic/AGENTS.md)) instead of manual `PMF.bind` unfolding.
- **SQL & hardware semantics:** Keep executable definitions cleanly separated from algebraic laws
  so concrete `decide` witnesses stay fast; avoid leaking electrical/digital helper definitions into
  `Probabilistic/`.

## Golden-Path Exemplars

- **`scoped grind` oracle-program laws:** [Probabilistic/OracleComp.lean](Probabilistic/OracleComp.lean)
  and [Probabilistic/QueriesWith/Basic.lean](Probabilistic/QueriesWith/Basic.lean).
- **Concise semantic bridges:** [SQL/JoinSize.lean](SQL/JoinSize.lean) (bridges three-valued SQL
  equijoin row counts directly to `Cslib.Streaming.joinSize`) and
  [LambdaCalculus/PureTypeSystem/Confluence.lean](LambdaCalculus/PureTypeSystem/Confluence.lean)
  (concise Takahashi-style parallel reduction confluence).
