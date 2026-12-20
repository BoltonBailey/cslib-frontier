# Tactic Cookbook: The Five Proof-Automation Engines

Use this cookbook as a concise starting path when writing or refactoring proofs in `CslibFrontier`.
It organizes the library's proof automation into five engines, gives the **exact module import and
scope** needed for each command or `simp` set, and links to checked clients (`CslibFrontierTests/`).
Detailed narrative recipes stay in their existing homes:
[deterministic workflows](workflows/deterministic-workflows.md),
[probabilistic workflows](workflows/probabilistic-workflows.md),
[model selection](workflows/choosing-models.md),
[troubleshooting](workflows/troubleshooting.md),
[canonical spines](canonical-spines.md), and the archived
[automation reference](design-and-assurance/automation.md#find-the-tactic-for-a-goal).

## Quick goal-shape decision table

Match your current Lean goal below, then jump to the linked engine table for the **exact module
import and namespace scope** of the specific command you need (commands in the same engine often
live in separate modules).

| Goal shape | Engine (exact imports & clients) | Starting commands / `simp` sets |
|---|---|---|
| `ComputableInPolyTime`, `ComputableInSpaceWithOutput`, logspace, `IsPPT` / `IsOraclePPT`, `PolyBounded`, `BigOLe` (`u ≼ v`) | [1. Complexity & Realization](#engine-1-complexity-and-realization) | `polytime`, `ppt`, `realize_ppt`, `realize_oracle_ppt`, `space`, `logspace`, `growth_poly`, `bigO` |
| `Game.advantage`, `Experiment.advantage`, `CloseTo`, pRHL couplings, `PMF` reordering/support, UC stepping | [2. Game-Hopping, pRHL & UC](#engine-2-cryptographic-game-hopping-prhl-and-uc) | `game_trans`, `peel_binds`, `hybrid_step`, `until_bad`, `ro_reprogram`, `rhl_*`, `pmf_swap`, `relabel_uniform`, `supp_cases`, `uc_norm` |
| `WP w c x Q`, `ExecWithin`, Word-RAM calls & frames, `Realizes` / `Memory.Prog`, word/stride arithmetic | [3. Word-RAM & Memory](#engine-3-word-ram-memory-and-data-structure-execution) | `wram_exec`, `wram_call`, `mem_frame`, `ram_eval`, `framed_triple`, `realize`, `wram_omega`, `stride_omega`, `fits`, `update_simp`, `valid_prog` |
| `Cslib.Crypto.Negligible`, finite `ℝ≥0∞` bounds, mixed numeric casts, `Finset.sum` / `Finset.card` | [4. Probability, Sums & Negligibility](#engine-4-probability-measure-sums-and-negligibility) | `negligible`, `ennreal_to_real`, `ennreal_to_nnreal`, `cast_linarith`, `cast_nlinarith`, `sum_ring`, `finset_card` |
| Structure/inductive encodings, encoded length, `Real.log` / `Nat.log`, polynomial/circuit bounds, FO & LRAT | [5. Asymptotics, Encodings & Logic](#engine-5-asymptotics-encodings-polynomials-and-logic) | `enc_structure`, `enc_inductive`, `enc_len`, `real_log`, `nat_log`, `nat_degree`, `total_degree`, `degree`, `circuit_bound`, `fo_*`, `lrat_tauto` |

## Engine 1: Complexity and Realization

Certify Turing-machine polynomial time, PPT and oracle-PPT reductions, explicit workspace/logspace
bounds, and polynomial growth envelopes. For end-to-end recipes (unfolding local helpers,
handling `Option`/`Sum` matches, and joint time/space bounds), see
[deterministic workflows](workflows/deterministic-workflows.md) and
[probabilistic workflows](workflows/probabilistic-workflows.md).

| Tactic / command | Exact import (and scope) | Syntax | Goal / effect |
|---|---|---|---|
| `polytime` | [Tactic/PolyTime.lean](../CslibFrontier/Tactic/PolyTime.lean) | `polytime [def₁, def₂]` | Synthesizes `ComputableInPolyTime` / plain polytime certificates using the `PolyTime` rule set |
| `@[program_certificate]` | [Tactic/PolyTime/Init.lean](../CslibFrontier/Tactic/PolyTime/Init.lean) (also re-exported by `Tactic.PolyTime`) | `@[program_certificate]` | Registers named efficiency certificates for `polytime`, `logspace`, and `ppt` |
| `ppt` | [Tactic/PPT.lean](../CslibFrontier/Tactic/PPT.lean) | `ppt [def₁, def₂]` | Certifies closed or oracle PPT goals (`IsPPT`, `IsPPTOn`, `IsOraclePPT`, `IsOraclePPTOn`) |
| `realize_ppt` | [Tactic/RealizePPT.lean](../CslibFrontier/Tactic/RealizePPT.lean) | `realize_ppt [def₁]` | Syntax-directed lowering of closed `ProbComp` programs to `IsPPT` / `IsPPTOn` |
| `realize_oracle_ppt`, `@[oracle_ppt]` | [Tactic/RealizeOraclePPT.lean](../CslibFrontier/Tactic/RealizeOraclePPT.lean) | `realize_oracle_ppt [def₁]`, `@[oracle_ppt]` | Syntax-directed lowering for `IsOraclePPT` / `IsOraclePPTOn` goals and registration of oracle-PPT rules |
| `space`, `space_discharge` | [Tactic/Space.lean](../CslibFrontier/Tactic/Space.lean) | `space [def₁]`, `space_discharge` | Composes `ComputableInSpaceWithOutput` workspace certificates and discharges side bounds |
| `logspace` | [Tactic/LogSpace.lean](../CslibFrontier/Tactic/LogSpace.lean) | `logspace [def₁]` | Synthesizes `ComputableInLogSpace` certificates using the `LogSpace` rule set |
| `growth_poly`, `@[growth_poly]` | [ResourceBounds/Polynomial/Automation.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Automation.lean) | `growth_poly [h]`, `@[growth_poly]` | Closes `PolyBounded` and `Cslib.PolynomiallyBounded` resource envelopes (use [Polynomial/Init.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/Init.lean) for registration-only files) |
| `bigO` | [Complexity/BigOLe.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/BigOLe.lean) (`open scoped Turing.MultiTapeTM`) | `bigO` | Closes `u ≼ v` (`BigOLe`) asymptotic dominance bounds |

**Quick notes & checked clients:**

- Pass local definitions occurring in the goal as unfold hints (`polytime [myStep]`, `ppt [myGame]`); rewrite `Option`/`Sum` matches first with `option_match_to_elim` or `sum_match_to_elim` (Engine 5).
- Checked clients: [PolyTimeTactic.lean](../CslibFrontierTests/PolyTimeTactic.lean), [PPTTactic.lean](../CslibFrontierTests/PPTTactic.lean), [OraclePPTTactic.lean](../CslibFrontierTests/OraclePPTTactic.lean), [RealizePPT.lean](../CslibFrontierTests/Tactic/RealizePPT.lean), [RealizeOraclePPT.lean](../CslibFrontierTests/Tactic/RealizeOraclePPT.lean), [SpaceTactic.lean](../CslibFrontierTests/SpaceTactic.lean), [LogSpaceTactic.lean](../CslibFrontierTests/LogSpaceTactic.lean), and [PolynomialGrowth.lean](../CslibFrontierTests/PolynomialGrowth.lean).

## Engine 2: Cryptographic Game-Hopping, pRHL, and UC

Structure multi-hop security proofs, hybrid telescoping, identical-until-bad arguments, lazy
random-oracle reprogramming, relational couplings on `PMF`, and Universal Composability (UC)
execution normalization. For end-to-end recipes, see
[probabilistic workflows](workflows/probabilistic-workflows.md) and
[UC TCB audit](workflows/uc-tcb-audit.md).

| Tactic / `simp` set | Exact import (and scope) | Syntax | Goal / effect |
|---|---|---|---|
| `game_trans`, `peel_binds` | [Tactic/GameHop.lean](../CslibFrontier/Tactic/GameHop.lean) | `game_trans [G₁, G₂] using [h₀, h₁, h₂]`, `peel_binds x y _` | Chains intermediate games via triangle inequality (`Game.advantage`, `Experiment.advantage`, `CloseTo`) and strips shared leading draws |
| `hybrid_step` | [Tactic/GameHop/HybridStep.lean](../CslibFrontier/Tactic/GameHop/HybridStep.lean) | `hybrid_step H, q using h` | Telescopes a `q`-step hybrid family `H` into a single-index distinguishing bound |
| `until_bad` | [Tactic/GameHop/UntilBad.lean](../CslibFrontier/Tactic/GameHop/UntilBad.lean) | `until_bad bad using h` | Applies the identical-until-bad bound on `Game.advantage` or `CloseTo` |
| `ro_reprogram` | [Tactic/GameHop/ROReprogram.lean](../CslibFrontier/Tactic/GameHop/ROReprogram.lean) | `ro_reprogram q using h` | Performs lazy random-oracle commutation and single-query reprogramming hops |
| `rhl_*` | [Tactic/PRHL.lean](../CslibFrontier/Tactic/PRHL.lean) | `rhl_pure`, `rhl_bind`, `rhl_rnd`, `rhl_cond`, `rhl_conseq`, `rhl_prob_le`, `rhl_step` | EasyCrypt-style Probabilistic Relational Hoare Logic rules over `PMF` couplings |
| `pmf_swap`, `pmf_hoist` | [Tactic/PMFSwap.lean](../CslibFrontier/Tactic/PMFSwap.lean) | `pmf_swap [h] with x y`, `pmf_hoist (occ := k) t` | Commutes independent `PMF.bind` draws and hoists constant draws outward |
| `relabel_uniform`, `drop_uniform` | [Tactic/UniformRelabel.lean](../CslibFrontier/Tactic/UniformRelabel.lean) | `relabel_uniform e with x`, `drop_uniform with x` | Applies a bijection to a uniform draw or drops an unused uniform draw |
| `supp_cases`, `simp only [supp_norm]` | [Tactic/SuppCases.lean](../CslibFrontier/Tactic/SuppCases.lean) | `supp_cases h`, `simp only [supp_norm]` | Inverts `a ∈ (p >>= f).support` / `ProbComp.eval` support memberships (use [SuppCases/Init.lean](../CslibFrontier/Tactic/SuppCases/Init.lean) for registration-only files) |
| `uc_norm`, `uc_norm!`, `simp only [uc_norm]` | [UC/Norm.lean](../CslibFrontier/Crypto/Protocols/UC/Norm.lean) | `uc_norm [lemmas] at h`, `uc_norm! [lemmas] at h`, `simp only [uc_norm]` | Steps UC `Machine.runFrom`, `Machine.closeEval`, `Machine.closeProgram`, `StateT.run`, and `ProbOracleComp.sample` without unfolding handlers (use [UC/Norm/Init.lean](../CslibFrontier/Crypto/Protocols/UC/Norm/Init.lean) for registration-only files) |
| `simp only [pmf_norm]` | [Languages/Probabilistic/Norm.lean](../CslibFrontier/Languages/Probabilistic/Norm.lean) | `simp only [pmf_norm]` | Normalizes `ProbComp.eval` and `PMF` monad notation into `PMF.bind`, `PMF.pure`, and `PMF.map` (use [Norm/Init.lean](../CslibFrontier/Languages/Probabilistic/Norm/Init.lean) for registration-only files) |
| `simp only [runWith_norm]` | [Languages/Probabilistic/Oracle/Norm.lean](../CslibFrontier/Languages/Probabilistic/Oracle/Norm.lean) | `simp only [runWith_norm]` | Normalizes stateful oracle execution (`OracleComp.runWith`; use [Oracle/Norm/Init.lean](../CslibFrontier/Languages/Probabilistic/Oracle/Norm/Init.lean) for registration-only files) |
| `simp only [interp_norm]` | [Languages/Probabilistic/Oracle/InterpNorm.lean](../CslibFrontier/Languages/Probabilistic/Oracle/InterpNorm.lean) | `simp only [interp_norm]` | Normalizes oracle interpretation (`OracleComp.interpret`; use [InterpNorm/Init.lean](../CslibFrontier/Languages/Probabilistic/Oracle/InterpNorm/Init.lean) for registration-only files) |

**Quick notes & checked clients:**

- Import the populated normalization modules (`Norm.lean`, not just `Norm/Init.lean`) when invoking `simp only [pmf_norm, runWith_norm]` or `simp only [pmf_norm, interp_norm]` to expose `PMF.bind` chains before `peel_binds`, `pmf_swap`, or `relabel_uniform` (never combine `runWith_norm` and `interp_norm` in the same `simp only` call).
- Checked clients: [GameHopTactic.lean](../CslibFrontierTests/GameHopTactic.lean), [GameHopTactics.lean](../CslibFrontierTests/Tactic/GameHopTactics.lean), [PRHL.lean](../CslibFrontierTests/Tactic/PRHL.lean), [PMFSwap.lean](../CslibFrontierTests/PMFSwap.lean), [UniformRelabelTactic.lean](../CslibFrontierTests/UniformRelabelTactic.lean), [SuppCases.lean](../CslibFrontierTests/SuppCases.lean), and [UCNorm.lean](../CslibFrontierTests/UCNorm.lean).

## Engine 3: Word-RAM, Memory, and Data-Structure Execution

Step Word-RAM programs, apply routine specifications, preserve disjoint memory frames, discharge
word-width (`Fits`) and strided address bounds, and certify `Memory.Prog` / `StateTransitionSpec`
realizations. For full Word-RAM execution and framing workflows, see
[Execute word-RAM code](design-and-assurance/automation.md#execute-word-ram-code) and
[Word-RAM and bridges](algorithms-and-memory/wordram-and-bridges.md#proving-routine-calls-and-memory-frames).

| Tactic / `simp` set | Exact import (and scope) | Syntax | Goal / effect |
|---|---|---|---|
| `wram_exec`, `wram_simp`, `wram_bounded`, `simp only [wram_simps]` | [WordRAM/SymbolicExec.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec.lean) | `wram_exec -split (disch := t) [h]`, `wram_simp [h] at l`, `wram_bounded`, `simp only [wram_simps]` | Steps `WP w c x Q`, `ExecWithin`, and `Exec`; simplifies reads after writes; closes `y.Bounded w` (use [SymbolicExec/Init.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/Init.lean) for registration-only files) |
| `wram_exec bounded` | [WordRAM/SymbolicExec/Bounded.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/Bounded.lean) | `wram_exec bounded [h]` | Steps straight-line frontier-bounded execution `ExecBounded w L c x y T`, tracking load/store addresses `< L` (distinct from word-value `y.Bounded w`) |
| `wram_exec*`, `wram_simp*`, `regs_frame` | [WordRAM/SymbolicExec/Frame.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/Frame.lean) | `wram_exec*`, `wram_simp*`, `regs_frame` | Frame-preserving symbolic execution and register preservation |
| `mem_frame` | [WordRAM/SymbolicExec/MemFrame.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/MemFrame.lean) | `mem_frame [h]` | Discharges array-memory preservation goals across disjoint writes |
| `struct_frame` | [WordRAM/SymbolicExec/StructFrame.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/StructFrame.lean) | `struct_frame h` | Transports `Prop`-valued `structure` / mixed-record state invariants (register/memory equations, views, and cell invariants) across stores via `regs_frame`, `mem_frame`, `ram_keep`, and `wram_simp` |
| `wram_call` | [WordRAM/SymbolicExec/Call.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/Call.lean) | `wram_call h [hints] with pats`, `wram_call h renamed hf with pats` | Applies a routine specification at a `WP` / `WP.Exact` call site (import [CanonicalCall.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/CanonicalCall.lean) for `wram_call h canonical hf with pats`) |
| `wram_fold` | [WordRAM/SymbolicExec/ListLoop.lean](../CslibFrontier/Computability/WordRAM/SymbolicExec/ListLoop.lean) | `wram_fold inv over xs cost c` | Steps Word-RAM loops formulated as list folds |
| `ram_eval` | [WordRAM/Notation.lean](../CslibFrontier/Computability/WordRAM/Notation.lean) (`open scoped Cslib.WordRAM`) | `ram_eval n [p, h]` | Evaluates concrete straight-line runs (`ExecWithin` / `Exec`); import [ExactNotation.lean](../CslibFrontier/Computability/WordRAM/ExactNotation.lean) for `ram_exact_eval` |
| `ram_keep` | [WordRAM/MemoryView.lean](../CslibFrontier/Computability/WordRAM/MemoryView.lean) (`open scoped Cslib.WordRAM`) | `ram_keep view`, `ram_keep view using frame` | Preserves a block, list, or footprint view across stores outside its support |
| `framed_triple`, `framed_walk`, `region_simp`, `region_omega`, `simp only [region_simps]` | [WordRAM/Realization/FramedLoop.lean](../CslibFrontier/Computability/WordRAM/Realization/FramedLoop.lean) | `framed_triple [lemmas]`, `framed_walk [lemmas]`, `region_simp`, `region_omega`, `simp only [region_simps]` | Discharges framed-loop triples and disjoint memory-region obligations (use [FramedLoop/Init.lean](../CslibFrontier/Computability/WordRAM/Realization/FramedLoop/Init.lean) for registration-only files) |
| `realize`, `realize_using` | [Tactic/Realize.lean](../CslibFrontier/Tactic/Realize.lean) (`open scoped Cslib.WordRAM`) | `realize [c₁, …]`, `realize_using I₁, …`, `realize [c₁, …] using I₁, …`, `realize [c₁, …] rewriting [r₁, …]`, `realize with hv` | Proves `Realizes B p input output safe work` for `Memory.Prog` clients: bracketed `[c₁, …]` are **certificates** (method, scalar-glue, basis-simulation, or `1 ≤ memoryCost` facts) and comma-separated `I₁, …` after `using` are **loop invariants** (`ℕ → σ → Memory.State → Prop`) |
| `proj_nf`, `realize_close_domain` | [Tactic/Realize/Goals.lean](../CslibFrontier/Tactic/Realize/Goals.lean) (also re-exported by `Tactic.Realize`) | `proj_nf at l`, `realize_close_domain` | Normalizes structure projections and closes `realize` domain obligations |
| `realizeDict`, `realizeDictWith`, `dictSide`, `simp only [succinct_param_simps]` | [DataStructure/Dictionary/WordRAM/SuccinctProg.lean](../CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctProg.lean) (`open scoped Cslib.DataStructure.Dictionary.WordRAM.Succinct`) | `realizeDict using [certs]`, `realizeDictWith [r] using [certs]`, `dictSide`, `simp only [succinct_param_simps]` | Certifies `Realizes` for succinct-dictionary programs over `DictParams × D` and normalizes succinct parameters (use [SuccinctParamSimps.lean](../CslibFrontier/DataStructure/Dictionary/WordRAM/SuccinctParamSimps.lean) for registration-only files) |
| `wram_omega`, `@[wram_arith]` | [Tactic/WramOmega.lean](../CslibFrontier/Tactic/WramOmega.lean) | `wram_omega [h]`, `@[wram_arith]` | Solves Word-RAM linear arithmetic over `@[wram_arith]` layout definitions (use [WramOmega/Init.lean](../CslibFrontier/Tactic/WramOmega/Init.lean) for registration-only files) |
| `stride_omega` | [Tactic/StrideOmega.lean](../CslibFrontier/Tactic/StrideOmega.lean) | `stride_omega [h]` | Solves strided product, division, and power-of-two address arithmetic |
| `fits` | [Tactic/Fits.lean](../CslibFrontier/Tactic/Fits.lean) | `fits [h]` | Closes `Fits w v` and `v < 2 ^ w` word-size bounds |
| `update_simp` | [Tactic/UpdateSimp.lean](../CslibFrontier/Tactic/UpdateSimp.lean) | `update_simp [h] at l`, `update_simp [h] using u` | Simplifies nested `Function.update` / array-write lookups (`at` and `using` cannot be combined) |
| `valid_prog`, `@[valid_prog]` | [Tactic/ValidProg.lean](../CslibFrontier/Tactic/ValidProg.lean) | `valid_prog [h] with [r]`, `@[valid_prog]` | Proves `Memory.Prog` history admissibility (`ValidHistory` / `ValidProg`; use [ValidProg/Init.lean](../CslibFrontier/Tactic/ValidProg/Init.lean) for registration-only files) |
| `prog_cost` | [Tactic/ValidProg/Cost.lean](../CslibFrontier/Tactic/ValidProg/Cost.lean) (also re-exported by `Tactic.ValidProg`) | `prog_cost [lemmas]` | Evaluates and bounds `memoryCost p s` across binds and conditionals |
| `fin_index`, `simp only [fin_index_simps]` | [Tactic/FinIndex.lean](../CslibFrontier/Tactic/FinIndex.lean) | `fin_index [lemmas]`, `simp only [fin_index_simps]` | Resolves `Fin` equality/inequality goals by `.val` arithmetic (use [FinIndex/Init.lean](../CslibFrontier/Tactic/FinIndex/Init.lean) for registration-only files) |
| `simp only [client_simps]` | [DataStructure/StateTransition.lean](../CslibFrontier/DataStructure/StateTransition.lean) (plus [WordRAM/Realization/Basic.lean](../CslibFrontier/Computability/WordRAM/Realization/Basic.lean) for `memoryCost`) | `simp only [client_simps]` | Splits `clientResult`, `clientState`, `clientHistory`, `totalCost`, `ValidHistory`, and `memoryCost` at client binds (use [ClientSimps/Init.lean](../CslibFrontier/DataStructure/StateTransition/ClientSimps/Init.lean) for registration-only files) |

**Quick notes & checked clients:**

- Never attach `@[simp]` to machine step functions or transition tables; use `wram_exec` / `ram_eval` and explicit `simp only [wram_simps]` or `simp only [tm_step_simps]` ([MultiTape/Tactic/Step.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Tactic/Step.lean)).
- Checked clients: [WordRAMSymbolicExec.lean](../CslibFrontierTests/WordRAMSymbolicExec.lean), [WordRAM.lean](../CslibFrontierTests/WordRAM.lean), [WordRAMMemFrame.lean](../CslibFrontierTests/WordRAMMemFrame.lean), [RealizeCore.lean](../CslibFrontierTests/WordRAM/RealizeCore.lean), [WordRAMRealizeScope.lean](../CslibFrontierTests/WordRAMRealizeScope.lean), [WordRAMValidProg.lean](../CslibFrontierTests/WordRAMValidProg.lean), [WramOmegaTactic.lean](../CslibFrontierTests/WramOmegaTactic.lean), [UpdateSimpStrideOmega.lean](../CslibFrontierTests/UpdateSimpStrideOmega.lean), [FitsTactic.lean](../CslibFrontierTests/FitsTactic.lean), and [FinIndexTactic.lean](../CslibFrontierTests/FinIndexTactic.lean).

## Engine 4: Probability, Measure, Sums, and Negligibility

Eliminate `ENNReal.toReal` / `NNReal` coercion boilerplate, close `Negligible` bounds, normalize
finite sums, and prove Presburger cardinality bounds.

| Tactic / `simp` set | Exact import (and scope) | Syntax | Goal / effect |
|---|---|---|---|
| `negligible` | [Tactic/Negligible.lean](../CslibFrontier/Tactic/Negligible.lean) | `negligible [defs] using h`, `negligible [defs] eventually h` | Closes `Cslib.Crypto.Negligible f` via `fun_prop` closure and pointwise/eventual upper bounds |
| `ennreal_to_real`, `ennreal_to_real_side`, `simp only [ennreal_toReal]` | [Tactic/ENNRealToReal.lean](../CslibFrontier/Tactic/ENNRealToReal.lean) | `ennreal_to_real at h ⊢`, `ennreal_to_real using h`, `ennreal_to_real_side`, `simp only [ennreal_toReal]` | Translates finite `ℝ≥0∞` equalities and inequalities into `ℝ` (use [ENNRealToReal/Init.lean](../CslibFrontier/Tactic/ENNRealToReal/Init.lean) for registration-only files) |
| `ennreal_to_nnreal`, `ennreal_to_nnreal_side` | [Tactic/ENNRealToNNReal.lean](../CslibFrontier/Tactic/ENNRealToNNReal.lean) | `ennreal_to_nnreal [lemmas] at l`, `ennreal_to_nnreal [lemmas] using h`, `ennreal_to_nnreal_side` | Translates finite `ℝ≥0∞` goals into `ℝ≥0` |
| `cast_linarith`, `cast_nlinarith` | [Tactic/LinarithCast.lean](../CslibFrontier/Tactic/LinarithCast.lean) | `cast_linarith [h]`, `cast_nlinarith [h]` | Solves linear/polynomial bounds in an ordered field using `ℕ`/`ℤ`/`ℚ`/`ℚ≥0`/`ℝ≥0` facts |
| `sum_ring` | [Tactic/SumRing.lean](../CslibFrontier/Tactic/SumRing.lean) | `sum_ring [lemmas]` | Ring normalization and reindexing for `Finset.sum` equalities |
| `finset_card` | [Tactic/FinsetCard.lean](../CslibFrontier/Tactic/FinsetCard.lean) | `finset_card [h]` | Presburger cardinality, quorum-intersection, and pigeonhole solver for `Finset.card` |
| `@[positivity_lemma]` | [Tactic/PositivityLemma.lean](../CslibFrontier/Tactic/PositivityLemma.lean) | `@[positivity_lemma]` | Registers domain sign/nonnegativity lemmas with Mathlib's `positivity` |

**Quick notes & checked clients:**

- Pair `ennreal_to_real` with [Probability/PMF/ToReal.lean](../CslibFrontier/Probability/PMF/ToReal.lean), [Probability/PMF/ToMeasure.lean](../CslibFrontier/Probability/PMF/ToMeasure.lean), and [Probability/StatisticalDistance/TotalVariation.lean](../CslibFrontier/Probability/StatisticalDistance/TotalVariation.lean) rather than proving `(μ.toOuterMeasure s) ≠ ⊤` by hand.
- Checked clients: [NegligibleTactic.lean](../CslibFrontierTests/NegligibleTactic.lean), [ENNRealTactics.lean](../CslibFrontierTests/ENNRealTactics.lean), [LinarithCast.lean](../CslibFrontierTests/LinarithCast.lean), [SumRing.lean](../CslibFrontierTests/SumRing.lean), [FinsetCardTactic.lean](../CslibFrontierTests/FinsetCardTactic.lean), and [PositivityLemma.lean](../CslibFrontierTests/PositivityLemma.lean).

## Engine 5: Asymptotics, Encodings, Polynomials, and Logic

Generate compound encodings, close encoded-length and log/exponential bounds, bound polynomial and
circuit degrees/sizes, automate first-order definability, and check finite/propositional goals. For
encoding contract choices, see [choosing models](workflows/choosing-models.md#write-the-contract-before-the-proof).

| Tactic / command | Exact import (and scope) | Syntax | Goal / effect |
|---|---|---|---|
| `enc_structure` | [Encodings/Structure.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Structure.lean) | `enc_structure eS : S where f₁ : e₁, …` | Command generating canonical framed structure encodings, round-trip lemmas, and length rules |
| `enc_inductive` | [Encodings/Inductive.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/Inductive.lean) | `enc_inductive eT : T where …` | Command generating canonical framed inductive encodings, round-trip lemmas, and length rules |
| `enc_len` | [Tactic/EncLen.lean](../CslibFrontier/Tactic/EncLen.lean) | `enc_len [lemmas] at l ⊢` | Closes linear bounds on encoded string lengths |
| `simp only [enc_component]` | [Encodings/ComponentBounds.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/ComponentBounds.lean) | `simp only [enc_component]` | Simplifies component-length bounds for framed encodings (use [ComponentBounds/Init.lean](../CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/ComponentBounds/Init.lean) for registration-only files) |
| `real_log` | [Tactic/RealLog.lean](../CslibFrontier/Tactic/RealLog.lean) | `real_log [h]` | Log-space linear solver for positive real products, powers, exponentials, and logs |
| `nat_log` | [Tactic/NatLog.lean](../CslibFrontier/Tactic/NatLog.lean) | `nat_log` | Closes `Nat.log`, `Nat.clog`, `Nat.log2`, and `Nat.size` inequalities |
| `nat_degree` | [Tactic/NatDegree.lean](../CslibFrontier/Tactic/NatDegree.lean) | `nat_degree [lemmas]` | Structural upper bounds on univariate `Polynomial.natDegree` and `Polynomial.degree` |
| `total_degree` | [Tactic/TotalDegree.lean](../CslibFrontier/Tactic/TotalDegree.lean) | `total_degree [h]` | Structural upper bounds on `MvPolynomial.totalDegree` |
| `degree`, `degree_discharge` | [Tactic/Degree.lean](../CslibFrontier/Tactic/Degree.lean) | `degree [defs]`, `degree_discharge` | Proves `ComputableInDegree` bounds by composition |
| `circuit_bound`, `@[circuit_bound]`, `simp only [circuit_simps]` | [Circuit/Simps.lean](../CslibFrontier/Computability/Circuit/Simps.lean) (add [Circuit/Boolean/Simps.lean](../CslibFrontier/Computability/Circuit/Boolean/Simps.lean) for Boolean formulas) | `circuit_bound [lemmas]`, `@[circuit_bound]`, `simp only [circuit_simps]` | Structural size/depth/fan-in bounds on circuits and formulas (use [Tactic/CircuitBound.lean](../CslibFrontier/Tactic/CircuitBound.lean) for the bare tactic or [CircuitBound/Init.lean](../CslibFrontier/Tactic/CircuitBound/Init.lean) for registration-only files) |
| `fo_simp`, `simp only [fo_realize]` | [Tactic/FirstOrder/Simp.lean](../CslibFrontier/Tactic/FirstOrder/Simp.lean) (also re-exported by `Tactic.FirstOrder`) | `fo_simp [lemmas] at l`, `simp only [fo_realize]` | Simplifies first-order satisfaction and realization goals (use [FirstOrder/Init.lean](../CslibFrontier/Tactic/FirstOrder/Init.lean) for registration-only files) |
| `fo_qf`, `fo_iso_closed`, `fo_reduction` | [Tactic/FirstOrder.lean](../CslibFrontier/Tactic/FirstOrder.lean) | `fo_qf [defs]`, `fo_iso_closed`, `fo_reduction I [lemmas]` | Quantifier-free closure, isomorphism closure, and first-order reductions |
| `fo_definable`, `fo_wf` | [Tactic/FOOperator.lean](../CslibFrontier/Tactic/FOOperator.lean) | `fo_definable`, `fo_wf [φ]` | Certified synthesis and well-formedness of formulas with logical operators (`FODefinable` rule set) |
| `lrat_tauto`, `lrat_tauto?` | [Tactic/LRATTauto.lean](../CslibFrontier/Tactic/LRATTauto.lean) | `lrat_tauto`, `lrat_tauto? [h]` | Proves large propositional `Prop` tautologies via kernel-checked LRAT certificates |
| `option_match_to_elim` | [Tactic/OptionMatch.lean](../CslibFrontier/Tactic/OptionMatch.lean) | `option_match_to_elim` | Rewrites `Option` pattern matches into `Option.elim` before resource tactics |
| `sum_match_to_elim` | [Tactic/SumMatch.lean](../CslibFrontier/Tactic/SumMatch.lean) | `sum_match_to_elim` | Rewrites `Sum` pattern matches into `Sum.elim` before resource tactics |
| `decide_parse` | [Tactic/DecideParse.lean](../CslibFrontier/Tactic/DecideParse.lean) | `decide_parse` | Kernel-checked finite parsing verification |
| `check_nat_intervals` | [Tactic/CheckNatIntervals.lean](../CslibFrontier/Tactic/CheckNatIntervals.lean) | `check_nat_intervals name for P with k blocks of depth d` | Command proving a finite-interval predicate `P n` by kernel-checked block splitting |
| `decide_step_band` | [Tactic/DecideStepBand.lean](../CslibFrontier/Tactic/DecideStepBand.lean) | `decide_step_band` | Kernel-checked step-band verification |

**Quick notes & checked clients:**

- For asymptotic `Filter.atTop`, `IsBigO`, `IsLittleO`, and `Cslib.CostIsBigO` goals, compose lemmas from [Eventually.lean](../CslibFrontier/Foundations/Analysis/Asymptotics/Eventually.lean), [GrowthDominance.lean](../CslibFrontier/Foundations/Analysis/Asymptotics/GrowthDominance.lean), and [CostBound.lean](../CslibFrontier/Foundations/Analysis/Asymptotics/CostBound.lean) with `filter_upwards`.
- Checked clients: [StructureEncoding.lean](../CslibFrontierTests/StructureEncoding.lean), [InductiveEncoding.lean](../CslibFrontierTests/InductiveEncoding.lean), [EncLenTactic.lean](../CslibFrontierTests/EncLenTactic.lean), [RealLogTactic.lean](../CslibFrontierTests/RealLogTactic.lean), [NatLog.lean](../CslibFrontierTests/NatLog.lean), [NatDegree.lean](../CslibFrontierTests/NatDegree.lean), [TotalDegree.lean](../CslibFrontierTests/TotalDegree.lean), [DegreeTactic.lean](../CslibFrontierTests/DegreeTactic.lean), [CircuitBoundTactic.lean](../CslibFrontierTests/CircuitBoundTactic.lean), [FirstOrderAutomation.lean](../CslibFrontierTests/FirstOrderAutomation.lean), [FOOperators.lean](../CslibFrontierTests/FOOperators.lean), [LRATTautoTactic.lean](../CslibFrontierTests/LRATTautoTactic.lean), [OptionMatch.lean](../CslibFrontierTests/OptionMatch.lean), and [SumMatch.lean](../CslibFrontierTests/SumMatch.lean).

## Adding domain `simp` and `scoped grind` attributes

When adding a new domain abstraction or refactoring a subsystem, follow the repository's 4-tier
interface pattern instead of leaving callers with `unfold ...; omega` or `erw` chains:

1. **Confluent normal forms (`@[simp, scoped grind =]`):** encode/decode round-trips, `length_*`, `mem_*`, `*_zero` / `*_succ`, and concrete struct field projections.
2. **Linear offsets and conditional slices (`@[scoped grind =]` without `simp`):** keeps `simp` normal forms abstract while letting `grind` discharge index and offset obligations automatically.
3. **Inequality and range bounds (`scoped grind_pattern lem => f x`):** gives `grind` a clean E-matching trigger so derived bounds like `0 < N` fire from `2 ≤ N`.
4. **Domain-scoped rule sets (`register_simp_attr` in an `Init.lean` + `scoped grind`):** exposes `simp only [my_simps]` and `open scoped MyNs` across sibling files without polluting unrelated importers.

### Validation and diagnostics

- Run `#lint in CslibFrontier.Path.To.Module` (using the exact module name, not a namespace) on modified modules so `simpNF`, `simpComm`, and `docBlame` report zero errors.
- Keep nonlinear definitions (such as `2 ^ k`), machine step functions, and `∀`-headed `abbrev` predicates untagged.
- Follow [Validation sequence](../policy/build-and-files.md#validation-sequence) for targeted local checks before relying on hosted CI for full downstream validation.
- Consult [troubleshooting](workflows/troubleshooting.md) and [TacticFailureNotes.lean](../CslibFrontierTests/TacticFailureNotes.lean) when a domain tactic emits a diagnostic hint.
