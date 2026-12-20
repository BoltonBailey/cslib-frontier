# Foundations Guide (`CslibFrontier/Foundations/`)

Supplement to [AGENTS.md](../../AGENTS.md), [policy/taste.md](../../policy/taste.md), and
[canonical-spines.md](../../manual/canonical-spines.md). `Foundations/` holds general mathematics
shared across `CslibFrontier/`; Mathlib-candidate declarations live under
`Cslib.ForMathlib.<OriginalFQN>` ([build-and-files.md](../../policy/build-and-files.md)).

## Canonical Spines

| Sub-area | Modules | Key APIs / Headline Results |
|---|---|---|
| `BitString` & Fourier | Upstream `Cslib.BitString`; [BitString/Basic.lean](Data/BitString/Basic.lean), [Fourier.lean](BooleanAnalysis/Fourier.lean), [FiniteAbelian.lean](Analysis/Fourier/FiniteAbelian.lean) | `BitString.{card,equivFin}` (`+` XOR, `^^` bits), `chi`, `chi_add`, `fourierCoeff` |
| Lists, `Finset` & bounds | [Lookup.lean](Data/List/Lookup.lean), [FoldMax.lean](Data/List/FoldMax.lean), [Expect.lean](Data/Finset/Expect.lean), [Closure.lean](Data/Nat/PolynomialBound/Closure.lean) | `getD_set_self`, `le_foldl_max_self`, `Fintype.expect_boole`, `sq_expect_le_expect_sq` |
| Codes & expanders | [Code/Basic.lean](Data/Code/Basic.lean), [Code/Linear.lean](Data/Code/Linear.lean), [Expander/Basic.lean](Combinatorics/Expander/Basic.lean) | `Code.minDist : ℕ∞`, `Code.rate`, `RotationMap`, `RotationMap.spectralExpansion` |
| Combinatorics & incidence | [Incidences.lean](Combinatorics/Incidence/SzemerediTrotter/Incidences.lean), [AlonTarsi.lean](Combinatorics/SimpleGraph/AlonTarsiGalvinAndThomassenChoosability/AlonTarsi.lean), [BenderKnuth.lean](Combinatorics/SymmetricFunctions/BenderKnuthPieriRulesAndKostkaSchurBasis/BenderKnuth.lean) | `szemerediTrotter_incidences_le`, `elekes_sum_product_ge`, `alon_tarsi_isSizeChoosable`, `benderKnuthSwap_involutive`, `isSymmetric_schurPoly` |
| Algebra, analysis & quantum | [StraightLineProgram.lean](Algebra/Group/StraightLineProgram.lean), [FaberKrahn.lean](Analysis/Sobolev/FaberKrahn.lean), [SzegedyWalk.lean](Quantum/Walk/SzegedyWalk.lean) | `babai_szemeredi_reachability`, `faber_krahn_dirichletFirstEig`, `discriminant_isHermitian` |

## Strict Layering & Hub Discipline

- **One-way layering ratchet (`scripts/check_foundations_layering.py`):** Modules under
  `Foundations/` MUST NOT add new imports into any `CslibFrontier.<Area>` outside `Foundations`,
  `Init`, and `Tactic`. Hoist shared dependencies into `Foundations/` (or import upstream
  `Cslib.*`) rather than importing downstream areas.
- **High-fan-in hubs:** `Data/List/Lookup.lean`, `Data/Finset/Expect.lean`,
  `Data/BitString/{Basic,Binary,List}.lean`, `Data/List/{Counting,Blocks}.lean`,
  `Data/Nat/PolynomialBound/{Exponential,Closure}.lean`, and
  `Analysis/SpecialFunctions/ExpBounds.lean` carry large rebuild cones (check live fan-out with
  [check_hub_impact.py](../../scripts/check_hub_impact.py)). Put new lemmas in topic leaves and
  keep `public import`s minimal.
- **Reuse Mathlib & `Cslib` first:** Prefer `Finset.prod_sub`, `MvPolynomial`, and existing
  `Foundations/Data/` helpers over hand-rolled inductions; return `ℕ∞` (`iInf`) for possibly
  infeasible infima (`Code.minDist`).

## Golden-Path Exemplars

- **Modular multi-file decomposition:**
  [SzemerediTrotter.lean](Combinatorics/Incidence/SzemerediTrotter.lean) (focused geometry,
  crossing-number, and incidence submodules).
- **Central theorem & representation parsimony (`#18835` / `#18890`):**
  [AlonTarsi.lean](Combinatorics/SimpleGraph/AlonTarsiGalvinAndThomassenChoosability/AlonTarsi.lean)
  (`#18731`, using `Finset.prod_sub`) and
  [BenderKnuth.lean](Combinatorics/SymmetricFunctions/BenderKnuthPieriRulesAndKostkaSchurBasis/BenderKnuth.lean)
  (`#18811`, direct tableau `benderKnuthSwap`).
- **`scoped grind` APIs:** [PlanarPlacement.lean](Combinatorics/Sunflowers/PlanarPlacement.lean),
  [BerlekampMassey.lean](Algebra/Polynomial/BerlekampMassey.lean).
