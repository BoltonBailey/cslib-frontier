/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri, Sam Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Grothendieck.FactorNorm
public import CslibFrontier.Computability.Communication.Grothendieck.MarginComplexity
public import CslibFrontier.Computability.Communication.Grothendieck.RankOneGate

/-!
# Factorization Norm (`γ₂`), Margin Complexity, and Grothendieck Lower Bounds

Develops the factorization norm `γ₂` (`HasFactorNorm`, `gamma2Norm`) and margin complexity
(`marginComplexity`) for real matrices and two-party Boolean functions following
[LinialShraibman2009], together with:

1. Finite-dimensional Hilbert-space projection (`HasFactorNorm.of_innerProductSpace`, valid at
   `d = 0`, `Empty`, and `B = 0`) and closure under rank-one matrices, scaling, negation,
   addition, finite sums, transposition, submatrices, and Hadamard products.
2. Deterministic and public-coin communication upper bounds:
   `Protocol.hasFactorNorm_sqrt_leafCount` (`γ₂(signMatrix ℝ p.run) ≤ √(p.leafCount)`) and
   `PublicCoin.Solves.two_mul_mul_marginComplexity_le` (`2 * γ * mc(f) ≤ √(2 ^ c)`).
3. Grothendieck–discrepancy inequality following [LinialShraibman2009] via
   `Cslib.ForMathlib.Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm` (combining
   [Krivine1979]'s constant with [AlonNaor2006]'s factor-4 cut-norm bound) and
   `cutNorm_weighted_signMatrix_eq_discrepancy`.
4. Division-free bilinear and `L2Operator` (`‖M‖`) spectral lower bounds for `HasFactorNorm`,
   `gamma2Norm`, `marginComplexity`, and `ε`-approximations (valid uniformly at `0`, `Empty`,
   `d = 0`, and `B = 0`).
5. Unconditional instantiations for Hadamard matrices (`Matrix.IsHadamard`), mod-2 inner product
   `IP_n` (`dotProduct`), and quadratic forms `BitString.quadForm Q` across arbitrary cuts
   `(X, Xᶜ)`.
6. Unbounded-fanin `THR_W ∘ (Rank-1)` gates (`RealThrOfRankOneGate`, `IntThrOfRankOneGate`) with
   discrepancy, `IP_n`, and quadratic-form cut-rank lower bounds on their `ℓ₁` weight.

The primary text of [LinialShraibman2009] was not consulted for theorem-level locators; the
statements below are presented as self-contained formalizations in this library's exact models.

## Main definitions

- `Cslib.Communication.HasFactorNorm`: factorization-norm certificate `γ₂(F) ≤ B`.
- `Cslib.Communication.gamma2Norm`: the `γ₂` factorization norm `sInf {B | HasFactorNorm B F}`.
- `Cslib.Communication.marginComplexity`: margin complexity `mc(f)` of a Boolean function.
- `Cslib.Communication.RealThrOfRankOneGate`: real-weight `THR_W ∘ (Rank-1)` gate with margin.
- `Cslib.Communication.IntThrOfRankOneGate`: integer-weight `THR_W ∘ (Rank-1)` gate.

## Main results

- `Cslib.Communication.HasFactorNorm.of_innerProductSpace`
- `Cslib.Communication.Protocol.hasFactorNorm_sqrt_leafCount`
- `Cslib.Communication.PublicCoin.Solves.exists_hasFactorNorm`
- `Cslib.Communication.PublicCoin.Solves.two_mul_mul_marginComplexity_le`
- `Cslib.Communication.cutNorm_weighted_signMatrix_eq_discrepancy`
- `Cslib.Communication.margin_le_four_mul_krivineConstant_mul_discrepancy`
- `Cslib.Communication.one_le_four_mul_krivineConstant_mul_marginComplexity_mul_discrepancy`
- `Cslib.Communication.HasFactorNorm.mul_sqrt_card_le_l2_opNorm`
- `Cslib.Communication.sqrt_card_le_marginComplexity_mul_l2_opNorm`
- `Cslib.Communication.sqrt_two_pow_le_marginComplexity_dotProduct`
- `Cslib.Communication.PublicCoin.Solves.two_mul_mul_sqrt_two_pow_le_of_dotProduct`
- `Cslib.Communication.sqrt_two_pow_cutRank_le_marginComplexity_quadForm`
- `Cslib.Communication.IntThrOfRankOneGate.two_pow_le_weightL1_sq_dotProduct`
- `Cslib.Communication.IntThrOfRankOneGate.two_pow_cutRank_le_weightL1_sq_quadForm`

## References

- [A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels
  topologiques*][Grothendieck1953]
- [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*][Krivine1979]
- [N. Alon and A. Naor, *Approximating the Cut-Norm via Grothendieck's Inequality*][AlonNaor2006]
- [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
-/
