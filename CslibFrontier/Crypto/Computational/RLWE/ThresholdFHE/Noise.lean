/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.BindFailure

/-!
# Shared Two-Tail Game Reduction for Threshold FHE

Scheme-agnostic two-tail union bound shared across threshold FHE decryption-error games (BFV, BGV,
and CKKS). Background: 1-round threshold decryption with noise smudging
[AsharovJainLopezAltTromerVaikuntanathanWichs2012,
BonehGennaroGoldfederJainKimRasmussenSahai2018].

* `succProbability_twoTail_le_of_clean`: bounds `Game.succProbability` of the two-stage error draw
  `pE.bind fun e => pSm.map fun e_sm => fail e e_sm` by `δE + δSm` whenever `fail e e_sm = false`
  on the intersection of the two clean events `goodE e` and `goodSm e_sm`. Composes cleanly with
  any number of outer key/share/randomness/mask stages via
  `Game.succProbability_bind_le_of_support`.

## Scope

* Independent of any concrete FHE scheme (BFV, BGV, or CKKS) and imports no scheme definitions or
  sub-Gaussian analysis; subset-restricted sub-Gaussian polynomial-family tails live in
  `CslibFrontier.Crypto.Computational.RLWE.SubGaussian`.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.succProbability_twoTail_le_of_clean`: arity-free 2-tail union
  bound for `pE.bind fun e => pSm.map fun e_sm => fail e e_sm`.

## References

Background references only.

* [Gilad Asharov, Abhishek Jain, Adriana López-Alt, Eran Tromer, Vinod Vaikuntanathan, and Daniel
  Wichs, *Multiparty Computation with Low Communication, Computation and Interaction via Threshold
  FHE*, Advances in Cryptology -- EUROCRYPT 2012, Lecture Notes in Computer Science, vol. 7237,
  pp. 483--501, Springer, 2012][AsharovJainLopezAltTromerVaikuntanathanWichs2012].
* [Dan Boneh, Rosario Gennaro, Steven Goldfeder, Aayush Jain, Sam Kim, Peter M. R. Rasmussen, and
  Amit Sahai, *Threshold Cryptosystems from Threshold Fully Homomorphic Encryption*, Advances in
  Cryptology -- CRYPTO 2018, Lecture Notes in Computer Science, vol. 10991, pp. 565--596,
  Springer, 2018][BonehGennaroGoldfederJainKimRasmussenSahai2018].
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-- Arity-free 2-tail union bound for a two-stage error draw
`pE.bind fun e => pSm.map fun e_sm => fail e e_sm` returning `false` whenever both `goodE e` and
`goodSm e_sm` hold. -/
theorem succProbability_twoTail_le_of_clean {ε ζ : Type*} (pE : PMF ε) (pSm : PMF ζ)
    (goodE : ε → Prop) (goodSm : ζ → Prop) (fail : ε → ζ → Bool)
    (hclean : ∀ e e_sm, goodE e → goodSm e_sm → fail e e_sm = false)
    {δE δSm : ℝ≥0}
    (hE : pE.toOuterMeasure {e | ¬ goodE e} ≤ δE)
    (hSm : pSm.toOuterMeasure {e_sm | ¬ goodSm e_sm} ≤ δSm) :
    Game.succProbability (pE.bind fun e => pSm.map fun e_sm => fail e e_sm) ≤ δE + δSm := by
  refine Game.succProbability_le_of_toOuterMeasure_true_le ?_
  rw [ENNReal.coe_add]
  refine (PMF.toOuterMeasure_bind_le_add pE _ {e | ¬ goodE e} {true} (δSm : ℝ≥0∞)
    fun e _ he => ?_).trans (add_le_add hE le_rfl)
  refine le_trans ?_ hSm
  rw [PMF.toOuterMeasure_map_apply]
  refine MeasureTheory.OuterMeasure.mono _ fun e_sm hesm hgood => ?_
  have htrue : fail e e_sm = true := by
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hesm
  rw [hclean e e_sm (not_not.mp he) hgood] at htrue
  exact Bool.false_ne_true htrue

end Cslib.Crypto.RLWE.ThresholdFHE
