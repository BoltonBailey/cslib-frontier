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
# Shared Tail-Peel and Two-Tail Game Reductions for Threshold FHE

Scheme-agnostic outer-measure tail-peel helpers and two-tail union bound shared across threshold
FHE decryption-error games (BFV, BGV, and CKKS). Background: 1-round threshold decryption with
noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012,
BonehGennaroGoldfederJainKimRasmussenSahai2018].

* `toOuterMeasure_bind_tail_le`: single-stage tail-peel bound for `PMF.bind` on a clean event.
* `toOuterMeasure_map_true_le_of_clean`: last-stage `PMF.map` outer-measure bound when `fail`
  returns `false` on a clean event.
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

* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_bind_tail_le`: single-stage `PMF.bind` tail-peel
  bound.
* `Cslib.Crypto.RLWE.ThresholdFHE.toOuterMeasure_map_true_le_of_clean`: last-stage `PMF.map`
  outer-measure bound on a clean event.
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

/-- Single-stage tail-peel bound for `PMF.bind`: if `p` violates `good` with outer measure at
most `δ` and every `x` satisfying `good x` keeps `(k x).toOuterMeasure event ≤ err`, then
`(p.bind k).toOuterMeasure event ≤ (δ + err : ℝ≥0)`. -/
theorem toOuterMeasure_bind_tail_le {α β : Type*} (p : PMF α) (k : α → PMF β)
    (good : α → Prop) (event : Set β) {δ err : ℝ≥0}
    (hp : p.toOuterMeasure {x | ¬ good x} ≤ δ)
    (hk : ∀ x, good x → (k x).toOuterMeasure event ≤ err) :
    (p.bind k).toOuterMeasure event ≤ (δ + err : ℝ≥0) := by
  rw [ENNReal.coe_add]
  exact (PMF.toOuterMeasure_bind_le_add p k {x | ¬ good x} event (err : ℝ≥0∞)
    fun x _ hx => hk x (not_not.mp hx)).trans (add_le_add hp le_rfl)

/-- Last-stage outer-measure bound for `PMF.map`: if `fail x = false` whenever `good x` holds,
then `(p.map fail).toOuterMeasure {true} ≤ p.toOuterMeasure {x | ¬ good x}`. -/
theorem toOuterMeasure_map_true_le_of_clean {α : Type*} (p : PMF α)
    (good : α → Prop) (fail : α → Bool) (hclean : ∀ x, good x → fail x = false) :
    (p.map fail).toOuterMeasure {true} ≤ p.toOuterMeasure {x | ¬ good x} :=
  (PMF.toOuterMeasure_map_apply _ _ _).trans_le (MeasureTheory.OuterMeasure.mono _ fun x hx hg =>
    Bool.false_ne_true ((hclean x hg).symm.trans (Set.mem_singleton_iff.mp hx)))

/-- Arity-free 2-tail union bound for a two-stage error draw
`pE.bind fun e => pSm.map fun e_sm => fail e e_sm` returning `false` whenever both `goodE e` and
`goodSm e_sm` hold. -/
theorem succProbability_twoTail_le_of_clean {ε ζ : Type*} (pE : PMF ε) (pSm : PMF ζ)
    (goodE : ε → Prop) (goodSm : ζ → Prop) (fail : ε → ζ → Bool)
    (hclean : ∀ e e_sm, goodE e → goodSm e_sm → fail e e_sm = false)
    {δE δSm : ℝ≥0}
    (hE : pE.toOuterMeasure {e | ¬ goodE e} ≤ δE)
    (hSm : pSm.toOuterMeasure {e_sm | ¬ goodSm e_sm} ≤ δSm) :
    Game.succProbability (pE.bind fun e => pSm.map fun e_sm => fail e e_sm) ≤ δE + δSm :=
  Game.succProbability_le_of_toOuterMeasure_true_le
    (toOuterMeasure_bind_tail_le pE _ goodE {true} hE fun e he =>
      (toOuterMeasure_map_true_le_of_clean pSm goodSm _ (hclean e · he)).trans hSm)

end Cslib.Crypto.RLWE.ThresholdFHE
