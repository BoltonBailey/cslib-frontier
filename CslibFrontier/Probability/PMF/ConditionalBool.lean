/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Rare-bit avoidance for conditional Boolean distributions

For any joint discrete distribution `S : PMF (P × Bool)` and threshold `0 ≤ τ ≤ 1 / 2`, at most one
Boolean outcome can have conditional probability strictly below `τ` given each observation `p : P`,
so averaging over `p` bounds the probability of drawing a rare conditional bit by `τ`.

## Main results

* `Cslib.Probability.PMF.small_conditionalSnd_bool_le`: rare-bit tail bound for `PMF (P × Bool)`
  over an arbitrary observation type `P`.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- For any joint distribution `S : PMF (P × Bool)` and threshold `0 ≤ τ ≤ 1 / 2`, the probability
that a draw `(p, b) ~ S` lands on a conditional bit probability strictly below `τ` is at most
`τ`. No finiteness assumption on `P` is needed. -/
theorem small_conditionalSnd_bool_le {P : Type*} (S : PMF (P × Bool))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) :
    (S.toOuterMeasure {pa | (conditionalSnd S pa.1 pa.2).toReal < τ}).toReal ≤ τ := by
  nth_rw 1 [← bind_conditionalSnd S]
  refine ENNReal.toReal_le_of_le_ofReal hτ0 (toOuterMeasure_bind_le _ _ _ fun p => ?_)
  rw [PMF.toOuterMeasure_map_apply]
  ennreal_to_real
  simp only [toOuterMeasure_apply_toReal, Fintype.sum_bool, Set.mem_preimage, Set.mem_ofPred_eq]
  split_ifs <;> linarith [toReal_true_add_toReal_false (conditionalSnd S p)]

end Cslib.Probability.PMF
