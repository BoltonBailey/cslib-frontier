/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.IP.Guessing
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.PolyTime
public import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# Single-round Statistical Difference guessing protocol

Shared single-round private-coin guessing game for an `SDInstance`: select one of the two circuits
with a fair secret bit `b`, sample its output distribution as a `List Bool`, and send it to the
prover [SahaiVadhan2003, §3.3].

Every prover succeeds with probability at most `(1 + x.distance) / 2`
(`SDInstance.round_probability_le`), and the deterministic stateless maximum-likelihood prover
`SDInstance.best` attains `(1 + x.distance) / 2` (`SDInstance.round_probability_best`).

## Main definitions

* `Cslib.Complexity.SDInstance.circuit`, `Cslib.Complexity.SDInstance.message`: single-round
  circuit selector and uniform-input output-word sampler.
* `Cslib.Complexity.SDInstance.bestGuess`, `Cslib.Complexity.SDInstance.best`: deterministic
  maximum-likelihood guess bit and stateless prover.

## Main results

* `Cslib.Complexity.SDInstance.eval_message`: `SDInstance.message` samples the output
  distribution of `SDInstance.circuit` as a bit list.
* `Cslib.Complexity.SDInstance.isPPTOn_message`: `SDInstance.message` is strict PPT.
* `Cslib.Complexity.SDInstance.round_probability_le`: single-round soundness at most
  `(1 + ENNReal.ofReal x.distance) / 2`.
* `Cslib.Complexity.SDInstance.round_probability_best`: single-round acceptance of
  `SDInstance.best` is `(1 + x.distance) / 2`.

## References

* [A. Sahai, S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*,
  §3.3][SahaiVadhan2003]
-/

public section

namespace Cslib.Complexity.SDInstance

open Cslib Cslib.Probability Circuits Circuits.Boolean Turing.MultiTapeTM
open scoped ENNReal Cslib.Probability.PMF

/-- Select the left (`false`) or right (`true`) circuit of an `SDInstance`. -/
def circuit (x : SDInstance) (b : Bool) : Circuit signature x.inputs x.outputs :=
  if b then x.right else x.left

@[simp] theorem circuit_false (x : SDInstance) : x.circuit false = x.left := by rfl

@[simp] theorem circuit_true (x : SDInstance) : x.circuit true = x.right := by rfl

theorem circuit_code (x : SDInstance) (b : Bool) :
    (x.circuit b).code = if b then x.right.code else x.left.code := by
  cases b <;> rfl

/-- Sample the output bit string of `x.circuit b` on a uniformly random input of length
`x.inputs`. -/
noncomputable def message (x : SDInstance) (b : Bool) : ProbComp (List Bool) :=
  evalCircuitOutputs (x.circuit b).code <$> BitString.sampleList x.inputs

theorem message_eq (x : SDInstance) (b : Bool) :
    x.message b = evalCircuitOutputs (x.circuit b).code <$> BitString.sampleList x.inputs := by rfl

/-- The law of `x.message b` is the output distribution of `x.circuit b` as bit lists. -/
theorem eval_message (x : SDInstance) (b : Bool) :
    ProbComp.eval (x.message b) = ((x.circuit b).outputDist interpretation).map List.ofFn := by
  rw [message, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
    Circuit.outputDist, PMF.map_comp, PMF.map_comp]
  congr 1 with r : 1
  exact evalCircuitOutputs_code _ r

/-- Sampling a single-round message from `(x, b)` is strict PPT. -/
theorem isPPTOn_message :
    IsPPTOn (encProd encSDInstance encBool) encBits (fun p => message p.1 p.2) := by
  have h := computableInPolyTime_parts (ComputableInPolyTime.fst encSDInstance encBool)
  have _ := h.fst'.fst'
  have _ := h.snd'.fst'
  have _ := h.snd'.snd'
  have _ : ComputableInPolyTime (fun p : SDInstance × Bool => (p.1.circuit p.2).code)
      (encProd encSDInstance encBool) encCode := by
    simp only [circuit_code]
    polytime
  simp only [message]
  realize_ppt

/-- Single-round soundness: every prover wins `guessingRound x.message` with probability at most
`(1 + ENNReal.ofReal x.distance) / 2`. -/
theorem round_probability_le (x : SDInstance) (P : Prover Unit) :
    acceptProb (guessingRound x.message) P ≤ (1 + ENNReal.ofReal x.distance) / 2 := by
  refine acceptProb_guessingRound_le (fun f hf => ?_) P
  set μ := ProbComp.eval (x.message true)
  set ν := ProbComp.eval (x.message false)
  have hcl : CloseTo μ ν (ENNReal.ofReal x.distance) := by
    simp only [μ, ν, eval_message, circuit_true, circuit_false]
    exact (closeTo_of_dist_le_ofReal (le_refl x.distance)).symm.map List.ofFn
  refine le_trans ?_ (add_le_add le_rfl (closeTo_iff_tsum_tsub_le.mp hcl))
  rw [← tsum_add]
  refine tsum_le_tsum fun m =>
    (mul_le_mul' (le_add_tsub : μ m ≤ ν m + (μ m - ν m)) le_rfl).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right zero_le (hf m))

/-- Maximum-likelihood guess of which circuit of `x` produced `m`. -/
noncomputable def bestGuess (x : SDInstance) (m : List Bool) : Bool :=
  let y := BitString.ofList x.outputs m
  decide ((x.left.outputDist interpretation y).toReal <
    (x.right.outputDist interpretation y).toReal)

/-- The deterministic stateless maximum-likelihood prover for `x`. -/
@[expose] noncomputable def best (x : SDInstance) : Prover Unit :=
  Prover.stateless fun q => [x.bestGuess q.2]

/-- Single-round completeness: `x.best` wins `guessingRound x.message` with probability
`(1 + x.distance) / 2`. -/
theorem round_probability_best (x : SDInstance) :
    (acceptProb (guessingRound x.message) x.best).toReal = (1 + x.distance) / 2 := by
  rw [acceptProb_guessingRound]
  simp only [eval_message, Probability.PMF.tsum_map_mul, tsum_fintype, circuit_false, circuit_true,
    ← Finset.sum_add_distrib]
  have hterm (y : BitString x.outputs) :
      x.left.outputDist interpretation y * x.best.guessProb x.best.init (List.ofFn y) false +
        x.right.outputDist interpretation y * x.best.guessProb x.best.init (List.ofFn y) true =
        max (x.left.outputDist interpretation y) (x.right.outputDist interpretation y) := by
    have hl : x.left.outputDist interpretation y ≠ ⊤ := PMF.apply_ne_top _ _
    have hr : x.right.outputDist interpretation y ≠ ⊤ := PMF.apply_ne_top _ _
    by_cases h : (x.left.outputDist interpretation y).toReal <
        (x.right.outputDist interpretation y).toReal
    · have hle : x.left.outputDist interpretation y ≤ x.right.outputDist interpretation y :=
        (ENNReal.toReal_le_toReal hl hr).mp h.le
      simp [Prover.guessProb, best, Prover.stateless, bestGuess, BitString.ofList_ofFn, h,
        max_eq_right hle, StateT.run]
    · have hle : x.right.outputDist interpretation y ≤ x.left.outputDist interpretation y :=
        (ENNReal.toReal_le_toReal hr hl).mp (le_of_not_gt h)
      simp [Prover.guessProb, best, Prover.stateless, bestGuess, BitString.ofList_ofFn, h,
        max_eq_left hle, StateT.run]
  simp_rw [hterm]
  rw [distance, ← Probability.PMF.sum_max_toReal]
  ennreal_to_real
  congr 1
  exact Finset.sum_congr rfl fun y _ =>
    ENNReal.toReal_max (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

end Cslib.Complexity.SDInstance
