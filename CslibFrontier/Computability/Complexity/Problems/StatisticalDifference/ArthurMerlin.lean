/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Reducible
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
import CslibFrontier.Computability.Complexity.Classes.IP.Repetition
import CslibFrontier.Computability.Complexity.Classes.IP.Games.Oracle
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Guessing
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Tactic.ENNRealToReal

/-!
# An Arthur–Merlin protocol for languages reducing to Statistical Difference

This module provides an intermediate step toward `SZK ⊆ AM`: an Arthur–Merlin protocol for every
total language in `ReducibleToSD`
(`CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Reducible`). It is not the
containment for interactive statistical zero knowledge; the interactive `SZK` definition and the
Sahai–Vadhan completeness equivalence remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205).

After the private-coin guessing protocol of [Sahai and Vadhan, §3.3][SahaiVadhan2003], the verifier
samples one of two circuits and asks the prover to identify it. Its optimal acceptance probability
is `(1 + δ) / 2` for statistical distance `δ`. After polarization, two sequential rounds suffice.
The constant-query private-to-public coin simulation then gives an AM protocol for every language
reducing to Statistical Difference.

## Main results

* `Cslib.Complexity.reducibleToSD_subset_AM`: intermediate step placing every language in
  `ReducibleToSD` (reducing in polynomial time to `StatisticalDifference (2 / 3) (1 / 3)`) in `AM`.

## References

* [A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*,
  §3.3][SahaiVadhan2003]
* [S. Goldwasser and M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
-/

namespace Cslib.Complexity

open Cslib Cslib.Probability Circuits Circuits.Boolean Turing.MultiTapeTM
open scoped Cslib.Probability.PMF

namespace SDInstance

private noncomputable def round (x : SDInstance) := guessingRound x.message

private theorem round_queryBound (x : SDInstance) : x.round.IsQueryBounded 1 := by
  unfold round guessingRound ProbOracleComp.IsQueryBounded
  refine (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun b =>
    OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun m => ?_).mono
      (show 0 + (0 + 1) ≤ 1 by decide)
  rw [bind_pure_comp, OracleComp.isCostBounded_map_iff, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

private theorem two_rounds_queryBound (x : SDInstance) :
    (sequentialRepeat 2 x.round).IsQueryBounded 2 := by
  rw [sequentialRepeat_eq_iterate]
  refine OracleComp.IsCostBounded.iterate (c := 1) (fun b => ?_) 2 true
  cases b
  · exact .pure _ _
  · exact x.round_queryBound

end SDInstance

public section

variable {α : Type} {enc : α ↪ List Bool}

/-- Intermediate step toward `SZK ⊆ AM` (not the interactive `SZK` containment, which remains open
under [#3205](https://github.com/cslib-community/cslib-frontier/issues/3205)): every total language
polynomial-time reducible to `StatisticalDifference (2 / 3) (1 / 3)` admits a public-coin
Arthur–Merlin protocol.

Built after the private-coin guessing protocol of [Sahai and Vadhan, §3.3][SahaiVadhan2003],
polarized to thresholds `15 / 16` and `1 / 16`, repeated twice, and converted to public coins via
Goldwasser–Sipser simulation. -/
theorem reducibleToSD_subset_AM : ReducibleToSD enc ⊆ AM enc := by
  intro A hA
  obtain ⟨f, hf, hyes, hno⟩ :=
    (mem_PromiseReducibleToSD_iff_polyTimeReducible (hi := 15 / 16) (lo := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hA
  rw [← IPQueryBounded_eq_AM enc (q := 2) (by decide)]
  refine ⟨fun a => sequentialRepeat 2 (f a).round,
    ((isOraclePPTOn_sequentialRepeat (isOraclePPTOn_guessingRound SDInstance.isPPTOn_message)
      2).preprocess hf), fun a => (f a).two_rounds_queryBound, ?_⟩
  constructor
  · intro a ha
    have hd := mem_yes_statisticalDifference.mp (hyes ha)
    refine ⟨(f a).best, le_trans ?_ (le_acceptProb_sequentialRepeat (c := 15 / 16)
      (f a).best (fun s => ?_) 2)⟩
    · simp (discharger := norm_num) only [← ENNReal.coe_ofNat, ← ENNReal.coe_div,
        ← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_pow,
        NNReal.coe_div, NNReal.coe_ofNat]
      norm_num
    · cases s
      have : acceptProb (f a).round (f a).best ≠ ⊤ := PMF.apply_ne_top _ _
      ennreal_to_real
      rw [SDInstance.round, SDInstance.round_probability_best]
      linarith
  · intro a ha P
    have hd := (mem_no_statisticalDifference (by norm_num : (1 / 16 : ℝ) < 15 / 16)).mp (hno ha)
    refine (acceptProb_sequentialRepeat_le (ε := 17 / 32) (fun Q => ?_) 2 P).trans ?_
    · refine ((f a).round_probability_le Q).trans ?_
      ennreal_to_real
      linarith [ENNReal.toReal_ofReal (f a).distance_nonneg]
    · simp (discharger := norm_num) only [← ENNReal.coe_ofNat, ← ENNReal.coe_one,
        ← ENNReal.coe_div, ← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one]
      norm_num

end

end Cslib.Complexity
