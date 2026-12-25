/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.GapETH
public import CslibFrontier.Computability.Complexity.Problems.MaxTwoSAT
public import CslibFrontier.Computability.PCP.Approximation.MaxExactThreeSAT
import CslibFrontier.Computability.PCP.Approximation.Hastad.PerfectSatHardness
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# MAX 2-SAT is NP-hard to approximate beyond `55 / 56`

The ten-clause gadget of Garey, Johnson and Stockmeyer (`Cslib.Complexity.MaxTwoSAT.gadget`)
satisfies seven clauses when its source clause holds and six otherwise. It therefore transfers
gaps and not only satisfiability: if an assignment can satisfy at most the proportion `v` of the
clauses of a nonempty formula `φ` with three literals per clause, the formula of
`Cslib.Complexity.toMaxTwoSAT φ` has value exactly `(6 + v) / 10`. In terms of the unsatisfiability
value `CNF.unsatVal = 1 - v`, this is `Cslib.Complexity.unsatVal_formula_toMaxTwoSAT`.

The source is Håstad's hardness of MAX-E3SAT with perfect completeness
(`Cslib.Complexity.GapExactThreeSAT_seven_div_eight_add_npHard`): satisfiable formulas have value
`1` and the others value at most `7 / 8 + ε`. Their images have value at least `7 / 10` and at most
`11 / 16 + ε / 10`, and `(11 / 16) / (7 / 10) = 55 / 56`.

Gaps are stated with the promise problem `Cslib.Complexity.GapKSAT` at width two, whose instances
are formulas with at most two literals per clause, unweighted and counted with multiplicity.

The constant `55 / 56` is the one given by this gadget. It is not optimal: reductions from
three-variable parity equations give smaller ratios.

## Main results

* `Cslib.Complexity.unsatVal_formula_toMaxTwoSAT`: the exact value of the reduced formula.
* `Cslib.Complexity.polyTimeReducible_GapExactThreeSAT_GapKSAT`: the gap-preserving reduction from
  MAX-E3SAT to MAX 2-SAT.
* `Cslib.Complexity.GapKSAT_npHard`: for width at least two, completeness at most `7 / 10` and
  soundness above `11 / 16`, the gap problem is NP-hard.
* `Cslib.Complexity.P_eq_NP_of_maxTwoSAT_approx`: a polynomial-time `ρ`-approximation algorithm for
  MAX 2-SAT with `ρ > 55 / 56` gives `P = NP`.

## References

* [M. R. Garey, D. S. Johnson, L. Stockmeyer, *Some simplified NP-complete graph
  problems*][GareyJohnsonStockmeyer1976]
* [J. Håstad, *Some optimal inapproximability results*][Hastad2001]
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- Every clause is either falsified or satisfied. -/
private theorem countUnsat_add_countP_eval (φ : CNF ℕ) (σ : ℕ → Bool) :
    (φ.countUnsat σ : ℝ) + φ.countP (Clause.eval σ) = φ.length := by
  rw [add_comm]
  exact_mod_cast (List.length_eq_countP_add_countP (Clause.eval σ) (l := φ)).symm

/-- **The value of the reduced formula**: for a nonempty formula with three literals per clause,
the least proportion of falsified clauses goes from `u` to `(3 + u) / 10`. -/
theorem unsatVal_formula_toMaxTwoSAT {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) (hne : φ ≠ []) :
    (toMaxTwoSAT φ).formula.unsatVal = (3 + φ.unsatVal) / 10 := by
  have hn : (0 : ℝ) < φ.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hne)
  have hlen : ((toMaxTwoSAT φ).formula.length : ℝ) = 10 * φ.length := by
    exact_mod_cast length_formula_toMaxTwoSAT h3
  refine le_antisymm ?_ ((CNF.le_unsatVal_iff _).2 fun σ => ?_)
  · obtain ⟨τ, hτ⟩ := φ.exists_countUnsat_div_eq_unsatVal
    obtain ⟨σ, hσ⟩ := exists_countP_formula_toMaxTwoSAT_eq h3 τ
    refine (CNF.unsatVal_le _ σ).trans ?_
    rw [div_eq_iff hn.ne'] at hτ
    rw [hlen, div_le_iff₀ (by positivity)]
    cast_linarith [countUnsat_add_countP_eval φ τ,
      countUnsat_add_countP_eval (toMaxTwoSAT φ).formula σ]
  · have hσ := countP_formula_toMaxTwoSAT_le φ σ
    have hτ := (le_div_iff₀ hn).1 (φ.unsatVal_le fun v => σ (2 * v))
    rw [hlen, le_div_iff₀ (by positivity)]
    cast_linarith [countUnsat_add_countP_eval φ fun v => σ (2 * v),
      countUnsat_add_countP_eval (toMaxTwoSAT φ).formula σ]

/-- **MAX-E3SAT reduces to MAX 2-SAT, preserving the gap**: the gadget reduction `toMaxTwoSAT` maps
satisfiable formulas to formulas of value at least `7 / 10`, and formulas of value at most `s` to
formulas of value at most `(6 + s) / 10`. -/
theorem polyTimeReducible_GapExactThreeSAT_GapKSAT {s : ℝ} {P : GapKSATSpec} (hw : 2 ≤ P.width)
    (hc : P.completeness ≤ 7 / 10) (hs : (6 + s) / 10 ≤ P.soundness) :
    PromiseProblem.PolyTimeReducible encCNF encCNF (GapExactThreeSAT s) (GapKSAT P) := by
  have hs1 : s < 1 := by linarith [P.soundness_lt_completeness]
  have hwidth (φ : CNF ℕ) : ∀ c ∈ (toMaxTwoSAT φ).formula, c.length ≤ P.width :=
    fun c hc => (length_le_two_of_mem_formula_toMaxTwoSAT hc).trans hw
  refine ⟨fun φ => (toMaxTwoSAT φ).formula, by fun_prop, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [yes_GapExactThreeSAT] at hφ
    refine mem_yes_GapKSAT.2 ⟨hwidth φ, ?_⟩
    rcases eq_or_ne φ [] with rfl | hne
    · have h0 : (toMaxTwoSAT []).formula.unsatVal = 0 :=
        (CNF.unsatVal_eq_zero_iff _).2 ⟨fun _ => false, rfl⟩
      linarith
    · rw [unsatVal_formula_toMaxTwoSAT hφ.1 hne, (CNF.unsatVal_eq_zero_iff φ).2 hφ.2]
      linarith
  · obtain ⟨h3, hval⟩ := (mem_no_GapExactThreeSAT hs1).1 hφ
    have hne := List.ne_nil_of_length_pos (CNF.length_pos_of_unsatVal_pos (by linarith))
    refine mem_no_GapKSAT.2 ⟨hwidth φ, ?_⟩
    rw [unsatVal_formula_toMaxTwoSAT h3 hne]
    linarith

/-- **MAX 2-SAT is NP-hard to approximate**: for every `P : GapKSATSpec` of width at least two, with
completeness at most `7 / 10` and soundness above `11 / 16`, it is NP-hard to distinguish formulas
in which some assignment satisfies the proportion `P.completeness` of the clauses from those in
which every assignment satisfies at most the proportion `P.soundness`. The case `P.width = 2` is
MAX 2-SAT. The ratio of the two thresholds comes arbitrarily close to `55 / 56`. -/
theorem GapKSAT_npHard {P : GapKSATSpec} (hw : 2 ≤ P.width) (hc : P.completeness ≤ 7 / 10)
    (hs : 11 / 16 < P.soundness) : PromiseProblem.NPHard encCNF (GapKSAT P) := by
  have hsc := P.soundness_lt_completeness
  exact (GapExactThreeSAT_seven_div_eight_add_npHard (ε := 10 * (P.soundness - 11 / 16))
    (by linarith) (by linarith)).trans
      (polyTimeReducible_GapExactThreeSAT_GapKSAT hw hc (by linarith))

/-- **MAX 2-SAT has no polynomial-time approximation algorithm of ratio above `55 / 56` unless
`P = NP`.** If a polynomial-time algorithm `A` outputs, on every formula `φ` with at most two
literals per clause, a list of variables set to `true` satisfying at least
`ρ · (1 - unsatVal φ) · |φ|` clauses with `55 / 56 < ρ`, then `P = NP`. -/
theorem P_eq_NP_of_maxTwoSAT_approx {A : CNF ℕ → List ℕ} {ρ : ℝ} (hρ : 55 / 56 < ρ)
    (hA : ComputableInPolyTime A encCNF (encList encNat))
    (happrox : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 2) →
      ρ * (1 - φ.unsatVal) * φ.length ≤ φ.length - φ.countUnsat (fun v => decide (v ∈ A φ)))
    {β : Type} (enc : β ↪ List Bool) : P enc = NP enc := by
  obtain ⟨s, hs, hs'⟩ := exists_between
    (lt_min (by linarith) (by norm_num) : (11 / 16 : ℝ) < min (ρ * (7 / 10)) (7 / 10))
  obtain ⟨hsρ, hsc⟩ := lt_min_iff.1 hs'
  let P : GapKSATSpec := ⟨2, 7 / 10, s, by linarith, hsc, by norm_num⟩
  exact (GapKSAT_npHard (P := P) le_rfl le_rfl hs).P_eq_NP_of_mem_PromiseP
    (gapMax_restrict_mem_PromiseP_of_approx (by linarith) hsρ
      (by polytime) (unary_to_binary.comp (by polytime))
      (fun φ _ => CNF.unsatVal_le φ _)
      (fun _ _ hpos => CNF.length_pos_of_unsatVal_pos hpos) happrox) enc

end Cslib.Complexity
