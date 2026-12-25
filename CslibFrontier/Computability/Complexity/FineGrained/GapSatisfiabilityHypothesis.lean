/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedSatisfiabilityHypothesis
public import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.PCP.Approximation.WrappedDeBruijnSATGap
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.RealLog

/-!
# Fixed-power lower bounds for gap Max-3SAT

The wrapped de Bruijn verifier and arithmetic amplification give a polynomial-time SAT
reduction to gap Max-3SAT with nearly linear clause growth. Under deterministic or randomized
SH, the reduction rules out every positive exponent power below one in the output clause
count. The time bounds allow a polynomial factor in the actual encoding length.

## Main results

* `Cslib.Complexity.gapThreeSAT_power_lower_bounds_of_nearLinear_reduction`: the transfer
  for all subunit powers given a nearly linear clause bound.
* `Cslib.Complexity.gapThreeSAT_power_lower_bounds`: the bounds for the fixed gap from the
  wrapped de Bruijn reduction.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL PromiseProblem Turing.MultiTapeTM

private theorem gapThreeSAT_power_lower_bounds_of_clause_power_bound
    {f : CNF ℕ → CNF ℕ} {gap b p : ℝ} {K : ℕ}
    (hf : ComputableInPolyTime f encCNF encCNF)
    (hyes : Set.MapsTo f (ofSet SAT).yes (GapThreeSAT gap).yes)
    (hno : Set.MapsTo f (ofSet SAT).no (GapThreeSAT gap).no)
    (hsize : ∀ φ, let s : ℕ := φ.numVars + φ.length + φ.vars.length
      ((f φ).length + 1 : ℝ) ≤ (K + 1 : ℝ) * (s + 1 : ℝ) ^ b)
    (hb : 0 < b) (hp : 0 < p) (hsmall : b * p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT gap)
      encCNF ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT gap)
      encCNF ErrorModel.bounded List.length p) := by
  refine ⟨?_, ?_⟩
  · intro hSH h
    exact hSH _ (mul_pos hb hp) hsmall (solvesWithErrorInPowerExpTime_deterministic_iff.mp
      (h.of_polyTime_promiseReduction (A := ofSet SAT) hf hyes hno hsize hb.le hp.le))
  · intro hSH h
    exact hSH _ (mul_pos hb hp) hsmall
      (h.of_polyTime_promiseReduction (A := ofSet SAT) hf hyes hno hsize hb.le hp.le)

/-- For a polynomial-time SAT reduction to gap Max-3SAT with nearly linear clause growth,
every positive power below one transfers to a positive power below one on SAT. -/
theorem gapThreeSAT_power_lower_bounds_of_nearLinear_reduction
    {f : CNF ℕ → CNF ℕ} {C d : ℕ} {gap : ℝ}
    (hf : ComputableInPolyTime f encCNF encCNF)
    (hyes : Set.MapsTo f (ofSet SAT).yes (GapThreeSAT gap).yes)
    (hno : Set.MapsTo f (ofSet SAT).no (GapThreeSAT gap).no)
    (hlen : ∀ φ, let s : ℕ := φ.numVars + φ.length + φ.vars.length
      (f φ).length ≤ C * (s + 1) * (s.size + 1) ^ d)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT gap)
      encCNF ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT gap)
      encCNF ErrorModel.bounded List.length p) := by
  let μ (φ : CNF ℕ) := φ.numVars + φ.length + φ.vars.length
  obtain ⟨δ, hδ, hsmall⟩ :=
    exists_pos_add_mul_lt_one (b := 1) hp (by simpa only [one_mul] using hp')
  obtain ⟨D, hD, hlog⟩ := Nat.exists_size_add_one_pow_le_mul_rpow d hδ
  obtain ⟨K, hK⟩ := exists_nat_ge ((C + 1 : ℝ) * D)
  have hsize (φ : CNF ℕ) :
      ((f φ).length + 1 : ℝ) ≤ (K + 1 : ℝ) * (μ φ + 1 : ℝ) ^ (1 + δ) := by
    let s := μ φ
    have hnat : (f φ).length + 1 ≤ (C + 1) * (s + 1) * (s.size + 1) ^ d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      exact Nat.add_le_add (hlen φ) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    have hnat' : ((f φ).length + 1 : ℝ) ≤ (C + 1) * (s + 1) * ((s.size + 1 : ℕ) : ℝ) ^ d := by
      exact_mod_cast hnat
    have hK' : ((C + 1 : ℝ) * D) ≤ K + 1 := hK.trans (by linarith)
    real_log [hnat', hlog s, hK']
  exact gapThreeSAT_power_lower_bounds_of_clause_power_bound hf hyes hno hsize
    (by positivity) hp hsmall

/-- For the fixed Max-3SAT gap from the wrapped de Bruijn reduction, SH excludes deterministic
solvers and randomized SH excludes two-sided bounded-error solvers at every exponent
power strictly between zero and one in the clause count. -/
theorem gapThreeSAT_power_lower_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (SH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT (1 - 1 / (3 * 2 ^ 77)))
      encCNF ErrorModel.deterministic List.length p) ∧
    (rSH → ¬SolvesWithErrorInPowerExpTime (GapThreeSAT (1 - 1 / (3 * 2 ^ 77)))
      encCNF ErrorModel.bounded List.length p) := by
  obtain ⟨f, C, d, hf, hyes, hno, hlen⟩ := exists_nearLinear_clause_reduction_SAT_GapThreeSAT
  refine gapThreeSAT_power_lower_bounds_of_nearLinear_reduction (C := C) (d := d)
    hf hyes hno ?_ hp hp'
  intro φ
  let occurrences := φ.length + φ.vars.length
  let size := φ.numVars + φ.length + φ.vars.length
  change (f φ).length ≤ C * (size + 1) * (size.size + 1) ^ d
  have hsize : occurrences ≤ size := by omega
  exact (hlen φ).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left C (Nat.add_le_add_right hsize 1))
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le_size hsize) 1) d))

private example (h : SH) :
    ¬SolvesWithErrorInPowerExpTime (GapThreeSAT (1 - 1 / (3 * 2 ^ 77)))
      encCNF ErrorModel.deterministic List.length (1 / 2) :=
  (gapThreeSAT_power_lower_bounds (by norm_num) (by norm_num)).1 h

end Cslib.Complexity
