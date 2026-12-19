/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization
import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit
import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Division.BitSize
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Truncated Polynomial Jets and Analytic Oracle Circuits

Plain-`import` client witnesses exercising `Cslib.Circuits.Arithmetic.JetAnalyticCircuit` over `ℚ`:

* Truncated geometric inversion `invTrunc 3 (1 - X 0) = 1 + X 0 + X 0 ^ 2 + X 0 ^ 3` and its
  `mulTrunc` inverse check.
* Truncated exponential `expTrunc 2 (X 0 + X 1)` multiplicative addition law and expansion.
* Fractional power `powOneAddTrunc 2 (1 / 2) (X 0) = 1 + (1 / 2) • X 0 + (-1 / 8) • X 0 ^ 2`
  whose degree-`2` truncated square equals `1 + X 0`, plus the `expTrunc`/`logOneAddTrunc` inverse
  identity.
* Concrete origin-well-formed `JetAnalyticCircuit ℚ (Fin 2)` witnesses for `(1 + x₀) / (1 - x₁)`
  and `exp(x₀) * (1 + x₁) ^ (1 / 2)`, checking `IsOriginWellFormed`, gate counts, depth, and
  `evalJet_trunc_mono` (`D₁ = 1 ≤ 2 = D₂`).
* Negative ill-formed witness `1 / x₀` failing `IsOriginRegular` and `IsOriginWellFormed 2`.
* Exact `ofSPCircuit` simulation check on a concrete `SPCircuit ℚ 2` (both faithful at `D = 2` and
  truncated at `D = 1`), plus a constant `σ = Empty` circuit witness.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.JetAnalyticCircuit

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Section 1: Concrete Jet Algebra and Analytic Oracle Witnesses over `ℚ` -/

private theorem truncateTotalDegree_X_pow_le {σ : Type*} (D k : ℕ) (hk : k ≤ D) (x : σ) :
    truncateTotalDegree D (X x ^ k : MvPolynomial σ ℚ) = X x ^ k :=
  truncateTotalDegree_eq_self ((totalDegree_X_pow x k).trans_le hk)

/-- Truncated geometric inverse of `1 - X 0` up to degree `3` is `1 + X 0 + X 0 ^ 2 + X 0 ^ 3`. -/
theorem invTrunc_one_sub_X_deg3 :
    invTrunc 3 (1 - X 0 : MvPolynomial (Fin 1) ℚ) = 1 + X 0 + X 0 ^ 2 + X 0 ^ 3 := by
  have hreg : IsOriginRegular (1 - X 0 : MvPolynomial (Fin 1) ℚ) := by
    rw [isOriginRegular_iff_ne_zero, map_sub, map_one, MvPolynomial.constantCoeff_X, sub_zero]
    exact one_ne_zero
  have hdeg : (1 + X 0 + X 0 ^ 2 + X 0 ^ 3 : MvPolynomial (Fin 1) ℚ).totalDegree ≤ 3 := by
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_X_pow]))
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_X_pow]; omega))
    exact (totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_X]; omega))
  have hmul : mulTrunc 3 (1 - X 0 : MvPolynomial (Fin 1) ℚ) (1 + X 0 + X 0 ^ 2 + X 0 ^ 3) = 1 := by
    rw [mulTrunc_def]
    have halg : (1 - X 0 : MvPolynomial (Fin 1) ℚ) * (1 + X 0 + X 0 ^ 2 + X 0 ^ 3) =
        1 - X 0 ^ 4 := by ring
    rw [halg]
    have hsub := map_sub (truncateTotalDegreeₗ (V := Fin 1) (R := ℚ) 3) 1 (X 0 ^ 4)
    simp only [truncateTotalDegreeₗ_apply, truncateTotalDegree_one] at hsub
    rw [hsub, ← powTrunc_def, powTrunc_eq_zero_of_hasZeroConst (hasZeroConst_X 0) (by omega),
      sub_zero]
  exact (eq_invTrunc_of_mulTrunc_eq_one hreg hdeg hmul).symm

/-- Direct `mulTrunc` verification for `invTrunc 3 (1 - X 0)`. -/
theorem mulTrunc_one_sub_X_deg3 :
    mulTrunc 3 (1 - X 0 : MvPolynomial (Fin 1) ℚ) (1 + X 0 + X 0 ^ 2 + X 0 ^ 3) = 1 := by
  rw [← invTrunc_one_sub_X_deg3]
  refine mulTrunc_invTrunc_self 3 ?_
  rw [isOriginRegular_iff_ne_zero, map_sub, map_one, MvPolynomial.constantCoeff_X, sub_zero]
  exact one_ne_zero

/-- Explicit degree-`2` exponential jet of `X 0`. -/
theorem expTrunc_deg2_X0 :
    expTrunc 2 (X 0 : MvPolynomial (Fin 2) ℚ) = 1 + X 0 + (1 / 2 : ℚ) • X 0 ^ 2 := by
  rw [expTrunc_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    powTrunc_zero, powTrunc_one, powTrunc_def,
    truncateTotalDegree_X_of_pos (by omega : 1 ≤ 2), truncateTotalDegree_X_pow_le 2 2 le_rfl]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    inv_one, one_smul, one_div]

/-- Multiplicative addition identity for `expTrunc 2 (X 0 + X 1)`. -/
theorem expTrunc_deg2_add :
    expTrunc 2 (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) =
      mulTrunc 2 (expTrunc 2 (X 0)) (expTrunc 2 (X 1)) :=
  expTrunc_add 2 (hasZeroConst_X 0) (hasZeroConst_X 1)

/-- Explicit degree-`2` binomial jet `(1 + X 0) ^ (1 / 2)`. -/
theorem powOneAddTrunc_half_deg2 :
    powOneAddTrunc 2 (1 / 2 : ℚ) (X 0 : MvPolynomial (Fin 1) ℚ) =
      1 + (1 / 2 : ℚ) • X 0 + (-1 / 8 : ℚ) • X 0 ^ 2 := by
  rw [powOneAddTrunc_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2 : genBinom (1 / 2 : ℚ) 2 = -1 / 8 := by
    rw [genBinom_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  rw [genBinom_zero, genBinom_one, h2, powTrunc_zero, powTrunc_one, one_smul, powTrunc_def,
    truncateTotalDegree_X_of_pos (by omega : 1 ≤ 2), truncateTotalDegree_X_pow_le 2 2 le_rfl]

/-- Squaring `(1 + X 0) ^ (1 / 2)` in the degree-`2` jet ring yields `1 + X 0`. -/
theorem mulTrunc_powOneAddTrunc_half_sq :
    mulTrunc 2 (powOneAddTrunc 2 (1 / 2 : ℚ) (X 0 : MvPolynomial (Fin 1) ℚ))
      (powOneAddTrunc 2 (1 / 2 : ℚ) (X 0)) = 1 + X 0 := by
  rw [← powOneAddTrunc_add_exp 2 (1 / 2) (1 / 2) (hasZeroConst_X 0)]
  have hhalf : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num
  rw [hhalf, powOneAddTrunc_one_exp (by omega : 1 ≤ 2),
    truncateTotalDegree_X_of_pos (by omega : 1 ≤ 2)]

/-- `expTrunc 2 (logOneAddTrunc 2 (X 0)) = 1 + X 0`. -/
theorem expTrunc_logOneAddTrunc_deg2 :
    expTrunc 2 (logOneAddTrunc 2 (X 0 : MvPolynomial (Fin 1) ℚ)) = 1 + X 0 := by
  rw [expTrunc_logOneAddTrunc 2 (hasZeroConst_X 0),
    truncateTotalDegree_X_of_pos (by omega : 1 ≤ 2)]

/-! ### Section 2: Concrete `JetAnalyticCircuit` Witnesses -/

/-- Circuit computing `(1 + x₀) / (1 - x₁)` over `ℚ` in `5` nodes (`1` division, `0` oracles). -/
def ratCircuit : JetAnalyticCircuit ℚ (Fin 2) where
  numNodes := 5
  gates := fun k =>
    match k.val, k.isLt with
    | 0, _ => .var 0
    | 1, _ => .var 1
    | 2, _ => .sum 1 [(⟨0, by omega⟩, 1)]
    | 3, _ => .sum 1 [(⟨1, by omega⟩, -1)]
    | 4, _ => .regDiv ⟨2, by omega⟩ ⟨3, by omega⟩
  output := ⟨4, by omega⟩

private theorem ratCircuit_node0 (D : ℕ) :
    ratCircuit.evalJetNode D ⟨0, by decide⟩ = truncateTotalDegree D (X 0) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  exact JetAnalyticGate.evalJet_var D _ 0

private theorem ratCircuit_node1 (D : ℕ) :
    ratCircuit.evalJetNode D ⟨1, by decide⟩ = truncateTotalDegree D (X 1) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  exact JetAnalyticGate.evalJet_var D _ 1

private theorem ratCircuit_node2 (D : ℕ) :
    ratCircuit.evalJetNode D ⟨2, by decide⟩ = 1 + truncateTotalDegree D (X 0) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  change (JetAnalyticGate.sum (1 : ℚ) [(⟨0, by decide⟩, 1)]).evalJet D _ = _
  simp only [JetAnalyticGate.evalJet_sum, map_one, List.map_cons, List.map_nil, one_smul,
    List.sum_cons, List.sum_nil, add_zero, ratCircuit_node0]

private theorem ratCircuit_node3 (D : ℕ) :
    ratCircuit.evalJetNode D ⟨3, by decide⟩ = 1 - truncateTotalDegree D (X 1) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  change (JetAnalyticGate.sum (1 : ℚ) [(⟨1, by decide⟩, -1)]).evalJet D _ = _
  simp only [JetAnalyticGate.evalJet_sum, map_one, List.map_cons, List.map_nil, neg_smul, one_smul,
    List.sum_cons, List.sum_nil, add_zero, ratCircuit_node1, sub_eq_add_neg]

/-- `ratCircuit` is origin-well-formed, oracle-free, has `divCount = 1`, and `depth = 2`. -/
theorem ratCircuit_structure_and_wf :
    ratCircuit.IsOriginWellFormed 2 ∧
      ratCircuit.IsOracleFree ∧
      ratCircuit.divCount = 1 ∧
      ratCircuit.depth = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [JetAnalyticCircuit.isOriginWellFormed_iff]
    intro k
    fin_cases k
    · trivial
    · trivial
    · trivial
    · trivial
    · change IsOriginRegular (ratCircuit.evalJetNode 2 ⟨3, by decide⟩)
      rw [ratCircuit_node3, isOriginRegular_iff_ne_zero, map_sub, map_one,
        constantCoeff_truncateTotalDegree, MvPolynomial.constantCoeff_X, sub_zero]
      exact one_ne_zero
  · rw [JetAnalyticCircuit.isOracleFree_iff]
    intro k
    fin_cases k <;> simp [ratCircuit]
  · rw [JetAnalyticCircuit.divCount_eq]
    have hfilt :
        (Finset.univ.filter fun k : Fin ratCircuit.numNodes =>
            (ratCircuit.gates k).isRegDiv = true) = {⟨4, by decide⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases k <;> simp [ratCircuit]
    rw [hfilt, Finset.card_singleton]
  · rw [JetAnalyticCircuit.depth_eq]
    have hd0 : ratCircuit.nodeDepth ⟨0, by decide⟩ = 0 := by
      rw [JetAnalyticCircuit.nodeDepth_eq]
      exact JetAnalyticGate.depthStep_var _ 0
    have hd1 : ratCircuit.nodeDepth ⟨1, by decide⟩ = 0 := by
      rw [JetAnalyticCircuit.nodeDepth_eq]
      exact JetAnalyticGate.depthStep_var _ 1
    have hd2 : ratCircuit.nodeDepth ⟨2, by decide⟩ = 1 := by
      rw [JetAnalyticCircuit.nodeDepth_eq]
      change (JetAnalyticGate.sum (1 : ℚ) [(⟨0, by decide⟩, 1)]).depthStep _ = 1
      simp only [JetAnalyticGate.depthStep_sum, List.foldl_cons, List.foldl_nil, hd0, zero_add,
        Nat.max_eq_right (Nat.zero_le 1)]
    have hd3 : ratCircuit.nodeDepth ⟨3, by decide⟩ = 1 := by
      rw [JetAnalyticCircuit.nodeDepth_eq]
      change (JetAnalyticGate.sum (1 : ℚ) [(⟨1, by decide⟩, -1)]).depthStep _ = 1
      simp only [JetAnalyticGate.depthStep_sum, List.foldl_cons, List.foldl_nil, hd1, zero_add,
        Nat.max_eq_right (Nat.zero_le 1)]
    rw [JetAnalyticCircuit.nodeDepth_eq]
    change (JetAnalyticGate.regDiv ⟨2, by decide⟩ ⟨3, by decide⟩).depthStep _ = 2
    simp only [JetAnalyticGate.depthStep_regDiv, hd2, hd3, max_self]

/-- Exact degree-`1` jet evaluation of `ratCircuit` is `1 + X 0 + X 1`, matching truncation from
degree `2`. -/
theorem ratCircuit_evalJet_deg1_and_mono :
    ratCircuit.evalJet 1 = 1 + X 0 + X 1 ∧
      truncateTotalDegree 1 (ratCircuit.evalJet 2) = ratCircuit.evalJet 1 := by
  have h1 : ratCircuit.evalJet 1 = 1 + X 0 + X 1 := by
    rw [JetAnalyticCircuit.evalJet_eq, JetAnalyticCircuit.evalJetNode_eq]
    change (JetAnalyticGate.regDiv ⟨2, by decide⟩ ⟨3, by decide⟩).evalJet 1 _ = _
    rw [JetAnalyticGate.evalJet_regDiv, ratCircuit_node2, ratCircuit_node3,
      truncateTotalDegree_X_of_pos le_rfl, truncateTotalDegree_X_of_pos le_rfl]
    have hinv : invTrunc 1 (1 - X 1 : MvPolynomial (Fin 2) ℚ) = 1 + X 1 := by
      refine (eq_invTrunc_of_mulTrunc_eq_one ?_ ?_ ?_).symm
      · rw [isOriginRegular_iff_ne_zero, map_sub, map_one, MvPolynomial.constantCoeff_X, sub_zero]
        exact one_ne_zero
      · exact (totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_X]))
      · rw [mulTrunc_def, show (1 - X 1 : MvPolynomial (Fin 2) ℚ) * (1 + X 1) = 1 - X 1 ^ 2 by ring]
        have hsub := map_sub (truncateTotalDegreeₗ (V := Fin 2) (R := ℚ) 1) 1 (X 1 ^ 2)
        simp only [truncateTotalDegreeₗ_apply, truncateTotalDegree_one] at hsub
        rw [hsub, ← powTrunc_def, powTrunc_eq_zero_of_hasZeroConst (hasZeroConst_X 1) (by omega),
          sub_zero]
    rw [hinv, mulTrunc_def,
      show (1 + X 0 : MvPolynomial (Fin 2) ℚ) * (1 + X 1) = (1 + X 0 + X 1) + X 0 * X 1 by ring]
    have hadd := map_add (truncateTotalDegreeₗ (V := Fin 2) (R := ℚ) 1) (1 + X 0 + X 1) (X 0 * X 1)
    simp only [truncateTotalDegreeₗ_apply] at hadd
    rw [hadd]
    have hlow : truncateTotalDegree 1 (1 + X 0 + X 1 : MvPolynomial (Fin 2) ℚ) = 1 + X 0 + X 1 :=
      truncateTotalDegree_eq_self ((totalDegree_add _ _).trans
        (max_le ((totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_X])))
          (by rw [totalDegree_X])))
    have hhigh : truncateTotalDegree 1 (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      ext m
      rw [coeff_truncateTotalDegree, AddMonoidAlgebra.coeff_zero, zero_apply]
      split_ifs with hm
      · rw [show (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
            monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by simp [X], coeff_monomial]
        refine ite_eq_right fun h => ?_
        have hdeg : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree = 2 := by
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
        rw [← h] at hdeg
        omega
      · rfl
    rw [hlow, hhigh, add_zero]
  exact ⟨h1, ratCircuit.evalJet_trunc_mono (by omega : 1 ≤ 2) ratCircuit_structure_and_wf.1⟩

/-- Analytic oracle circuit computing `exp(x₀) * (1 + x₁) ^ (1 / 2)` over `ℚ`. -/
def analyticCircuit : JetAnalyticCircuit ℚ (Fin 2) where
  numNodes := 5
  gates := fun k =>
    match k.val, k.isLt with
    | 0, _ => .var 0
    | 1, _ => .var 1
    | 2, _ => .exp ⟨0, by omega⟩
    | 3, _ => .pow1p (1 / 2) ⟨1, by omega⟩
    | 4, _ => .mul ⟨2, by omega⟩ ⟨3, by omega⟩
  output := ⟨4, by omega⟩

private theorem analyticCircuit_node0 (D : ℕ) :
    analyticCircuit.evalJetNode D ⟨0, by decide⟩ = truncateTotalDegree D (X 0) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  exact JetAnalyticGate.evalJet_var D _ 0

private theorem analyticCircuit_node1 (D : ℕ) :
    analyticCircuit.evalJetNode D ⟨1, by decide⟩ = truncateTotalDegree D (X 1) := by
  rw [JetAnalyticCircuit.evalJetNode_eq]
  exact JetAnalyticGate.evalJet_var D _ 1

/-- `analyticCircuit` is origin-well-formed, division-free, has `analyticOracleCount = 2`, and
satisfies truncation monotonicity `D₁ = 1 ≤ 2 = D₂`. -/
theorem analyticCircuit_wf_counts_and_mono :
    analyticCircuit.IsOriginWellFormed 2 ∧
      analyticCircuit.IsDivFree ∧
      analyticCircuit.analyticOracleCount = 2 ∧
      truncateTotalDegree 1 (analyticCircuit.evalJet 2) = analyticCircuit.evalJet 1 := by
  have hwf : analyticCircuit.IsOriginWellFormed 2 := by
    rw [JetAnalyticCircuit.isOriginWellFormed_iff]
    intro k
    fin_cases k
    · trivial
    · trivial
    · change HasZeroConst (analyticCircuit.evalJetNode 2 ⟨0, by decide⟩)
      rw [analyticCircuit_node0, hasZeroConst_truncateTotalDegree_iff]
      exact hasZeroConst_X 0
    · change HasZeroConst (analyticCircuit.evalJetNode 2 ⟨1, by decide⟩)
      rw [analyticCircuit_node1, hasZeroConst_truncateTotalDegree_iff]
      exact hasZeroConst_X 1
    · dsimp only [analyticCircuit]
      rw [JetAnalyticGate.mul_eq]
      trivial
  have hdiv : analyticCircuit.IsDivFree := by
    rw [JetAnalyticCircuit.isDivFree_iff]
    intro k
    fin_cases k <;> simp [analyticCircuit]
  have hor : analyticCircuit.analyticOracleCount = 2 := by
    rw [JetAnalyticCircuit.analyticOracleCount_eq]
    have hfilt :
        (Finset.univ.filter fun k : Fin analyticCircuit.numNodes =>
            (analyticCircuit.gates k).isAnalyticOracle = true) =
          {⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases k <;> simp [analyticCircuit]
    rw [hfilt, Finset.card_pair (by decide)]
  exact ⟨hwf, hdiv, hor, analyticCircuit.evalJet_trunc_mono (by omega : 1 ≤ 2) hwf⟩

/-! ### Section 3: Negative Ill-Formed Witness, `ofSPCircuit` Bridge, and `σ = Empty` -/

/-- Ill-formed division circuit computing `1 / x₀`: denominator `X 0` vanishes at the origin. -/
def illFormedDivCircuit : JetAnalyticCircuit ℚ (Fin 1) where
  numNodes := 3
  gates := fun k =>
    match k.val, k.isLt with
    | 0, _ => .const 1
    | 1, _ => .var 0
    | 2, _ => .regDiv ⟨0, by omega⟩ ⟨1, by omega⟩
  output := ⟨2, by omega⟩

/-- `X 0` is not origin-regular, so `illFormedDivCircuit` fails `IsOriginWellFormed 2`. -/
theorem illFormedDivCircuit_not_wf :
    ¬ IsOriginRegular (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∧
      ¬ illFormedDivCircuit.IsOriginWellFormed 2 := by
  have hnot : ¬ IsOriginRegular (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) := by
    rw [isOriginRegular_iff_ne_zero, MvPolynomial.constantCoeff_X]
    exact not_not.mpr rfl
  refine ⟨hnot, fun hwf => ?_⟩
  have hk :=
    (JetAnalyticCircuit.isOriginWellFormed_iff 2 illFormedDivCircuit).mp hwf ⟨2, by decide⟩
  change IsOriginRegular (illFormedDivCircuit.evalJetNode 2 ⟨1, by decide⟩) at hk
  rw [JetAnalyticCircuit.evalJetNode_eq] at hk
  change IsOriginRegular ((JetAnalyticGate.var (0 : Fin 1)).evalJet 2 _) at hk
  rw [JetAnalyticGate.evalJet_var, isOriginRegular_truncateTotalDegree_iff] at hk
  exact hnot hk

/-- Sample unbounded fan-in circuit computing `x₀ * x₁ + x₀` over `ℚ`. -/
def sampleSPCircuit : SPCircuit ℚ 2 :=
  (SPFormula.add ![1, 1] ![SPFormula.mul ![.input 0, .input 1], .input 0]).toCircuit

/-- `ofSPCircuit sampleSPCircuit` is division-free, oracle-free, origin-well-formed, reproduces
`X 0 * X 1 + X 0` at degree `2`, and truncates it to `X 0` at degree `1`. -/
theorem ofSPCircuit_sample_witness :
    (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).IsDivFree ∧
      (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).IsOracleFree ∧
      (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).IsOriginWellFormed 2 ∧
      (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).evalJet 2 = X 0 * X 1 + X 0 ∧
      (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).evalJet 1 = X 0 := by
  have hpoly : sampleSPCircuit.polynomial = X 0 * X 1 + X 0 := by
    simp only [sampleSPCircuit, SPCircuit.polynomial_toCircuit, SPFormula.polynomial_add,
      SPFormula.polynomial_mul, SPFormula.polynomial_input, Fin.sum_univ_two, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
  have h2 : (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).evalJet 2 = X 0 * X 1 + X 0 := by
    rw [JetAnalyticCircuit.evalJet_ofSPCircuit, hpoly]
    refine truncateTotalDegree_eq_self ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])
    · rw [totalDegree_X]; omega
  have h1 : (JetAnalyticCircuit.ofSPCircuit sampleSPCircuit).evalJet 1 = X 0 := by
    rw [JetAnalyticCircuit.evalJet_ofSPCircuit, hpoly]
    have hadd := map_add (truncateTotalDegreeₗ (V := Fin 2) (R := ℚ) 1) (X 0 * X 1) (X 0)
    simp only [truncateTotalDegreeₗ_apply, truncateTotalDegree_X_of_pos le_rfl] at hadd
    rw [hadd]
    have hhigh : truncateTotalDegree 1 (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
      ext m
      rw [coeff_truncateTotalDegree, AddMonoidAlgebra.coeff_zero, zero_apply]
      split_ifs with hm
      · rw [show (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
            monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by simp [X], coeff_monomial]
        refine ite_eq_right fun h => ?_
        have hdeg : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).degree = 2 := by
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
        rw [← h] at hdeg
        omega
      · rfl
    rw [hhigh, zero_add]
  exact ⟨JetAnalyticCircuit.isDivFree_ofSPCircuit _,
    JetAnalyticCircuit.isOracleFree_ofSPCircuit _,
    JetAnalyticCircuit.isOriginWellFormed_ofSPCircuit 2 _, h2, h1⟩

/-- Constant circuit over `σ = Empty` evaluating to `C 7` at degree `0`. -/
def emptyVarCircuit : JetAnalyticCircuit ℚ Empty where
  numNodes := 1
  gates := fun _ => .const 7
  output := ⟨0, by omega⟩

/-- Witness for `emptyVarCircuit` over `σ = Empty`. -/
theorem emptyVarCircuit_witness :
    emptyVarCircuit.IsOriginWellFormed 0 ∧
      emptyVarCircuit.IsDivFree ∧
      emptyVarCircuit.IsOracleFree ∧
      emptyVarCircuit.evalJet 0 = MvPolynomial.C (7 : ℚ) := by
  have hdiv : emptyVarCircuit.IsDivFree := by
    rw [JetAnalyticCircuit.isDivFree_iff]
    intro k
    exact JetAnalyticGate.isRegDiv_const 7
  have hor : emptyVarCircuit.IsOracleFree := by
    rw [JetAnalyticCircuit.isOracleFree_iff]
    intro k
    exact JetAnalyticGate.isAnalyticOracle_const 7
  have heval : emptyVarCircuit.evalJet 0 = MvPolynomial.C (7 : ℚ) := by
    rw [JetAnalyticCircuit.evalJet_eq, JetAnalyticCircuit.evalJetNode_eq]
    exact JetAnalyticGate.evalJet_const 0 _ 7
  exact ⟨JetAnalyticCircuit.isOriginWellFormed_of_isDivFree_of_isOracleFree 0 hdiv hor,
    hdiv, hor, heval⟩

/-! ### Section 4: Standard-Axiom Guards -/

end CslibFrontierTests.JetAnalyticCircuit

namespace CslibFrontierTests.ArithmeticDivisionElimination

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial Turing.MultiTapeTM

/-! ### Concrete witnesses for division circuits, Strassen elimination, and rational-division KI -/

private theorem isDivValid_gate {F : Type} [Field F] {n g : ℕ}
    {p : Program (arithDivSignature F) n g} (hp : p.IsDivisionValid)
    {line : Line (arithDivSignature F) n g}
    (hl : ∀ ws : Fin 2 → Wire n g, line = ⟨.div, ws⟩ →
      p.trace (arithDivRatInterpretation F n) (ratVar F n) (ws 1) ≠ 0) :
    (p.gate line).IsDivisionValid :=
  (Program.isDivisionValid_gate_iff p line).mpr ⟨hp, hl⟩

private theorem isDivValid_empty {F : Type} [Field F] {n : ℕ} :
    (Program.empty : Program (arithDivSignature F) n 0).IsDivisionValid :=
  fun k => k.elim0

private theorem alg_ne_zero {F : Type} [Field F] {n : ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P ≠ 0) :
    algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) P ≠ 0 :=
  fun h0 => hP (IsFractionRing.injective (MvPolynomial (Fin n) F)
    (FractionRing (MvPolynomial (Fin n) F)) (by rwa [map_zero]))

/-- Single-gate circuit computing `X 0 / X 0` (singular at the origin, formally equal to `1`). -/
private def divSelfCircuit (F : Type) : Circuit (arithDivSignature F) 1 1 :=
  ⟨Program.empty.gate ⟨.div, ![.input 0, .input 0]⟩, ![.gate 0]⟩

private theorem divSelf_spec (F : Type) [Field F] :
    (divSelfCircuit F).IsDivisionValid ∧
      (divSelfCircuit F).rationalFunction 0 =
        algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F)) 1 := by
  have hX : ratVar F 1 0 ≠ 0 := alg_ne_zero (X_ne_zero 0)
  refine ⟨isDivValid_gate isDivValid_empty fun ws hws => ?_, ?_⟩
  · cases hws; simpa [Program.trace_input] using hX
  · change (divSelfCircuit F).program.trace
      (arithDivRatInterpretation F 1) (ratVar F 1) (.gate (Fin.last 0)) = _
    dsimp only [divSelfCircuit]
    rw [Program.trace_gate_last]
    simp [arithDivRatInterpretation, Program.trace_input, div_self hX]

/-- Five-gate circuit computing `(X 0 * X 0 + (-1)) / (X 0 + (-1))` (singular at `X 0 = 1`). -/
private def diffSqDivCircuit (F : Type) [One F] [Neg F] : Circuit (arithDivSignature F) 1 1 :=
  let p1 : Program (arithDivSignature F) 1 1 := Program.empty.gate ⟨.const (-1), Fin.elim0⟩
  let p2 : Program (arithDivSignature F) 1 2 := p1.gate ⟨.mul, ![.input 0, .input 0]⟩
  let p3 : Program (arithDivSignature F) 1 3 := p2.gate ⟨.add, ![.gate 1, .gate 0]⟩
  let p4 : Program (arithDivSignature F) 1 4 := p3.gate ⟨.add, ![.input 0, .gate 0]⟩
  let p5 : Program (arithDivSignature F) 1 5 := p4.gate ⟨.div, ![.gate 2, .gate 3]⟩
  ⟨p5, ![.gate 4]⟩

private theorem diffSqDiv_spec (F : Type) [Field F] :
    (diffSqDivCircuit F).IsDivisionValid ∧
      (diffSqDivCircuit F).rationalFunction 0 =
        algebraMap (MvPolynomial (Fin 1) F) (FractionRing (MvPolynomial (Fin 1) F)) (X 0 + 1) := by
  let I := arithDivRatInterpretation F 1
  let v := ratVar F 1
  let p1 : Program (arithDivSignature F) 1 1 := Program.empty.gate ⟨.const (-1), Fin.elim0⟩
  let p2 : Program (arithDivSignature F) 1 2 := p1.gate ⟨.mul, ![.input 0, .input 0]⟩
  let p3 : Program (arithDivSignature F) 1 3 := p2.gate ⟨.add, ![.gate 1, .gate 0]⟩
  let p4 : Program (arithDivSignature F) 1 4 := p3.gate ⟨.add, ![.input 0, .gate 0]⟩
  have ht1 : p1.trace I v (.gate 0) = -1 := by
    change p1.trace I v (.gate (Fin.last 0)) = -1
    rw [Program.trace_gate_last]; simp [I, arithDivRatInterpretation]
  have ht2_0 : p2.trace I v (.gate 0) = -1 := by
    change p2.trace I v (Wire.gate 0).castSucc = -1
    rw [Program.trace_gate_castSucc, ht1]
  have ht2_1 : p2.trace I v (.gate 1) = v 0 * v 0 := by
    change p2.trace I v (.gate (Fin.last 1)) = _
    rw [Program.trace_gate_last]; simp [I, arithDivRatInterpretation, Program.trace_input]
  have ht3_0 : p3.trace I v (.gate 0) = -1 := by
    change p3.trace I v (Wire.gate 0).castSucc = -1
    rw [Program.trace_gate_castSucc, ht2_0]
  have ht3_2 : p3.trace I v (.gate 2) = v 0 * v 0 + -1 := by
    change p3.trace I v (.gate (Fin.last 2)) = _
    rw [Program.trace_gate_last]
    change p2.trace I v (.gate 1) + p2.trace I v (.gate 0) = _
    rw [ht2_1, ht2_0]
  have ht4_2 : p4.trace I v (.gate 2) = v 0 * v 0 + -1 := by
    change p4.trace I v (Wire.gate 2).castSucc = _
    rw [Program.trace_gate_castSucc, ht3_2]
  have ht4_3 : p4.trace I v (.gate 3) = v 0 + -1 := by
    change p4.trace I v (.gate (Fin.last 3)) = _
    rw [Program.trace_gate_last]
    change p3.trace I v (.input 0) + p3.trace I v (.gate 0) = _
    rw [Program.trace_input, ht3_0]
  have hden : v 0 + -1 ≠ 0 := by
    have hpoly : (X 0 - 1 : MvPolynomial (Fin 1) F) ≠ 0 := fun h0 => by
      have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → F)) h0
      simp at hev
    have heq : v 0 + -1 = algebraMap (MvPolynomial (Fin 1) F)
        (FractionRing (MvPolynomial (Fin 1) F)) (X 0 - 1) := by
      simp [v, ratVar, sub_eq_add_neg]
    rw [heq]; exact alg_ne_zero hpoly
  have hv1 : p1.IsDivisionValid := isDivValid_gate isDivValid_empty fun _ h => by cases h
  have hv2 : p2.IsDivisionValid := isDivValid_gate hv1 fun _ h => by cases h
  have hv3 : p3.IsDivisionValid := isDivValid_gate hv2 fun _ h => by cases h
  have hv4 : p4.IsDivisionValid := isDivValid_gate hv3 fun _ h => by cases h
  refine ⟨isDivValid_gate hv4 fun ws hws => ?_, ?_⟩
  · cases hws; change p4.trace I v (.gate 3) ≠ 0; rwa [ht4_3]
  · change (p4.gate ⟨.div, ![.gate 2, .gate 3]⟩).trace I v (.gate (Fin.last 4)) = _
    rw [Program.trace_gate_last]
    simp only [I, arithDivRatInterpretation, arithDivInterpretationWith_div,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change p4.trace I v (.gate 2) / p4.trace I v (.gate 3) = _
    rw [ht4_2, ht4_3, div_eq_iff hden, map_add, map_one]
    change v 0 * v 0 + -1 = (v 0 + 1) * (v 0 + -1)
    ring

private theorem totalDegree_X0_add_one_le {R : Type} [CommSemiring R] [Nontrivial R] :
    (X 0 + 1 : MvPolynomial (Fin 1) R).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (totalDegree_X 0).le (by simp))

/-- Boundary `d = 0`, origin-singular `X 0 / X 0 = 1` eliminated over `ZMod 3` (`2 ^ 1 < 3`) and
over `ℚ`. -/
example :
    (∃ c' : Circuit (arithSignature (ZMod 3)) 1 1,
      c'.size ≤ 152 ∧ c'.polynomial 0 = 1 ∧ MvPolynomial.eval ![0] (c'.polynomial 0) = 1) ∧
    (∃ c' : Circuit (arithSignature ℚ) 1 1,
      c'.size ≤ 152 ∧ c'.polynomial 0 = 1) := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hv3, hr3⟩ := divSelf_spec (ZMod 3)
  obtain ⟨c3, hs3, hc3⟩ := (divSelfCircuit (ZMod 3)).exists_divFree_of_fintype hv3 hr3
    (d := 0) (by simp) (by simp [divSelfCircuit, ZMod.card])
  obtain ⟨hvq, hrq⟩ := divSelf_spec ℚ
  obtain ⟨cq, hsq, hcq⟩ := (divSelfCircuit ℚ).exists_divFree_of_infinite hvq hrq
    (d := 0) (by simp)
  exact ⟨⟨c3, hs3, hc3, by simp [hc3]⟩, ⟨cq, hsq, hcq⟩⟩

/-- `(X 0 ^ 2 - 1) / (X 0 - 1) = X 0 + 1` eliminated over `ℚ` (evaluating to `2` at the removable
singularity `X 0 = 1`) and over `ZMod 37` (`2 ^ 5 = 32 < 37`). -/
example :
    (∃ c' : Circuit (arithSignature ℚ) 1 1,
      c'.size ≤ 1824 ∧ c'.polynomial 0 = X 0 + 1 ∧ MvPolynomial.eval ![1] (c'.polynomial 0) = 2) ∧
    (∃ c' : Circuit (arithSignature (ZMod 37)) 1 1,
      c'.size ≤ 1824 ∧ c'.polynomial 0 = X 0 + 1) := by
  have hp37 : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨hvq, hrq⟩ := diffSqDiv_spec ℚ
  obtain ⟨cq, hsq, hcq⟩ := (diffSqDivCircuit ℚ).exists_divFree_of_infinite hvq hrq
    (d := 1) totalDegree_X0_add_one_le
  obtain ⟨hv37, hr37⟩ := diffSqDiv_spec (ZMod 37)
  obtain ⟨c37, hs37, hc37⟩ := (diffSqDivCircuit (ZMod 37)).exists_divFree_of_fintype hv37 hr37
    (d := 1) totalDegree_X0_add_one_le (by simp [diffSqDivCircuit, ZMod.card])
  exact ⟨⟨cq, by simpa [diffSqDivCircuit] using hsq, hcq, by simp [hcq]; norm_num⟩,
    ⟨c37, by simpa [diffSqDivCircuit] using hs37, hc37⟩⟩

/-- Boundary `n = 0`: `(1 / 2) / (1 / 3) = 3 / 2` over `ℚ` clears to nonzero-denominator integer
circuits `N, D` of size at most `13` satisfying `2 * N = 3 * D`. -/
example :
    ∃ N D : Circuit (arithSignature ℤ) 0 1,
      N.size ≤ 13 ∧ D.size ≤ 13 ∧ D.polynomial 0 ≠ 0 ∧
      2 * N.polynomial 0 = 3 * D.polynomial 0 := by
  let I := arithDivRatInterpretation ℚ 0
  let v := ratVar ℚ 0
  let emb := algebraMap (MvPolynomial (Fin 0) ℚ) (FractionRing (MvPolynomial (Fin 0) ℚ))
  let p1 : Program (arithDivSignature ℚ) 0 1 := Program.empty.gate ⟨.const (1 / 2), Fin.elim0⟩
  let p2 : Program (arithDivSignature ℚ) 0 2 := p1.gate ⟨.const (1 / 3), Fin.elim0⟩
  let c : Circuit (arithDivSignature ℚ) 0 1 := ⟨p2.gate ⟨.div, ![.gate 0, .gate 1]⟩, ![.gate 2]⟩
  have ht1 : p1.trace I v (.gate 0) = emb (C (1 / 2 : ℚ)) := by
    change p1.trace I v (.gate (Fin.last 0)) = _
    rw [Program.trace_gate_last]; simp [I, arithDivRatInterpretation, emb]
  have ht2_0 : p2.trace I v (.gate 0) = emb (C (1 / 2 : ℚ)) := by
    change p2.trace I v (Wire.gate 0).castSucc = _
    rw [Program.trace_gate_castSucc, ht1]
  have ht2_1 : p2.trace I v (.gate 1) = emb (C (1 / 3 : ℚ)) := by
    change p2.trace I v (.gate (Fin.last 1)) = _
    rw [Program.trace_gate_last]; simp [I, arithDivRatInterpretation, emb]
  have hthird : emb (C (1 / 3 : ℚ)) ≠ 0 := alg_ne_zero (by simp)
  have hv : c.IsDivisionValid :=
    isDivValid_gate (isDivValid_gate (isDivValid_gate isDivValid_empty fun _ h => by cases h)
      fun _ h => by cases h) fun ws hws => by
        cases hws; change p2.trace I v (.gate 1) ≠ 0; rwa [ht2_1]
  have hc : c.rationalFunction 0 = emb (C (3 / 2 : ℚ)) := by
    change (p2.gate ⟨.div, ![.gate 0, .gate 1]⟩).trace I v (.gate (Fin.last 2)) = _
    rw [Program.trace_gate_last]
    simp only [I, arithDivRatInterpretation, arithDivInterpretationWith_div,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change p2.trace I v (.gate 0) / p2.trace I v (.gate 1) = _
    rw [ht2_0, ht2_1, div_eq_iff hthird, ← map_mul, ← C_mul]
    norm_num
  obtain ⟨N, D, hNs, hDs, -, -, hDne, hrat, -, -⟩ := c.exists_intNumDen_of_ratDiv hv
  let φ := (algebraMap (MvPolynomial (Fin 0) ℚ) (FractionRing (MvPolynomial (Fin 0) ℚ))).comp
    (MvPolynomial.map (Int.castRingHom ℚ))
  have hinj : Function.Injective φ :=
    (IsFractionRing.injective (MvPolynomial (Fin 0) ℚ)
      (FractionRing (MvPolynomial (Fin 0) ℚ))).comp
      (MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
  have hD' : φ (D.polynomial 0) ≠ 0 := fun h0 => hDne (hinj (by rwa [map_zero]))
  have hmul : φ (N.polynomial 0) = emb (C (3 / 2 : ℚ)) * φ (D.polynomial 0) :=
    (div_eq_iff hD').mp (hrat.trans hc)
  refine ⟨N, D, hNs, hDs, hDne, hinj ?_⟩
  rw [map_mul, map_mul, map_ofNat, map_ofNat, hmul]
  have h23 : (2 : FractionRing (MvPolynomial (Fin 0) ℚ)) * emb (C (3 / 2 : ℚ)) = 3 := by
    rw [show (2 : FractionRing (MvPolynomial (Fin 0) ℚ)) = emb (C (2 : ℚ)) by
        rw [map_ofNat, map_ofNat],
      ← map_mul, ← C_mul, show (2 : ℚ) * (3 / 2) = 3 by norm_num, map_ofNat, map_ofNat]
  rw [← mul_assoc, h23]

/-- Negative `IsDivisionValid` witness: an unreachable `0 / 0` gate invalidates the circuit even
when the output wire reads only `const 1` (so `rationalFunction 0 = 1`). -/
example :
    ∃ c : Circuit (arithDivSignature ℚ) 0 1,
      c.rationalFunction 0 = 1 ∧ ¬ c.IsDivisionValid := by
  let p1 : Program (arithDivSignature ℚ) 0 1 := Program.empty.gate ⟨.const 0, Fin.elim0⟩
  let p2 : Program (arithDivSignature ℚ) 0 2 := p1.gate ⟨.const 1, Fin.elim0⟩
  let p3 : Program (arithDivSignature ℚ) 0 3 := p2.gate ⟨.div, ![.gate 0, .gate 0]⟩
  refine ⟨⟨p3, ![.gate 1]⟩, ?_, fun hv => ?_⟩
  · change p3.trace (arithDivRatInterpretation ℚ 0) (ratVar ℚ 0)
      (Wire.gate (Fin.last 1)).castSucc = 1
    rw [Program.trace_gate_castSucc, Program.trace_gate_last]
    simp [arithDivRatInterpretation]
  · have hne := hv (Fin.last 2) (fun s => (![Wire.gate 0, Wire.gate 0] s).castSucc)
      (by rw [Program.lines_gate_last]; rfl)
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hne
    have h0 : p2.trace (arithDivRatInterpretation ℚ 0) (ratVar ℚ 0) (.gate 0) = 0 := by
      change p2.trace _ _ (Wire.gate (Fin.last 0)).castSucc = 0
      rw [Program.trace_gate_castSucc, Program.trace_gate_last]
      simp [arithDivRatInterpretation]
    exact hne h0

/-- Encoding tag distinction, concrete `HasPolyBitSizeRatDivCircuits` witness via a genuine division
circuit (giving `HasSubexpBitSizeRatDivCircuits` and `VP ℚ` via `VPDiv_eq_VP`), and compatibility
of `HasPolyBitSizeIntCircuits.toRatDiv` and `HasSubexpBitSizeIntCircuits.toRatDiv` with
`permFamily`. -/
example :
    (ArithDivOp.encoding encRat .div).head? = some false ∧
    (ArithDivOp.encoding encRat .add).head? = some true ∧
    ArithDivOp.encoding encRat .div ≠ ArithDivOp.encoding encRat .add ∧
    let f : PolynomialFamily ℚ := { vars := fun _ => 1, poly := fun _ => X 0 + 1 }
    f.HasPolyBitSizeRatDivCircuits ∧ f.HasSubexpBitSizeRatDivCircuits ∧ f ∈ VP ℚ ∧
    (¬ (permFamily ℚ).HasPolyBitSizeRatDivCircuits →
      ¬ (permFamily ℤ).HasPolyBitSizeIntCircuits) ∧
    (¬ (permFamily ℚ).HasSubexpBitSizeRatDivCircuits →
      ¬ (permFamily ℤ).HasSubexpBitSizeIntCircuits) := by
  have hbitDiv : (ArithDivOp.encoding encRat .div).head? = some false := by
    simp [ArithDivOp.encoding, ArithDivOp.equivSum, encSum]
  have hbitAdd : (ArithDivOp.encoding encRat .add).head? = some true := by
    simp [ArithDivOp.encoding, ArithDivOp.equivSum, encSum]
  have htag : ArithDivOp.encoding encRat .div ≠ ArithDivOp.encoding encRat .add := by
    intro h; have := congrArg List.head? h; simp_all
  let f : PolynomialFamily ℚ := { vars := fun _ => 1, poly := fun _ => X 0 + 1 }
  have hpoly : f.HasPolyBitSizeRatDivCircuits :=
    ⟨fun _ => diffSqDivCircuit ℚ,
      ⟨1, Filter.eventually_atTop.mpr
        ⟨(encRatDivArithCircuit 1 ⟨1, diffSqDivCircuit ℚ⟩).length,
          fun n hn => by simpa [f] using hn⟩⟩,
      fun _ => (diffSqDiv_spec ℚ).1, fun _ => (diffSqDiv_spec ℚ).2⟩
  have hvp : f ∈ VP ℚ := hpoly.mem_VP
    ⟨1, Filter.eventually_atTop.mpr ⟨(X 0 + 1 : MvPolynomial (Fin 1) ℚ).totalDegree,
      fun n hn => by simpa [f] using hn⟩⟩
  have heq : PolynomialFamily.mk (permFamily ℤ).vars
      (fun n => MvPolynomial.map (Int.castRingHom ℚ) ((permFamily ℤ).poly n)) = permFamily ℚ := by
    dsimp only [permFamily]
    congr 1
    exact funext fun n => map_permanent_genericMatrix (Int.castRingHom ℚ) n
  exact ⟨hbitDiv, hbitAdd, htag, hpoly, hpoly.subexp, hvp,
    fun hnot hz => hnot (heq ▸ hz.toRatDiv),
    fun hnot hz => hnot (heq ▸ hz.toRatDiv)⟩

/-- Simultaneous homogenization (`Circuit.exists_homogeneousComponents`) on a 2-output circuit
computing `(X 0 + 1, X 0 * X 0)` at degree bound `d = 1` extracts `1`, `X 0`, `0`, and `0`. -/
example :
    ∃ h : Circuit (arithSignature ℚ) 1 4,
      h.size ≤ 37 ∧
      h.polynomial 0 = 1 ∧ h.polynomial 1 = X 0 ∧
      h.polynomial 2 = 0 ∧ h.polynomial 3 = 0 := by
  let I := arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin 1) ℚ)
  let p1 : Program (arithSignature ℚ) 1 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
  let p2 : Program (arithSignature ℚ) 1 2 := p1.gate ⟨.add, ![.input 0, .gate 0]⟩
  let p3 : Program (arithSignature ℚ) 1 3 := p2.gate ⟨.mul, ![.input 0, .input 0]⟩
  let c : Circuit (arithSignature ℚ) 1 2 := ⟨p3, ![.gate 1, .gate 2]⟩
  have hc0 : c.polynomial 0 = X 0 + 1 := by
    change p3.trace I X (Wire.gate (Fin.last 1)).castSucc = _
    rw [Program.trace_gate_castSucc, Program.trace_gate_last]
    have hg0 : p1.trace I X (.gate 0) = 1 := by
      change p1.trace I X (.gate (Fin.last 0)) = 1
      rw [Program.trace_gate_last]; simp [I]
    change p1.trace I X (.input 0) + p1.trace I X (.gate 0) = _
    rw [Program.trace_input, hg0]
  have hc1 : c.polynomial 1 = X 0 * X 0 := by
    change p3.trace I X (.gate (Fin.last 2)) = _
    rw [Program.trace_gate_last]; simp [I, Program.trace_input]
  obtain ⟨h, hsz, hh⟩ := c.exists_homogeneousComponents 1
  have hh' (j e : Fin 2) :
      h.polynomial (finProdFinEquiv (j, e)) = homogeneousComponent e (c.polynomial j) := hh j e
  have h2 : IsHomogeneous (X 0 * X 0 : MvPolynomial (Fin 1) ℚ) 2 :=
    (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 0)
  refine ⟨h, by simpa [c] using hsz, ?_, ?_, ?_, ?_⟩
  · change h.polynomial (finProdFinEquiv (0, 0)) = 1
    rw [hh' 0 0, hc0]
    simp [homogeneousComponent_zero, coeff_X, (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
  · change h.polynomial (finProdFinEquiv (0, 1)) = X 0
    rw [hh' 0 1, hc0, Fin.val_one, map_add, homogeneousComponent_of_mem (isHomogeneous_X ℚ 0),
      homogeneousComponent_eq_zero 1 1 (by simp)]
    simp
  · change h.polynomial (finProdFinEquiv (1, 0)) = 0
    rw [hh' 1 0, hc1, homogeneousComponent_of_mem h2]
    simp
  · change h.polynomial (finProdFinEquiv (1, 1)) = 0
    rw [hh' 1 1, hc1, homogeneousComponent_of_mem h2]
    simp

section SignTypeTests

open Cslib

/-- Concrete `{0, 1, -1}` (`SignType`) constant synthesis, `Circuit.exists_signRatDivCircuit`,
`Circuit.length_encRatDiv_mapOp_sign_le`, and `Program.isDivisionValid_append` on
`(X 0 * X 0 - 1) / (X 0 - 1)`. -/
example :
    (∃ d : Circuit (arithSignature SignType) 0 1,
      (d.mapOp (ArithOp.map ((↑) : SignType → ℤ))).polynomial 0 = C (-5) ∧ d.size ≤ 12) ∧
    (∃ d : Circuit (arithDivSignature SignType) 1 1,
      (d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).IsDivisionValid ∧
      (d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).rationalFunction 0 =
        algebraMap (MvPolynomial (Fin 1) ℚ) (FractionRing (MvPolynomial (Fin 1) ℚ)) (X 0 + 1) ∧
      d.size ≤ 3 * (encRatDivArithCircuit 1 ⟨1, diffSqDivCircuit ℚ⟩).length ∧
      (encRatDivArithCircuit 1
        ⟨1, d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))⟩).length ≤
        128 * (1 + d.size + 1) ^ 2) ∧
    ((divSelfCircuit ℚ).program.append (divSelfCircuit ℚ).outputs
      (divSelfCircuit ℚ).program).IsDivisionValid := by
  obtain ⟨dz, hdz_poly, hdz_sz⟩ := exists_signCircuit_int (-5)
  obtain ⟨d, hdv, hdrat, hdsz⟩ := Circuit.exists_signRatDivCircuit (diffSqDivCircuit ℚ)
    (diffSqDiv_spec ℚ).1
  have happend : ((divSelfCircuit ℚ).program.append (divSelfCircuit ℚ).outputs
      (divSelfCircuit ℚ).program).IsDivisionValid := by
    rw [Program.isDivisionValid_append]
    refine ⟨(divSelf_spec ℚ).1, fun k ws hk => ?_⟩
    dsimp only [divSelfCircuit] at k hk
    have hk0 : k = Fin.last 0 := Fin.ext (by omega)
    subst hk0
    rw [Program.lines_gate_last] at hk
    have hws : ws 1 = .input 0 := by
      cases hk
      rfl
    rw [hws, Program.trace_input]
    change (divSelfCircuit ℚ).rationalFunction 0 ≠ 0
    rw [(divSelf_spec ℚ).2, map_one]
    exact one_ne_zero
  exact ⟨⟨dz, hdz_poly, hdz_sz.trans (by decide)⟩, ⟨d, hdv, hdrat.trans (diffSqDiv_spec ℚ).2,
    hdsz, Circuit.length_encRatDiv_mapOp_sign_le d⟩, happend⟩

/-- Concrete `{0, 1, -1}` (`SignType`) round-trip on `(X 0 ^ 2 - 1) / (X 0 - 1) = X 0 + 1` via
`hasPolyBitSizeRatDivCircuits_iff_signType` / `hasSubexpBitSizeRatDivCircuits_iff_signType`, and
negative exponential-width refutation via `HasPolyBitSizeRatDivCircuits.polynomiallyBounded_vars`.
-/
example :
    (let f : PolynomialFamily ℚ := { vars := fun _ => 1, poly := fun _ => X 0 + 1 }
     f.HasPolyBitSizeRatDivCircuits ∧ f.HasSubexpBitSizeRatDivCircuits) ∧
    (¬ ({ vars := fun n => 2 ^ n, poly := fun _ => 0 } :
      PolynomialFamily ℚ).HasPolyBitSizeRatDivCircuits) := by
  have hcast : (diffSqDivCircuit SignType).mapOp (ArithDivOp.map ((↑) : SignType → ℚ)) =
      diffSqDivCircuit ℚ := by
    simp only [diffSqDivCircuit, Circuit.mapOp, Circuit.mapLines, Program.mapLines_gate,
      Program.mapLines_empty, Line.mapOp, ArithDivOp.map]
    rfl
  have hsz_const : PolynomiallyBounded fun _ => (diffSqDivCircuit SignType).size :=
    ⟨1, Filter.eventually_atTop.mpr ⟨(diffSqDivCircuit SignType).size, fun _ hn =>
      by simpa using hn⟩⟩
  have hpoly : ({ vars := fun _ => 1, poly := fun _ => X 0 + 1 } :
      PolynomialFamily ℚ).HasPolyBitSizeRatDivCircuits :=
    PolynomialFamily.hasPolyBitSizeRatDivCircuits_iff_signType.mpr
      ⟨by fun_prop, fun _ => diffSqDivCircuit SignType, hsz_const,
        fun _ => hcast ▸ (diffSqDiv_spec ℚ).1, fun _ => hcast ▸ (diffSqDiv_spec ℚ).2⟩
  have hconst_sub : ∀ {M : ℕ} (ε : ℝ), 0 < ε →
      ∀ᶠ n : ℕ in Filter.atTop, M ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
    intro M ε hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop hε).eventually_ge_atTop (M : ℝ))] with n hn
    have hle : M ≤ ⌈(n : ℝ) ^ ε⌉₊ := Nat.cast_le.mp (hn.trans (Nat.le_ceil _))
    exact hle.trans Nat.lt_two_pow_self.le
  have hsub : ({ vars := fun _ => 1, poly := fun _ => X 0 + 1 } :
      PolynomialFamily ℚ).HasSubexpBitSizeRatDivCircuits :=
    PolynomialFamily.hasSubexpBitSizeRatDivCircuits_iff_signType.mpr
      ⟨fun _ hε => hconst_sub _ hε, fun _ => diffSqDivCircuit SignType,
        fun _ hε => hconst_sub _ hε,
        fun _ => hcast ▸ (diffSqDiv_spec ℚ).1, fun _ => hcast ▸ (diffSqDiv_spec ℚ).2⟩
  have hneg : ¬ ({ vars := fun n => 2 ^ n, poly := fun _ => 0 } :
      PolynomialFamily ℚ).HasPolyBitSizeRatDivCircuits := fun h => by
    obtain ⟨n, hn⟩ := h.polynomiallyBounded_vars.eventually_lt_two_pow.exists
    exact lt_irrefl _ hn
  exact ⟨⟨hpoly, hsub⟩, hneg⟩

end SignTypeTests

end CslibFrontierTests.ArithmeticDivisionElimination
