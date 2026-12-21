/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (client test driver)

import CslibFrontier.Computability.MCSP.FormulaMagnification.ShrinkageBarrier
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import Mathlib.Tactic.Linarith

/-!
# Client witnesses for the CHOPRS20 oracle-formula random-restriction shrinkage barrier

Non-vacuous finite witnesses exercising `ShrinkageBarrier.lean` via ordinary `import`, including:
- single-query and 2-query `.gate (.base .and)` oracle formulas exercising `maxQuerySupport`,
  `nonOracleLeafCount`, and `OracleFormula.rpProb_formulaSize_gt_le`;
- a concrete `ApproxMCSP` parameter regime (`s₁ = s₂ = id`, `k = fun _ => 3`, `ε = 1 / 8`,
  `δ = 1 / 8`, `η = 1 / 100`) satisfying the asymptotic `ℓ(n) ≤ (2 ^ n) ^ ε` hypothesis and
  deriving the `¬ ∀ h` shrinkage-resistance barrier from
  `exists_separator_approxMCSP_sublinear_collapse`;
- the boundary regime `δ = 0` (`p = N^{-1/2}`), confirming `δ ≤ 0` is supported.
-/

set_option linter.privateModule false

open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

namespace CslibFrontierTests.FormulaMagnificationShrinkageBarrier

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Formula.Hastad Finset Filter

/-- Concrete oracle formula on `Fin 2` with a single 2-ary query gate collapsing under `R_{1/4}`. -/
example (O : Language Bool) :
    let E : OracleFormula 2 :=
      Formula.gate (σ := oracleSignature) (OracleOp.query 2) ![Formula.input 0, Formula.input 1]
    rpProb (1 / 4 : ℝ) (univ.filter fun ρ =>
      (4 : ℝ) < (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ)) ≤
      (1 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ 2 +
        ((0 : ℝ) * (1 / 4 : ℝ) + ((2 ^ 2 - 2 : ℕ) : ℝ) * (1 : ℝ) * (2 : ℝ) * (1 / 4 : ℝ)) / 4 := by
  intro E
  have h := OracleFormula.rpProb_formulaSize_gt_le (E := E) (p := 1 / 4) (B := 4)
    (q := 1) (ℓ := 2) (b := 0) (c := 2) O (by norm_num) (by norm_num) (by norm_num)
    (by simp [E, Fin.sum_univ_two])
    ((OracleFormula.maxQuerySupport_gate_query_le _ fun j => by
      fin_cases j <;> simp).trans (by simp [Fin.sum_univ_two]))
    (by simp [E])
  simpa using h

/-- Multi-query `.gate (.base .and)` witness with one external leaf exercising `maxQuerySupport`,
`nonOracleLeafCount`, and `rpProb_formulaSize_gt_le` via ordinary `import`. -/
example (O : Language Bool) :
    let Q₁ : OracleFormula 3 :=
      Formula.gate (σ := oracleSignature) (OracleOp.query 2) ![Formula.input 0, Formula.input 1]
    let Q₂ : OracleFormula 3 :=
      Formula.gate (σ := oracleSignature) (OracleOp.query 2) ![Formula.input 1, Formula.input 2]
    let E₀ : OracleFormula 3 :=
      Formula.gate (σ := oracleSignature) (OracleOp.base .and) ![Q₁, Q₂]
    let E : OracleFormula 3 :=
      Formula.gate (σ := oracleSignature) (OracleOp.base .and) ![E₀, Formula.input 0]
    E.maxQuerySupport ≤ 2 ∧ E.nonOracleLeafCount = 1 ∧
      rpProb (1 / 4 : ℝ) (univ.filter fun ρ =>
        (4 : ℝ) < (formulaSize (fun x => E.eval (oracleInterpretation O) (ρ.fill x)) : ℝ)) ≤
      (2 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ 2 +
        ((1 : ℝ) * (1 / 4 : ℝ) + ((2 ^ 2 - 2 : ℕ) : ℝ) * (2 : ℝ) * (2 : ℝ) * (1 / 4 : ℝ)) / 4 := by
  intro Q₁ Q₂ E₀ E
  have hq_sub : ∀ Q ∈ ([Q₁, Q₂] : List (OracleFormula 3)), Q.maxQuerySupport ≤ 2 := by
    intro Q hQ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl <;>
      exact (OracleFormula.maxQuerySupport_gate_query_le _ fun i => by
        fin_cases i <;> simp).trans (by simp [Fin.sum_univ_two])
  have hsupp0 : E₀.maxQuerySupport ≤ 2 := by
    simp only [E₀, OracleFormula.maxQuerySupport_gate_base]
    refine Finset.sup_le fun k _ => ?_
    fin_cases k
    · exact hq_sub Q₁ (by simp)
    · exact hq_sub Q₂ (by simp)
  have hsupp : E.maxQuerySupport ≤ 2 := by
    simp only [E, OracleFormula.maxQuerySupport_gate_base]
    refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact hsupp0
    · simp
  have hleaf0 : E₀.nonOracleLeafCount = 0 := by
    rw [show E₀ = Formula.gate (σ := oracleSignature) (OracleOp.base .and) ![Q₁, Q₂] from rfl,
      OracleFormula.nonOracleLeafCount_gate_base]
    change ∑ j : Fin 2, OracleFormula.nonOracleLeafCount (![Q₁, Q₂] j) = 0
    rw [Fin.sum_univ_two]
    simp [Q₁, Q₂]
  have hleaf : E.nonOracleLeafCount = 1 := by
    rw [show E = Formula.gate (σ := oracleSignature) (OracleOp.base .and)
      ![E₀, Formula.input 0] from rfl, OracleFormula.nonOracleLeafCount_gate_base]
    change ∑ j : Fin 2, OracleFormula.nonOracleLeafCount (![E₀, Formula.input 0] j) = 1
    rw [Fin.sum_univ_two]
    simp [hleaf0]
  refine ⟨hsupp, hleaf, ?_⟩
  have hq0 : E₀.queryCount = 2 := by
    rw [show E₀ = Formula.gate (σ := oracleSignature) (OracleOp.base .and) ![Q₁, Q₂] from rfl,
      OracleFormula.queryCount_gate]
    change (∑ j : Fin 2, OracleFormula.queryCount (![Q₁, Q₂] j)) + 0 = 2
    rw [Fin.sum_univ_two]
    simp [Q₁, Q₂, Fin.sum_univ_two]
  have hq : E.queryCount ≤ 2 := by
    rw [show E = Formula.gate (σ := oracleSignature) (OracleOp.base .and)
      ![E₀, Formula.input 0] from rfl, OracleFormula.queryCount_gate]
    change (∑ j : Fin 2, OracleFormula.queryCount (![E₀, Formula.input 0] j)) + 0 ≤ 2
    rw [Fin.sum_univ_two]
    simp [hq0]
  simpa using OracleFormula.rpProb_formulaSize_gt_le (p := 1 / 4) (B := 4) (c := 2) O
    (by norm_num) (by norm_num) (by norm_num) hq hsupp hleaf.le

/-- Non-vacuous witness that `s₁ = s₂ = id`, `k = fun _ => 3` satisfies the asymptotic hypothesis
`approxMCSPQueryEncLength n n 3 ≤ (2 ^ n) ^ (1 / 8)` of
`exists_separator_approxMCSP_sublinear_collapse`. -/
private theorem approxMCSP_poly_le_rpow :
    ∀ᶠ n : ℕ in atTop,
      (approxMCSPQueryEncLength n n 3 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / 8 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  filter_upwards [eventually_mul_add_one_pow_lt_pow (98 * 27 : ℝ) 3 hgt] with n hn
  have hpoly : (approxMCSPQueryEncLength n n 3 : ℝ) ≤ (98 * 27 : ℝ) * ((n : ℝ) + 1) ^ 3 := by
    have h := approxMCSPQueryEncLength_le_poly (n := n) (s := n) (k := 3) le_rfl (by decide)
    have hnat : approxMCSPQueryEncLength n n 3 ≤ 98 * 27 * (n + 1) ^ 3 :=
      h.trans (by
        rw [Nat.mul_pow]
        linarith)
    have hcast := Nat.cast_le (α := ℝ).2 hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcast
  have hpow_eq : ((2 : ℝ) ^ (1 / 8 : ℝ)) ^ n = ((2 ^ n : ℕ) : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 8 : ℝ)) n, ← Real.rpow_mul (by norm_num),
      Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
      mul_comm]
  linarith [hpow_eq ▸ hn]

/-- Deriving the `¬ ∀ h` shrinkage-resistance barrier for `ApproxMCSP` at `ε = δ = 1 / 8`,
`η = 1 / 100`. -/
example : ∀ᶠ n : ℕ in atTop,
    ¬ ∀ h : BooleanFunction (2 ^ n),
        (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet id → h T = true) →
        (∀ T : BitString (2 ^ n),
          List.ofFn T ∈ ApproxMCSP.noSet id (fun _ => 3) → h T = false) →
        (1 / 100 : ℝ) < rpProb (((2 ^ n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ)))
          (univ.filter fun ρ =>
            (1 / 100 : ℝ) * ((2 ^ n : ℕ) : ℝ) < (formulaSize (h ∘ ρ.fill) : ℝ)) := by
  filter_upwards [exists_separator_approxMCSP_sublinear_collapse
    (s₁ := id) (s₂ := id) (k := fun _ => 3) (ε := 1 / 8) (δ := 1 / 8) (η := 1 / 100)
    (by norm_num) (by norm_num) (Eventually.of_forall fun _ => le_rfl)
    approxMCSP_poly_le_rpow] with n hn hall
  obtain ⟨hp0, hp1, hBsub, h, hyes, hno, hprob⟩ := hn
  have hmono : rpProb (((2 ^ n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ)))
        (univ.filter fun ρ => (1 / 100 : ℝ) * ((2 ^ n : ℕ) : ℝ) < (formulaSize (h ∘ ρ.fill) : ℝ)) ≤
      rpProb (((2 ^ n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + (1 / 8 : ℝ)))
        (univ.filter fun ρ =>
          (2 / (1 / 100 : ℝ)) * ((2 ^ (⌈1 / (1 / 2 - (1 / 8 : ℝ) - (1 / 8 : ℝ))⌉₊ + 1) - 2 : ℕ) :
              ℝ) *
            ((2 ^ n : ℕ) : ℝ) ^ ((1 / 2 : ℝ) + (1 / 8 : ℝ) + (1 / 8 : ℝ)) <
            (formulaSize (h ∘ ρ.fill) : ℝ)) :=
    rpProb_mono hp0.le hp1 fun ρ hρ =>
      Finset.mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt hBsub (Finset.mem_filter.1 hρ).2⟩
  linarith [hall h hyes hno, hmono.trans hprob]

/-- Boundary check at `δ = 0` (`p = N^{-1/2}`). -/
example : ∀ᶠ n : ℕ in atTop,
    ∃ h : BooleanFunction (2 ^ n),
      (∀ T : BitString (2 ^ n), List.ofFn T ∈ GapMCSP.yesSet id → h T = true) ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ ApproxMCSP.noSet id (fun _ => 3) → h T = false) ∧
      rpProb (((2 ^ n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + 0))
        (univ.filter fun ρ =>
          (1 / 100 : ℝ) * ((2 ^ n : ℕ) : ℝ) < (formulaSize (h ∘ ρ.fill) : ℝ)) ≤ 1 / 100 := by
  filter_upwards [exists_separator_approxMCSP_sublinear_collapse
    (s₁ := id) (s₂ := id) (k := fun _ => 3) (ε := 1 / 8) (δ := 0) (η := 1 / 100)
    (by norm_num) (by norm_num) (Eventually.of_forall fun _ => le_rfl)
    approxMCSP_poly_le_rpow] with n hn
  obtain ⟨hp0, hp1, hBsub, h, hyes, hno, hprob⟩ := hn
  refine ⟨h, hyes, hno, ?_⟩
  exact (rpProb_mono hp0.le hp1 fun ρ hρ =>
    Finset.mem_filter.2 ⟨mem_univ _, lt_of_le_of_lt hBsub (Finset.mem_filter.1 hρ).2⟩).trans hprob

end CslibFrontierTests.FormulaMagnificationShrinkageBarrier
