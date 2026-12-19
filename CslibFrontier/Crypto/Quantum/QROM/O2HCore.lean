/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.QuantumOracle
public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core One-Way to Hiding (O2H) and Semi-Classical O2H Lemmas

This module proves deterministic and probabilistic One-Way to Hiding (O2H) and semi-classical O2H
bounds inspired by Ambainis, Hamburg, and Unruh ([AHU2019]; internal theorem numbers and page
locators not yet verified against the raw PDF) in the sequential unitary oracle model
(`QuantumOracleAlg`) over finite sample spaces `[Fintype Ω]`:

* **Standard O2H ([AHU2019])**: explicit truncated-run extractor `o2hExtractor A t`
  (`t < A.queries`) whose averaged hit weight `extractProb` satisfies both deterministic and
  probabilistic (`μ : PMF Ω`, `(A (z ω)).queries ≤ q`) linear and outer-square-root bounds with
  factor `2 * q * √P_guess`.
* **Semi-Classical O2H ([AHU2019])**: punctured execution `runPunctured` projecting onto
  `Sᶜ` before each query, with cumulative detection weight `semiClassicalFindProb`
  (`P_find = ‖A.init‖² - ‖ψ_punct q‖²`, which equals `1 - ‖ψ_punct q‖²` when `‖A.init‖ = 1`),
  proving deterministic and probabilistic linear and outer-square-root bounds with the quadratic
  `√q` factor `2 * √(q * P_find)`.

**Model scope relative to [AHU2019]:** `QuantumOracleAlg` formalizes purely unitary sequential
single-query oracle algorithms (no parallel query rounds) with a single final computational-basis
projection `acc (z ω)` after `U_q` (no intermediate measurements), classical advice `z : Ω → Z`
indexing `(A (z ω)).init`/`unitary` over `[Fintype Ω]`, and algebraic cumulative projection mass
`semiClassicalFindProb` rather than an interactive `(b, find)` flag-register oracle. In
`o2h_standard` and `o2h_standard_sqrt`, when `(A (z ω)).queries < q`, `extractProb` normalizes by
`(A (z ω)).queries⁻¹` (matching an extractor that reads `(A (z ω)).queries`) rather than padding
by `q⁻¹`. No internal theorem numbers or page locators in `[AHU2019]` are claimed pending
firsthand PDF inspection.

## Main definitions

* `Cslib.Crypto.QROM.o2hExtractor`, `Cslib.Crypto.QROM.extractProb`: truncated-run O2H extractor
  and its averaged extraction probability `P_guess`.
* `Cslib.Crypto.QROM.runPunctured`, `Cslib.Crypto.QROM.semiClassicalFindProb`: punctured execution
  against `O_H ∘ P_{Sᶜ}` and cumulative semi-classical detection probability `P_find`.

## Main results

* `Cslib.Crypto.QROM.o2h_deterministic_norm`, `Cslib.Crypto.QROM.o2h_deterministic_prob`,
  `Cslib.Crypto.QROM.o2h_deterministic_sqrt`: deterministic O2H bounds.
* `Cslib.Crypto.QROM.o2h_standard`, `Cslib.Crypto.QROM.o2h_standard_sqrt`: general probabilistic
  O2H ([AHU2019]) for arbitrary joint distributions `μ : PMF Ω` with `(A (z ω)).queries ≤ q`.
* `Cslib.Crypto.QROM.semiClassicalFindProb_eq_of_agree_compl`,
  `Cslib.Crypto.QROM.o2h_semiclassical_norm`, `Cslib.Crypto.QROM.o2h_semiclassical_prob`,
  `Cslib.Crypto.QROM.o2h_semiclassical_sqrt`: deterministic semi-classical O2H bounds.
* `Cslib.Crypto.QROM.o2h_semiclassical_standard`,
  `Cslib.Crypto.QROM.o2h_semiclassical_standard_sqrt`,
  `Cslib.Crypto.QROM.norm_sq_runAt_sub_runPunctured_add_sum`,
  `Cslib.Crypto.QROM.semiClassicalFindProb_le_four_mul_extractProb`: general probabilistic
  semi-classical O2H ([AHU2019]) and Pythagorean comparison to unpunctured extraction.

## References

* [A. Ambainis, M. Hamburg, D. Unruh,
  *Quantum Security Proofs Using Semi-classical Oracles*][AHU2019],
  CRYPTO 2019 (`ePrint 2018/904`; internal theorem/page locators not yet verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib.Quantum

section DeterministicO2H

variable {ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Truncated `t`-query O2H extractor algorithm `B_t` executing the first `t` queries of `A` and
halting right before query `t + 1` so measuring its query register tests membership in `S`. -/
@[expose] def o2hExtractor (A : QuantumOracleAlg ι V W) (t : ℕ) : QuantumOracleAlg ι V W where
  queries := t
  init := A.init
  unitary := A.unitary

/-- Averaged extraction weight of the O2H extractor that chooses a uniformly random query index
`t ∈ {0, ..., A.queries - 1}`, runs `o2hExtractor A t` against `H`, and measures whether the query
register lands in `S` (an exact extraction probability when `‖A.init‖ = 1`). Defined as `0` when
`A.queries = 0`. When `(A (z ω)).queries < q` in `o2h_standard` / `o2h_standard_sqrt`, this
normalizes by `(A (z ω)).queries⁻¹` rather than `q⁻¹`. -/
@[expose] noncomputable def extractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) : ℝ :=
  if A.queries = 0 then 0
  else (A.queries : ℝ)⁻¹ *
    ∑ t ∈ range A.queries, ‖setQueryProj S (A.runAt step H t)‖ ^ 2

/-- `extractProb` is always non-negative. -/
theorem extractProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    0 ≤ extractProb step A H S := by
  unfold extractProb
  split_ifs
  · exact le_rfl
  · positivity

/-- For `A.queries ≠ 0`, `extractProb` equals the average measurement probability that
`o2hExtractor A t` (`t < A.queries`) outputs a query index in `S`. -/
theorem extractProb_eq_avg_measureProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (hq : A.queries ≠ 0) :
    extractProb step A H S =
      (A.queries : ℝ)⁻¹ *
        ∑ t ∈ range A.queries,
          measureProb ((o2hExtractor A t).run step H)
            (univ.filter fun p : ι × V × W => p.1 ∈ S) := by
  simp only [extractProb, hq, ↓reduceIte, o2hExtractor, QuantumOracleAlg.run,
    QuantumOracleAlg.runAt, norm_sq_setQueryProj_eq_measureProb]

/-- **Telescoping hybrid bound on a subset `S`**: if `G` and `H` agree outside `S`, then after `t`
queries the states of `A^G` and `A^H` differ by at most twice the sum of `setQueryProj S` norms. -/
theorem norm_runAt_sub_le_sum_setQueryProj
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (t : ℕ) :
    ‖A.runAt step G t - A.runAt step H t‖ ≤
      2 * ∑ k ∈ range t, ‖setQueryProj S (A.runAt step H k)‖ := by
  induction t with
  | zero =>
    simp only [QuantumOracleAlg.runAt, runValue, sub_self, norm_zero, range_zero, sum_empty,
      mul_zero, le_rfl]
  | succ t ih =>
    simp only [QuantumOracleAlg.runAt, runValue, ← map_sub, LinearIsometry.norm_map,
      sum_range_succ, mul_add]
    calc
      ‖valueOracle step G (runValue step A.unitary A.init G t) -
          valueOracle step H (runValue step A.unitary A.init H t)‖
          ≤ ‖valueOracle step G (runValue step A.unitary A.init G t) -
              valueOracle step G (runValue step A.unitary A.init H t)‖ +
            ‖valueOracle step G (runValue step A.unitary A.init H t) -
              valueOracle step H (runValue step A.unitary A.init H t)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ∑ k ∈ range t, ‖setQueryProj S (A.runAt step H k)‖ +
            2 * ‖setQueryProj S (A.runAt step H t)‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
        exact add_le_add ih (norm_valueOracle_sub_le_of_agree_compl step hagree _)

/-- **Deterministic O2H state-distance bound**:
`‖A^G - A^H‖ ≤ 2 * A.queries * √(extractProb step A H S)`. -/
theorem o2h_deterministic_norm
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) :
    ‖A.run step G - A.run step H‖ ≤
      2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H S) := by
  by_cases hq : A.queries = 0
  · simp only [QuantumOracleAlg.run, QuantumOracleAlg.runAt, hq, runValue, sub_self, norm_zero,
      Nat.cast_zero, mul_zero, zero_mul, le_rfl]
  · have hqne : (A.queries : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have htri := norm_runAt_sub_le_sum_setQueryProj step A hagree A.queries
    have hcs := sq_sum_le_card_mul_sum_sq (s := range A.queries)
      (f := fun k => ‖setQueryProj S (A.runAt step H k)‖)
    rw [card_range] at hcs
    have hex :
        (A.queries : ℝ) * ∑ k ∈ range A.queries, ‖setQueryProj S (A.runAt step H k)‖ ^ 2 =
          ((A.queries : ℝ) * Real.sqrt (extractProb step A H S)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (extractProb_nonneg step A H S)]
      simp only [extractProb, hq, ↓reduceIte]
      rw [sq, mul_assoc, ← mul_assoc (A.queries : ℝ) (A.queries : ℝ)⁻¹, mul_inv_cancel₀ hqne,
        one_mul]
    have hsum :
        ∑ k ∈ range A.queries, ‖setQueryProj S (A.runAt step H k)‖ ≤
          (A.queries : ℝ) * Real.sqrt (extractProb step A H S) := by
      refine (sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mp ?_
      exact hcs.trans_eq hex
    calc
      ‖A.run step G - A.run step H‖
          ≤ 2 * ∑ k ∈ range A.queries, ‖setQueryProj S (A.runAt step H k)‖ := htri
      _ ≤ 2 * ((A.queries : ℝ) * Real.sqrt (extractProb step A H S)) := by gcongr
      _ = 2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H S) := by ring

/-- **Deterministic O2H probability bound**: for subnormalized initial state `‖A.init‖ ≤ 1`,
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ 2 * A.queries * √(extractProb step A H S)`. -/
theorem o2h_deterministic_prob
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H S) := by
  have hnorm : ‖A.run step G‖ = ‖A.run step H‖ :=
    (A.norm_run step G).trans (A.norm_run step H).symm
  have hle : ‖A.run step G‖ ≤ 1 := (A.norm_run step G).le.trans hinit
  exact (abs_measureProb_sub_le_norm_sub_of_norm_eq_le_one hnorm hle acc).trans
    (o2h_deterministic_norm step A hagree)

/-- **Deterministic O2H square-root measurement-weight bound** (without requiring `‖A.init‖ = 1`):
`|√(measureProb (A.run step G) acc) - √(measureProb (A.run step H) acc)| ≤
2 * A.queries * √(extractProb step A H S)`. -/
theorem o2h_deterministic_sqrt
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W)) :
    |Real.sqrt (measureProb (A.run step G) acc) - Real.sqrt (measureProb (A.run step H) acc)| ≤
      2 * (A.queries : ℝ) * Real.sqrt (extractProb step A H S) :=
  (abs_sqrt_measureProb_sub_le_norm_sub _ _ acc).trans (o2h_deterministic_norm step A hagree)

end DeterministicO2H

/-! ### Shared PMF Averaging Helpers & General Probabilistic O2H ([AHU2019]) -/

section ProbabilisticO2H

variable {Ω Z ι V W α : Type*} [Fintype Ω] [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

private theorem sum_pmf_mul_sqrt_le (μ : PMF Ω) (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    ∑ ω : Ω, (μ ω).toReal * Real.sqrt (f ω) ≤
      Real.sqrt (∑ ω : Ω, (μ ω).toReal * f ω) := by
  have hsum_pmf : ∑ ω : Ω, (μ ω).toReal = 1 := Cslib.Probability.PMF.sum_toReal μ
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset Ω)
    (fun ω => Real.sqrt (μ ω).toReal)
    (fun ω => Real.sqrt ((μ ω).toReal * f ω))
  have hleft :
      (∑ ω : Ω, (μ ω).toReal * Real.sqrt (f ω)) =
        ∑ ω : Ω, Real.sqrt (μ ω).toReal * Real.sqrt ((μ ω).toReal * f ω) := by
    refine sum_congr rfl fun ω _ => ?_
    rw [Real.sqrt_mul ENNReal.toReal_nonneg, ← mul_assoc,
      Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hr1 : ∑ ω : Ω, Real.sqrt (μ ω).toReal ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact hsum_pmf
  have hr2 : ∑ ω : Ω, Real.sqrt ((μ ω).toReal * f ω) ^ 2 = ∑ ω : Ω, (μ ω).toReal * f ω := by
    refine sum_congr rfl fun ω _ => Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hf ω))
  rw [hleft]
  refine hcs.trans ?_
  rw [hr1, hr2, Real.sqrt_one, one_mul]

/-- Lift a pointwise `|p₁ ω - p₂ ω| ≤ c * √(g ω)` bound on `μ.support` to the `PMF`-weighted
expectation difference `|∑ ω, μ(ω) p₁(ω) - ∑ ω, μ(ω) p₂(ω)| ≤ c * √(∑ ω, μ(ω) g(ω))`. -/
theorem abs_sum_pmf_sub_le_mul_sqrt (μ : PMF Ω)
    (p₁ p₂ g : Ω → ℝ) (c : ℝ) (hc : 0 ≤ c) (hg : ∀ ω, 0 ≤ g ω)
    (hpt : ∀ ω ∈ μ.support, |p₁ ω - p₂ ω| ≤ c * Real.sqrt (g ω)) :
    |(∑ ω : Ω, (μ ω).toReal * p₁ ω) - (∑ ω : Ω, (μ ω).toReal * p₂ ω)| ≤
      c * Real.sqrt (∑ ω : Ω, (μ ω).toReal * g ω) := by
  rw [← sum_sub_distrib]
  calc
    |∑ ω : Ω, ((μ ω).toReal * p₁ ω - (μ ω).toReal * p₂ ω)|
        ≤ ∑ ω : Ω, |(μ ω).toReal * p₁ ω - (μ ω).toReal * p₂ ω| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω : Ω, (μ ω).toReal * (c * Real.sqrt (g ω)) := by
      refine sum_le_sum fun ω _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hmem : ω ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hpt ω hmem) ENNReal.toReal_nonneg
      · have hzero : μ ω = 0 := by
          rw [PMF.mem_support_iff, not_not] at hmem
          exact hmem
        simp only [hzero, ENNReal.toReal_zero, zero_mul, le_rfl]
    _ = c * ∑ ω : Ω, (μ ω).toReal * Real.sqrt (g ω) := by
      rw [mul_sum]
      refine sum_congr rfl fun ω _ => by ring
    _ ≤ c * Real.sqrt (∑ ω : Ω, (μ ω).toReal * g ω) :=
      mul_le_mul_of_nonneg_left (sum_pmf_mul_sqrt_le μ g hg) hc

private theorem abs_sqrt_pmf_sum_sub_le_mul_sqrt (μ : PMF Ω)
    (p₁ p₂ g : Ω → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hp₁ : ∀ ω, 0 ≤ p₁ ω) (hp₂ : ∀ ω, 0 ≤ p₂ ω) (hg : ∀ ω, 0 ≤ g ω)
    (hpt : ∀ ω ∈ μ.support, |Real.sqrt (p₁ ω) - Real.sqrt (p₂ ω)| ≤ c * Real.sqrt (g ω)) :
    |Real.sqrt (∑ ω : Ω, (μ ω).toReal * p₁ ω) - Real.sqrt (∑ ω : Ω, (μ ω).toReal * p₂ ω)| ≤
      c * Real.sqrt (∑ ω : Ω, (μ ω).toReal * g ω) := by
  have hs₁ : 0 ≤ ∑ ω : Ω, (μ ω).toReal * p₁ ω :=
    sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (hp₁ ω)
  have hs₂ : 0 ≤ ∑ ω : Ω, (μ ω).toReal * p₂ ω :=
    sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (hp₂ ω)
  have hsg : 0 ≤ ∑ ω : Ω, (μ ω).toReal * g ω :=
    sum_nonneg fun ω _ => mul_nonneg ENNReal.toReal_nonneg (hg ω)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset Ω)
    (fun ω => Real.sqrt (μ ω).toReal * Real.sqrt (p₁ ω))
    (fun ω => Real.sqrt (μ ω).toReal * Real.sqrt (p₂ ω))
  have hsq (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) :
      ∑ ω : Ω, (Real.sqrt (μ ω).toReal * Real.sqrt (p ω)) ^ 2 = ∑ ω : Ω, (μ ω).toReal * p ω :=
    sum_congr rfl fun ω _ => by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hp ω)]
  have hcross :
      ∑ ω : Ω, (Real.sqrt (μ ω).toReal * Real.sqrt (p₁ ω)) *
          (Real.sqrt (μ ω).toReal * Real.sqrt (p₂ ω)) =
        ∑ ω : Ω, (μ ω).toReal * (Real.sqrt (p₁ ω) * Real.sqrt (p₂ ω)) :=
    sum_congr rfl fun ω _ => by
      rw [show (Real.sqrt (μ ω).toReal * Real.sqrt (p₁ ω)) *
          (Real.sqrt (μ ω).toReal * Real.sqrt (p₂ ω)) =
        (Real.sqrt (μ ω).toReal * Real.sqrt (μ ω).toReal) *
          (Real.sqrt (p₁ ω) * Real.sqrt (p₂ ω)) by ring,
        Real.mul_self_sqrt ENNReal.toReal_nonneg]
  rw [hsq p₁ hp₁, hsq p₂ hp₂, hcross] at hcs
  have hsum_exp :
      ∑ ω : Ω, (μ ω).toReal * (Real.sqrt (p₁ ω) - Real.sqrt (p₂ ω)) ^ 2 =
        (∑ ω : Ω, (μ ω).toReal * p₁ ω) + (∑ ω : Ω, (μ ω).toReal * p₂ ω) -
          2 * ∑ ω : Ω, (μ ω).toReal * (Real.sqrt (p₁ ω) * Real.sqrt (p₂ ω)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rw [sub_sq, Real.sq_sqrt (hp₁ ω), Real.sq_sqrt (hp₂ ω)]
    ring
  have hdiff_sq :
      (Real.sqrt (∑ ω : Ω, (μ ω).toReal * p₁ ω) -
        Real.sqrt (∑ ω : Ω, (μ ω).toReal * p₂ ω)) ^ 2 ≤
        ∑ ω : Ω, (μ ω).toReal * (Real.sqrt (p₁ ω) - Real.sqrt (p₂ ω)) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt hs₁, Real.sq_sqrt hs₂, hsum_exp]
    linarith
  have hpt_sq :
      ∑ ω : Ω, (μ ω).toReal * (Real.sqrt (p₁ ω) - Real.sqrt (p₂ ω)) ^ 2 ≤
        c ^ 2 * ∑ ω : Ω, (μ ω).toReal * g ω := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    by_cases hmem : ω ∈ μ.support
    · have hsq' := pow_le_pow_left₀ (abs_nonneg _) (hpt ω hmem) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (hg ω)] at hsq'
      have hmul := mul_le_mul_of_nonneg_left hsq' (ENNReal.toReal_nonneg (a := μ ω))
      linarith
    · have hzero : μ ω = 0 := by
        rw [PMF.mem_support_iff, not_not] at hmem
        exact hmem
      simp only [hzero, ENNReal.toReal_zero, zero_mul, mul_zero, le_rfl]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hsg]
  exact hdiff_sq.trans hpt_sq

/-- **General Probabilistic One-Way to Hiding ([AHU2019], linear form)**:
for any finite joint distribution `μ : PMF Ω` sampling `(G ω, H ω, S ω, z ω)` such that `G ω` and
`H ω` agree outside `S ω` on `μ.support`, and any sequential unitary algorithm family `A (z ω)`
making at most `q` queries with subnormalized initial states (`‖init‖ ≤ 1`) and final basis
projection `acc (z ω)`, the expected acceptance probabilities differ by at most `2 * q * √P_guess`
(where `extractProb` normalizes each branch by `(A (z ω)).queries⁻¹`). -/
theorem o2h_standard
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      2 * (q : ℝ) *
        Real.sqrt (∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω)) :=
  abs_sum_pmf_sub_le_mul_sqrt μ _ _ (fun ω => extractProb step (A (z ω)) (H ω) (S ω))
    (2 * (q : ℝ)) (by positivity) (fun ω => extractProb_nonneg step (A (z ω)) (H ω) (S ω))
    fun ω hmem => by
      have hdet := o2h_deterministic_prob step (A (z ω)) (hinit ω hmem) (hagree ω hmem) (acc (z ω))
      have hqR : ((A (z ω)).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq ω hmem)
      exact hdet.trans (by gcongr)

/-- **General Probabilistic One-Way to Hiding ([AHU2019], square-root form)**:
`|√P_left - √P_right| ≤ 2 * q * √P_guess` for sequential unitary algorithms with
`(A (z ω)).queries ≤ q` (without requiring `‖init‖ = 1`; `extractProb` normalizes each branch by
`(A (z ω)).queries⁻¹`). -/
theorem o2h_standard_sqrt
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    |Real.sqrt (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      Real.sqrt (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      2 * (q : ℝ) *
        Real.sqrt (∑ ω : Ω, (μ ω).toReal * extractProb step (A (z ω)) (H ω) (S ω)) :=
  abs_sqrt_pmf_sum_sub_le_mul_sqrt μ _ _ (fun ω => extractProb step (A (z ω)) (H ω) (S ω))
    (2 * (q : ℝ)) (by positivity) (fun _ => measureProb_nonneg _ _)
    (fun _ => measureProb_nonneg _ _) (fun ω => extractProb_nonneg step (A (z ω)) (H ω) (S ω))
    fun ω hmem => by
      have hdet := o2h_deterministic_sqrt step (A (z ω)) (hagree ω hmem) (acc (z ω))
      have hqR : ((A (z ω)).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq ω hmem)
      exact hdet.trans (by gcongr)

end ProbabilisticO2H

/-! ### Semi-Classical O2H ([AHU2019] — the `√q` improvement) -/

section SemiClassicalO2H

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Execution of `A` against the **punctured oracle** `O_H ∘ P_{Sᶜ}`, representing the unnormalized
state conditioned on the semi-classical oracle `O_S^{SC}` never outputting `find = 1`. -/
@[expose] noncomputable def runPunctured
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) : ℕ → ValueState ι V W
  | 0 => A.unitary 0 A.init
  | t + 1 => A.unitary (t + 1) (valueOracle step H (complQueryProj S (runPunctured step A H S t)))

/-- Cumulative detection weight `P_find` that the semi-classical oracle `O_S^{SC}` outputs
`find = 1` in any of the `A.queries` queries of `A`: equals
`∑_{t < A.queries} ‖setQueryProj S (ψ_punct t)‖²` (`= ‖A.init‖² - ‖ψ_punct A.queries‖²` in general,
and `1 - ‖ψ_punct A.queries‖²` for unit `A.init`). -/
@[expose] noncomputable def semiClassicalFindProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) : ℝ :=
  ∑ t ∈ range A.queries, ‖setQueryProj S (runPunctured step A H S t)‖ ^ 2

/-- `semiClassicalFindProb` is always non-negative. -/
theorem semiClassicalFindProb_nonneg
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    0 ≤ semiClassicalFindProb step A H S :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Exact norm-loss identity for the punctured run:
`‖runPunctured step A H S t‖² + ∑_{k < t} ‖setQueryProj S (runPunctured ... k)‖² = ‖A.init‖²`. -/
theorem norm_sq_runPunctured_add_findProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (t : ℕ) :
    ‖runPunctured step A H S t‖ ^ 2 +
      ∑ k ∈ range t, ‖setQueryProj S (runPunctured step A H S k)‖ ^ 2 = ‖A.init‖ ^ 2 := by
  induction t with
  | zero =>
    simp only [runPunctured, LinearIsometry.norm_map, range_zero, sum_empty, add_zero]
  | succ t ih =>
    rw [runPunctured, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, sum_range_succ]
    have hpyth := norm_sq_setQueryProj_add_complQueryProj S (runPunctured step A H S t)
    linarith

/-- For a unit initial state, `semiClassicalFindProb = 1 - ‖runPunctured ... A.queries‖²`. -/
theorem semiClassicalFindProb_eq_one_sub_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ = 1) (H : ι → α) (S : Finset ι) :
    semiClassicalFindProb step A H S = 1 - ‖runPunctured step A H S A.queries‖ ^ 2 := by
  have h := norm_sq_runPunctured_add_findProb step A H S A.queries
  rw [hinit, one_pow] at h
  unfold semiClassicalFindProb
  linarith

/-- If `G` and `H` agree outside `S`, then their punctured runs are identical at every step. -/
theorem runPunctured_eq_of_agree_compl
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (t : ℕ) :
    runPunctured step A G S t = runPunctured step A H S t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runPunctured, ih, valueOracle_complQueryProj_eq step hagree]

/-- If `G` and `H` agree outside `S`, then their semi-classical detection probabilities coincide. -/
theorem semiClassicalFindProb_eq_of_agree_compl
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) :
    semiClassicalFindProb step A G S = semiClassicalFindProb step A H S := by
  unfold semiClassicalFindProb
  exact sum_congr rfl fun k _ => by rw [runPunctured_eq_of_agree_compl step A hagree k]

/-- Distance between the unpunctured run `A^H` and the punctured run is at most
`∑_{k < t} ‖setQueryProj S (runPunctured ... k)‖`. -/
theorem norm_runAt_sub_runPunctured_le
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (t : ℕ) :
    ‖A.runAt step H t - runPunctured step A H S t‖ ≤
      ∑ k ∈ range t, ‖setQueryProj S (runPunctured step A H S k)‖ := by
  induction t with
  | zero =>
    simp only [QuantumOracleAlg.runAt, runValue, runPunctured, sub_self, norm_zero, range_zero,
      sum_empty, le_rfl]
  | succ t ih =>
    simp only [QuantumOracleAlg.runAt, runValue, runPunctured, ← map_sub,
      LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, sum_range_succ]
    have hrewrite :
        runValue step A.unitary A.init H t - complQueryProj S (runPunctured step A H S t) =
          (A.runAt step H t - runPunctured step A H S t) +
            setQueryProj S (runPunctured step A H S t) := by
      have hcomp : complQueryProj S (runPunctured step A H S t) =
          runPunctured step A H S t - setQueryProj S (runPunctured step A H S t) :=
        eq_sub_of_add_eq' (setQueryProj_add_complQueryProj S (runPunctured step A H S t))
      change A.runAt step H t - complQueryProj S (runPunctured step A H S t) = _
      rw [hcomp]
      abel
    rw [hrewrite]
    exact (norm_add_le _ _).trans (add_le_add ih le_rfl)

/-- One-sided distance between the unpunctured run `A^H` and the punctured run is at most
`√(A.queries * P_find)`. -/
theorem norm_run_sub_runPunctured_le_sqrt
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    ‖A.run step H - runPunctured step A H S A.queries‖ ≤
      Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) := by
  have h1 := norm_runAt_sub_runPunctured_le step A H S A.queries
  have hcs := sq_sum_le_card_mul_sum_sq (s := range A.queries)
    (f := fun k => ‖setQueryProj S (runPunctured step A H S k)‖)
  rw [card_range] at hcs
  exact h1.trans (Real.le_sqrt_of_sq_le hcs)

/-- **Deterministic Semi-Classical O2H state-distance bound ([AHU2019])**:
`‖A^G - A^H‖ ≤ 2 * √(A.queries * P_find)`, achieving the quadratic `√q` improvement over standard
O2H for sequential unitary `q`-query algorithms. -/
theorem o2h_semiclassical_norm
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) :
    ‖A.run step G - A.run step H‖ ≤
      2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) := by
  have hG := norm_run_sub_runPunctured_le_sqrt step A G S
  have hH := norm_run_sub_runPunctured_le_sqrt step A H S
  rw [runPunctured_eq_of_agree_compl step A hagree A.queries,
    semiClassicalFindProb_eq_of_agree_compl step A hagree] at hG
  calc
    ‖A.run step G - A.run step H‖
        ≤ ‖A.run step G - runPunctured step A H S A.queries‖ +
          ‖runPunctured step A H S A.queries - A.run step H‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖A.run step G - runPunctured step A H S A.queries‖ +
          ‖A.run step H - runPunctured step A H S A.queries‖ := by
      rw [norm_sub_rev (runPunctured step A H S A.queries) (A.run step H)]
    _ ≤ 2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) := by linarith

/-- **Deterministic Semi-Classical O2H probability bound ([AHU2019])**:
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ 2 * √(A.queries * P_find)` for subnormalized initial state
(`‖A.init‖ ≤ 1`). -/
theorem o2h_semiclassical_prob
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) := by
  have hnorm : ‖A.run step G‖ = ‖A.run step H‖ :=
    (A.norm_run step G).trans (A.norm_run step H).symm
  have hle : ‖A.run step G‖ ≤ 1 := (A.norm_run step G).le.trans hinit
  exact (abs_measureProb_sub_le_norm_sub_of_norm_eq_le_one hnorm hle acc).trans
    (o2h_semiclassical_norm step A hagree)

/-- **Deterministic Semi-Classical O2H square-root measurement-weight bound ([AHU2019])**:
`|√(measureProb (A.run step G) acc) - √(measureProb (A.run step H) acc)| ≤
2 * √(A.queries * P_find)`, without requiring `‖A.init‖ = 1`. -/
theorem o2h_semiclassical_sqrt
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W)) :
    |Real.sqrt (measureProb (A.run step G) acc) - Real.sqrt (measureProb (A.run step H) acc)| ≤
      2 * Real.sqrt ((A.queries : ℝ) * semiClassicalFindProb step A H S) :=
  (abs_sqrt_measureProb_sub_le_norm_sub _ _ acc).trans (o2h_semiclassical_norm step A hagree)

/-- **Probabilistic Semi-Classical O2H ([AHU2019], linear form)**:
for any finite joint distribution `μ : PMF Ω` sampling `(G ω, H ω, S ω, z ω)` with `G ω = H ω`
outside `S ω` on `μ.support`, and sequential unitary algorithms `A (z ω)` making at most `q`
queries with subnormalized initial states (`‖init‖ ≤ 1`) and final basis projection `acc (z ω)`,
`|P_G - P_H| ≤ 2 * √(q * E_μ[P_find])`. -/
theorem o2h_semiclassical_standard [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      2 * Real.sqrt ((q : ℝ) *
        ∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) := by
  have h := abs_sum_pmf_sub_le_mul_sqrt μ
    (fun ω => measureProb ((A (z ω)).run step (G ω)) (acc (z ω)))
    (fun ω => measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))
    (fun ω => (q : ℝ) * semiClassicalFindProb step (A (z ω)) (H ω) (S ω))
    2 (by positivity)
    (fun ω => mul_nonneg (Nat.cast_nonneg q) (semiClassicalFindProb_nonneg ..))
    fun ω hmem => by
      have hdet := o2h_semiclassical_prob step (A (z ω)) (hinit ω hmem) (hagree ω hmem) (acc (z ω))
      have hqR : ((A (z ω)).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq ω hmem)
      have hfp : 0 ≤ semiClassicalFindProb step (A (z ω)) (H ω) (S ω) :=
        semiClassicalFindProb_nonneg ..
      exact hdet.trans (by gcongr)
  refine h.trans_eq ?_
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => by ring

/-- **Probabilistic Semi-Classical O2H ([AHU2019], square-root form)**:
`|√P_G - √P_H| ≤ 2 * √(q * E_μ[P_find])` for sequential unitary algorithms with
`(A (z ω)).queries ≤ q`, without requiring `‖init‖ = 1`. -/
theorem o2h_semiclassical_standard_sqrt [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    |Real.sqrt (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      Real.sqrt (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      2 * Real.sqrt ((q : ℝ) *
        ∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) := by
  have h := abs_sqrt_pmf_sum_sub_le_mul_sqrt μ
    (fun ω => measureProb ((A (z ω)).run step (G ω)) (acc (z ω)))
    (fun ω => measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))
    (fun ω => (q : ℝ) * semiClassicalFindProb step (A (z ω)) (H ω) (S ω))
    2 (by positivity) (fun _ => measureProb_nonneg _ _) (fun _ => measureProb_nonneg _ _)
    (fun ω => mul_nonneg (Nat.cast_nonneg q) (semiClassicalFindProb_nonneg ..))
    fun ω hmem => by
      have hdet := o2h_semiclassical_sqrt step (A (z ω)) (hagree ω hmem) (acc (z ω))
      have hqR : ((A (z ω)).queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hq ω hmem)
      have hfp : 0 ≤ semiClassicalFindProb step (A (z ω)) (H ω) (S ω) :=
        semiClassicalFindProb_nonneg ..
      exact hdet.trans (by gcongr)
  refine h.trans_eq ?_
  congr 2
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => by ring

/-- Coordinatewise orthogonality between `setQueryProj S u` and `complQueryProj S v`. -/
private theorem norm_sq_setQueryProj_add_complQueryProj_pair
    (S : Finset ι) (u v : ValueState ι V W) :
    ‖setQueryProj S u + complQueryProj S v‖ ^ 2 =
      ‖setQueryProj S u‖ ^ 2 + ‖complQueryProj S v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ S <;> simp [setQueryProj_apply, complQueryProj_apply, hp]

/-- Exact Pythagorean telescoping identity for the punctured-vs-unpunctured state difference
`Δ_t = A.runAt step H t - runPunctured step A H S t`. -/
theorem norm_sq_runAt_sub_runPunctured_add_sum
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) (t : ℕ) :
    ‖A.runAt step H t - runPunctured step A H S t‖ ^ 2 +
      ∑ k ∈ range t, ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ ^ 2 =
      ∑ k ∈ range t, ‖setQueryProj S (A.runAt step H k)‖ ^ 2 := by
  induction t with
  | zero => simp [QuantumOracleAlg.runAt, runValue, runPunctured]
  | succ t ih =>
    set ψ := A.runAt step H t
    set φ := runPunctured step A H S t
    have hsplit : ψ - complQueryProj S φ = setQueryProj S ψ + complQueryProj S (ψ - φ) := by
      rw [map_sub, ← add_sub_assoc, setQueryProj_add_complQueryProj]
    have hstep :
        ‖A.runAt step H (t + 1) - runPunctured step A H S (t + 1)‖ ^ 2 =
          ‖setQueryProj S ψ‖ ^ 2 + ‖complQueryProj S (ψ - φ)‖ ^ 2 := by
      change ‖A.unitary (t + 1) (valueOracle step H ψ) -
          A.unitary (t + 1) (valueOracle step H (complQueryProj S φ))‖ ^ 2 = _
      rw [← map_sub, LinearIsometry.norm_map, ← map_sub, LinearIsometryEquiv.norm_map, hsplit,
        norm_sq_setQueryProj_add_complQueryProj_pair]
    have hpyth := norm_sq_setQueryProj_add_complQueryProj S (ψ - φ)
    rw [sum_range_succ, sum_range_succ]
    linarith

/-- **Exact Pythagorean bound relating semi-classical detection to unpunctured extraction**:
`semiClassicalFindProb step A H S ≤ 4 * A.queries * extractProb step A H S`. -/
theorem semiClassicalFindProb_le_four_mul_extractProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (S : Finset ι) :
    semiClassicalFindProb step A H S ≤
      4 * (A.queries : ℝ) * extractProb step A H S := by
  by_cases hq : A.queries = 0
  · simp [semiClassicalFindProb, extractProb, hq]
  · have hqne : (A.queries : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have htele := norm_sq_runAt_sub_runPunctured_add_sum step A H S A.queries
    have hterm (k : ℕ) :
        ‖setQueryProj S (runPunctured step A H S k)‖ ^ 2 ≤
          2 * ‖setQueryProj S (A.runAt step H k)‖ ^ 2 +
            2 * ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ ^ 2 := by
      have heq : setQueryProj S (runPunctured step A H S k) =
          setQueryProj S (A.runAt step H k) -
            setQueryProj S (A.runAt step H k - runPunctured step A H S k) := by
        rw [map_sub, sub_sub_cancel]
      have htri : ‖setQueryProj S (runPunctured step A H S k)‖ ≤
          ‖setQueryProj S (A.runAt step H k)‖ +
            ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖ :=
        heq ▸ norm_sub_le _ _
      nlinarith [sq_nonneg (‖setQueryProj S (A.runAt step H k)‖ -
        ‖setQueryProj S (A.runAt step H k - runPunctured step A H S k)‖),
        norm_nonneg (setQueryProj S (runPunctured step A H S k))]
    have hsum :
        semiClassicalFindProb step A H S ≤
          4 * ∑ k ∈ range A.queries, ‖setQueryProj S (A.runAt step H k)‖ ^ 2 := by
      have h1 := sum_le_sum fun k (_ : k ∈ range A.queries) => hterm k
      rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
      change ∑ k ∈ range A.queries, ‖setQueryProj S (runPunctured step A H S k)‖ ^ 2 ≤ _
      linarith [sq_nonneg ‖A.runAt step H A.queries - runPunctured step A H S A.queries‖]
    refine hsum.trans_eq ?_
    simp only [extractProb, hq, ↓reduceIte]
    rw [mul_assoc 4, ← mul_assoc (A.queries : ℝ), mul_inv_cancel₀ hqne, one_mul]

end SemiClassicalO2H

end Cslib.Crypto.QROM
