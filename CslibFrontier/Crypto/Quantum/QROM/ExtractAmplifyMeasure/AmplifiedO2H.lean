/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.RewoundO2H
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.SupportTsum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Amplitude-Amplified O2H Bounds (`O(ε)` Reflection Form)

This module combines the unamplified rewound O2H inequalities from
`CslibFrontier.Crypto.Quantum.QROM.ExtractAmplifyMeasure.RewoundO2H` with the universal
randomized-round BHMT amplitude amplification lower bound from
`CslibFrontier.Foundations.Quantum.AmplitudeAmplification` ([BrassardHoyerMoscaTapp2002],
[BoyerBrassardHoyerTapp1998]). The structure is motivated by the abstract of Ge, Yang, and Yu
([GeYangYu2026], IACR ePrint 2026/2370; metadata and abstract verified from
`https://eprint.iacr.org/2026/2370`, raw PDF not inspected locally due to anti-bot gating; no named
theorem statements of `[GeYangYu2026]` are attributed here).

1. **Parametric and Constant-Factor Punctured Amplified O2H
   (`amplified_punctured_o2h_parametric_deterministic`, `amplified_punctured_o2h_deterministic`,
   `amplified_punctured_o2h`, `advantage_amplified_punctured_o2h_deterministic`,
   `advantage_amplified_punctured_o2h`)**: for any amplification budget `R ≥ 1` and `A.queries ≤ q`,
   `|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ max 1 (√q / R) · (2 P_find + 8 ε_amp,MRM^G + 8 ε_amp,MRM^H)`,
   specializing at `R = ampO2HRounds q = Nat.sqrt q + 1` (or any `q ≤ R²`) to
   `Game.advantage G_G G_H ≤ 2 P_find + 8 ε_amp,MRM^G + 8 ε_amp,MRM^H`.
2. **Symmetric Amplified O2H (`amplified_symmetric_o2h_parametric_deterministic`,
   `amplified_symmetric_o2h_deterministic`, `amplified_symmetric_o2h`,
   `advantage_amplified_symmetric_o2h`)**: drops `semiClassicalFindProb` in favor of four amplified
   extractor probabilities (`amplifiedMRMProb` and `amplifiedExtractProb` on both `G` and `H`):
   `Game.advantage G_G G_H ≤ 8 · (ε_amp,MRM^H + ε_amp,O2H^G + ε_amp,MRM^G + ε_amp,O2H^H)`.

## Model scope

* Both `G`-side and `H`-side amplified extractor terms appear on the right-hand side of every bound.
* `amplifiedMRMProb` and `amplifiedExtractProb` are **abstract Hilbert-space reflection
  probabilities** defined via `Cslib.Quantum.ampAvgProb` (`ampIterate` =
  `stateReflection ∘ goodReflection (· ∈ S)`). Every amplified term — including all four terms in
  `amplified_symmetric_o2h_*` — uses the coherent `S`-membership phase reflection
  `goodReflection (· ∈ S)` (`O_S`).
* Setting `R = ampO2HRounds q = Nat.sqrt q + 1` removes the explicit `q` prefactor from the
  inequality by absorbing `O(√q)` coherent reflection rounds into the `O(q)`-query extractor state,
  corresponding to `O(R · q) = O(q^(3/2))` oracle calls to `G`/`H` plus `O(R) = O(√q)` coherent
  calls to `O_S`. These amplified quantities are not packaged as `QuantumOracleAlg` extractors or
  equipped with a query-bounded reduction interface yet.

## Main definitions

* `Cslib.Crypto.QROM.ampO2HRounds`: canonical amplification round budget `Nat.sqrt q + 1`.
* `Cslib.Crypto.QROM.qromAmplifiedMRMProb`, `Cslib.Crypto.QROM.qromJointAmplifiedMRMProb`,
  `Cslib.Crypto.QROM.qromJointAmplifiedExtractProb`: `ℝ≥0` wrappers for abstract amplified
  extraction probabilities matching `GamePlaying.lean`.

## Main results

* `Cslib.Crypto.QROM.amplified_punctured_o2h_parametric_deterministic`,
  `Cslib.Crypto.QROM.amplified_punctured_o2h_deterministic`,
  `Cslib.Crypto.QROM.amplified_punctured_o2h`: deterministic and probabilistic amplified
  punctured-rewound O2H bounds.
* `Cslib.Crypto.QROM.amplified_symmetric_o2h_parametric_deterministic`,
  `Cslib.Crypto.QROM.amplified_symmetric_o2h_deterministic`,
  `Cslib.Crypto.QROM.amplified_symmetric_o2h`: deterministic and probabilistic symmetric amplified
  O2H bounds (without `semiClassicalFindProb`, still using coherent `O_S` inside `ampAvgProb`).
* `Cslib.Crypto.QROM.advantage_amplified_punctured_o2h_deterministic`,
  `Cslib.Crypto.QROM.advantage_amplified_punctured_o2h`,
  `Cslib.Crypto.QROM.advantage_amplified_symmetric_o2h`: `Cslib.Crypto.Game.advantage` bridges.

## References

* [G. Brassard, P. Høyer, M. Mosca, A. Tapp, *Quantum Amplitude Amplification and
  Estimation*][BrassardHoyerMoscaTapp2002], §2 (`arXiv:quant-ph/0005055v1`).
* [M. Boyer, G. Brassard, P. Høyer, A. Tapp, *Tight Bounds on Quantum
  Searching*][BoyerBrassardHoyerTapp1998], §4 (`arXiv:quant-ph/9605034v1`).
* [J. Ge, K. Yang, Y. Yu, *Extract-Amplify-Measure: Single-Sided and Tight O2H with Applications
  to CCA Security in the Quantum Random Oracle Model*][GeYangYu2026], IACR ePrint 2026/2370
  (abstract motivation only; raw PDF not inspected locally).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib Cslib.Crypto Cslib.Quantum
open scoped BigOperators NNReal

/-! ### Canonical Amplification Round Budget -/

/-- Canonical amplification round budget `Nat.sqrt q + 1`, satisfying `1 ≤ ampO2HRounds q` and
`q ≤ (ampO2HRounds q)²` for all `q : ℕ`. -/
@[expose] def ampO2HRounds (q : ℕ) : ℕ :=
  Nat.sqrt q + 1

/-- `ampO2HRounds q` is always at least `1`. -/
@[simp]
theorem one_le_ampO2HRounds (q : ℕ) : 1 ≤ ampO2HRounds q :=
  Nat.succ_le_succ (Nat.zero_le _)

scoped grind_pattern one_le_ampO2HRounds => ampO2HRounds q

/-- Every query count `q` satisfies `q ≤ (ampO2HRounds q)²`. -/
theorem le_ampO2HRounds_sq (q : ℕ) : q ≤ ampO2HRounds q ^ 2 := by
  have hlt : q < (Nat.sqrt q + 1) * (Nat.sqrt q + 1) := Nat.lt_succ_sqrt q
  rw [ampO2HRounds, sq]
  exact hlt.le

scoped grind_pattern le_ampO2HRounds_sq => ampO2HRounds q

/-! ### Parametric and Constant-Factor Punctured Amplified O2H -/

section AmplifiedPunctured

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem abs_measureProb_sub_le_norm_sq
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (G H : ι → α) (acc : Finset (ι × V × W)) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤ ‖A.init‖ ^ 2 := by
  have hG0 : 0 ≤ measureProb (A.run step G) acc := measureProb_nonneg _ _
  have hH0 : 0 ≤ measureProb (A.run step H) acc := measureProb_nonneg _ _
  have hG1 : measureProb (A.run step G) acc ≤ ‖A.init‖ ^ 2 :=
    (measureProb_le_measureProb_univ _ _).trans_eq (by rw [measureProb_univ, A.norm_run])
  have hH1 : measureProb (A.run step H) acc ≤ ‖A.init‖ ^ 2 :=
    (measureProb_le_measureProb_univ _ _).trans_eq (by rw [measureProb_univ, A.norm_run])
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem amp_min_or {a b c : ℝ} (h : (1 / 8 : ℝ) * min a b ≤ c) :
    a ≤ 8 * c ∨ b ≤ 8 * c :=
  min_le_iff.mp (by linarith)

/-- **Parametric `R`-round Amplified Punctured-Rewound O2H (deterministic)**:
for any amplification budget `R ≥ 1` and query bound `A.queries ≤ q`,
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ max 1 (√q / R) · (2 P_find + 8 ε_amp,MRM^G + 8 ε_amp,MRM^H)`. -/
theorem amplified_punctured_o2h_parametric_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W))
    {q R : ℕ} (hq : A.queries ≤ q) (hR : 1 ≤ R) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      max 1 (Real.sqrt (q : ℝ) / (R : ℝ)) *
        (2 * semiClassicalFindProb step A H S +
          8 * amplifiedMRMProb step A G acc S R + 8 * amplifiedMRMProb step A H acc S R) := by
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hpf0 : 0 ≤ semiClassicalFindProb step A H S := semiClassicalFindProb_nonneg ..
  have hEG0 : 0 ≤ amplifiedMRMProb step A G acc S R := amplifiedMRMProb_nonneg ..
  have hEH0 : 0 ≤ amplifiedMRMProb step A H acc S R := amplifiedMRMProb_nonneg ..
  have htriv := abs_measureProb_sub_le_norm_sq step A G H acc
  have hmax1 : (1 : ℝ) ≤ max 1 (Real.sqrt (q : ℝ) / (R : ℝ)) := le_max_left _ _
  have hmaxq : Real.sqrt (q : ℝ) / (R : ℝ) ≤ max 1 (Real.sqrt (q : ℝ) / (R : ℝ)) := le_max_right _ _
  rcases amp_min_or (amplifiedMRMProb_lower_bound step A G acc S hR) with hsatG | hG
  · nlinarith
  rcases amp_min_or (amplifiedMRMProb_lower_bound step A H acc S hR) with hsatH | hH
  · nlinarith
  have hsqrt_le {x y : ℝ} (hy : 0 ≤ y) (hxy : (R : ℝ) ^ 2 * x ≤ 8 * y) :
      Real.sqrt x ≤ Real.sqrt (8 * y) / (R : ℝ) := by
    have h1 : x ≤ 8 * y / (R : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hRpos 2)]
      linarith
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (by rw [Real.sqrt_div (by positivity), Real.sqrt_sq hRpos.le])
  have hbi := rewound_punctured_o2h_bilinear_deterministic step A hagree acc
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hbi
  have hqR : Real.sqrt (A.queries : ℝ) ≤ Real.sqrt (q : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hq)
  have hsum_le : Real.sqrt (mrmTotalExtractProb step A G acc S) +
      Real.sqrt (mrmTotalExtractProb step A H acc S) ≤
      (Real.sqrt (8 * amplifiedMRMProb step A G acc S R) +
        Real.sqrt (8 * amplifiedMRMProb step A H acc S R)) / (R : ℝ) := by
    rw [add_div]
    exact add_le_add (hsqrt_le hEG0 hG) (hsqrt_le hEH0 hH)
  have hstep : |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      (Real.sqrt (q : ℝ) / (R : ℝ)) *
        (2 * Real.sqrt (semiClassicalFindProb step A H S) *
          (Real.sqrt (8 * amplifiedMRMProb step A G acc S R) +
            Real.sqrt (8 * amplifiedMRMProb step A H acc S R))) := by
    have hprod : 2 * (Real.sqrt (A.queries : ℝ) * Real.sqrt (semiClassicalFindProb step A H S)) *
          (Real.sqrt (mrmTotalExtractProb step A G acc S) +
            Real.sqrt (mrmTotalExtractProb step A H acc S)) ≤
        2 * (Real.sqrt (q : ℝ) * Real.sqrt (semiClassicalFindProb step A H S)) *
          ((Real.sqrt (8 * amplifiedMRMProb step A G acc S R) +
            Real.sqrt (8 * amplifiedMRMProb step A H acc S R)) / (R : ℝ)) := by gcongr
    have hlin : |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
        2 * (Real.sqrt (A.queries : ℝ) * Real.sqrt (semiClassicalFindProb step A H S)) *
          (Real.sqrt (mrmTotalExtractProb step A G acc S) +
            Real.sqrt (mrmTotalExtractProb step A H acc S)) := by linarith
    exact hlin.trans (hprod.trans_eq (by ring))
  have hamG := two_mul_le_add_sq (Real.sqrt (semiClassicalFindProb step A H S))
    (Real.sqrt (8 * amplifiedMRMProb step A G acc S R))
  have hamH := two_mul_le_add_sq (Real.sqrt (semiClassicalFindProb step A H S))
    (Real.sqrt (8 * amplifiedMRMProb step A H acc S R))
  rw [Real.sq_sqrt hpf0, Real.sq_sqrt (by positivity)] at hamG hamH
  have hqr_nn : 0 ≤ Real.sqrt (q : ℝ) / (R : ℝ) := by positivity
  nlinarith

/-- **Constant-Factor Amplified Punctured-Rewound O2H (deterministic)**:
whenever `1 ≤ R` and `A.queries ≤ R²` (in particular for `R = ampO2HRounds A.queries`),
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ 2 P_find + 8 ε_amp,MRM^G + 8 ε_amp,MRM^H`. -/
theorem amplified_punctured_o2h_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W))
    {R : ℕ} (hR : 1 ≤ R) (hRsq : A.queries ≤ R ^ 2) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      2 * semiClassicalFindProb step A H S +
        8 * amplifiedMRMProb step A G acc S R + 8 * amplifiedMRMProb step A H acc S R := by
  have h := amplified_punctured_o2h_parametric_deterministic step A hagree acc
    (q := A.queries) le_rfl hR
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hdiv : Real.sqrt (A.queries : ℝ) / (R : ℝ) ≤ 1 := by
    rw [div_le_one hRpos]
    have hcast : (A.queries : ℝ) ≤ (R : ℝ) ^ 2 := by exact_mod_cast hRsq
    exact (Real.sqrt_le_sqrt hcast).trans_eq (Real.sqrt_sq hRpos.le)
  rwa [max_eq_left hdiv, one_mul] at h

/-- **Constant-Factor Amplified Punctured-Rewound O2H (probabilistic)**:
for any finite joint distribution `μ : PMF Ω` with `(A (z ω)).queries ≤ q` on `μ.support` and any
`R ≥ 1` with `q ≤ R²` (e.g. `R = ampO2HRounds q`),
`|E[P_G] - E[P_H]| ≤ 2 E[P_find] + 8 E[ε_amp,MRM^G] + 8 E[ε_amp,MRM^H]`. -/
theorem amplified_punctured_o2h [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q R : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i)
    (hR : 1 ≤ R) (hRsq : q ≤ R ^ 2) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      2 * (∑ ω : Ω, (μ ω).toReal * semiClassicalFindProb step (A (z ω)) (H ω) (S ω)) +
        8 * (∑ ω : Ω, (μ ω).toReal * amplifiedMRMProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) R) +
        8 * (∑ ω : Ω, (μ ω).toReal *
          amplifiedMRMProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) R) := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])).trans
    (Cslib.Probability.PMF.sum_toReal_mul_mono_support μ fun ω hmem =>
      amplified_punctured_o2h_deterministic step (A (z ω)) (hagree ω hmem) (acc (z ω)) hR
        ((hq ω hmem).trans hRsq))).trans_eq ?_
  simp only [mul_add, sum_add_distrib, mul_left_comm (μ _).toReal, ← mul_sum]

end AmplifiedPunctured

/-! ### Symmetric Amplified O2H (Without `semiClassicalFindProb`, Using Coherent `O_S`) -/

section AmplifiedSymmetric

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- **Parametric Symmetric `R`-round Amplified O2H (deterministic)**:
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ max 1 (q / R²) · 8 · (ε_amp,MRM^H + ε_amp,O2H^G + ε_amp,MRM^G +
ε_amp,O2H^H)`. Drops `semiClassicalFindProb`, while still relying on the coherent `S`-membership
reflection `goodReflection (· ∈ S)` inside all four amplified extractor probabilities. -/
theorem amplified_symmetric_o2h_parametric_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W))
    {q R : ℕ} (hq : A.queries ≤ q) (hR : 1 ≤ R) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      max 1 ((q : ℝ) / (R : ℝ) ^ 2) *
        (8 * (amplifiedMRMProb step A H acc S R + amplifiedExtractProb step A G S R +
          amplifiedMRMProb step A G acc S R + amplifiedExtractProb step A H S R)) := by
  have hR2pos : (0 : ℝ) < (R : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hR) 2
  have hnn1 : 0 ≤ amplifiedMRMProb step A H acc S R := amplifiedMRMProb_nonneg ..
  have hnn2 : 0 ≤ amplifiedExtractProb step A G S R := amplifiedExtractProb_nonneg ..
  have hnn3 : 0 ≤ amplifiedMRMProb step A G acc S R := amplifiedMRMProb_nonneg ..
  have hnn4 : 0 ≤ amplifiedExtractProb step A H S R := amplifiedExtractProb_nonneg ..
  have htriv := abs_measureProb_sub_le_norm_sq step A G H acc
  have hmax1 : (1 : ℝ) ≤ max 1 ((q : ℝ) / (R : ℝ) ^ 2) := le_max_left _ _
  have hmaxq : (q : ℝ) / (R : ℝ) ^ 2 ≤ max 1 ((q : ℝ) / (R : ℝ) ^ 2) := le_max_right _ _
  rcases amp_min_or (amplifiedMRMProb_lower_bound step A H acc S hR) with hs | h1'
  · nlinarith
  rcases amp_min_or (amplifiedExtractProb_lower_bound step A G S hR) with hs | h2'
  · nlinarith
  rcases amp_min_or (amplifiedMRMProb_lower_bound step A G acc S hR) with hs | h3'
  · nlinarith
  rcases amp_min_or (amplifiedExtractProb_lower_bound step A H S hR) with hs | h4'
  · nlinarith
  have hlin := rewound_mrm_o2h_linear_deterministic step A hagree acc
  have hbH := mrmBranchExtractProb_le_total step A H acc S
  have hbG := mrmBranchExtractProb_le_total step A G acc S
  have hdiv : mrmBranchExtractProb step A H acc S + extractProb step A G S +
        mrmBranchExtractProb step A G acc S + extractProb step A H S ≤
      8 * (amplifiedMRMProb step A H acc S R + amplifiedExtractProb step A G S R +
        amplifiedMRMProb step A G acc S R + amplifiedExtractProb step A H S R) / (R : ℝ) ^ 2 := by
    rw [le_div_iff₀ hR2pos]
    nlinarith
  have hqR : (A.queries : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
  have hnn_b : 0 ≤ mrmBranchExtractProb step A H acc S + extractProb step A G S +
      mrmBranchExtractProb step A G acc S + extractProb step A H S :=
    add_nonneg (add_nonneg (add_nonneg (mrmBranchExtractProb_nonneg ..) (extractProb_nonneg ..))
      (mrmBranchExtractProb_nonneg ..)) (extractProb_nonneg ..)
  have hbase : |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      ((q : ℝ) / (R : ℝ) ^ 2) *
        (8 * (amplifiedMRMProb step A H acc S R + amplifiedExtractProb step A G S R +
          amplifiedMRMProb step A G acc S R + amplifiedExtractProb step A H S R)) :=
    hlin.trans ((mul_le_mul hqR hdiv hnn_b (Nat.cast_nonneg q)).trans_eq (by ring))
  exact hbase.trans (mul_le_mul_of_nonneg_right hmaxq (by linarith))

/-- **Constant-Factor Symmetric Amplified O2H (deterministic)**:
whenever `1 ≤ R` and `A.queries ≤ R²`,
`|Pr[A^G ∈ acc] - Pr[A^H ∈ acc]| ≤ 8 * (ε_amp,MRM^H + ε_amp,O2H^G + ε_amp,MRM^G + ε_amp,O2H^H)`. -/
theorem amplified_symmetric_o2h_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) {G H : ι → α} {S : Finset ι}
    (hagree : ∀ i ∉ S, G i = H i) (acc : Finset (ι × V × W))
    {R : ℕ} (hR : 1 ≤ R) (hRsq : A.queries ≤ R ^ 2) :
    |measureProb (A.run step G) acc - measureProb (A.run step H) acc| ≤
      8 * (amplifiedMRMProb step A H acc S R + amplifiedExtractProb step A G S R +
        amplifiedMRMProb step A G acc S R + amplifiedExtractProb step A H S R) := by
  have h := amplified_symmetric_o2h_parametric_deterministic step A hagree acc
    (q := A.queries) le_rfl hR
  have hR2pos : (0 : ℝ) < (R : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hR) 2
  have hdiv : (A.queries : ℝ) / (R : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one hR2pos]
    exact_mod_cast hRsq
  rwa [max_eq_left hdiv, one_mul] at h

/-- **Constant-Factor Symmetric Amplified O2H (probabilistic)**:
for any `μ : PMF Ω` with `(A (z ω)).queries ≤ q` and `q ≤ R²`,
`|E[P_G] - E[P_H]| ≤ 8 * (E[ε_amp,MRM^H] + E[ε_amp,O2H^G] + E[ε_amp,MRM^G] + E[ε_amp,O2H^H])`. -/
theorem amplified_symmetric_o2h [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q R : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i)
    (hR : 1 ≤ R) (hRsq : q ≤ R ^ 2) :
    |(∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (G ω)) (acc (z ω))) -
      (∑ ω : Ω, (μ ω).toReal * measureProb ((A (z ω)).run step (H ω)) (acc (z ω)))| ≤
      8 * ((∑ ω : Ω, (μ ω).toReal * amplifiedMRMProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) R) +
        (∑ ω : Ω, (μ ω).toReal * amplifiedExtractProb step (A (z ω)) (G ω) (S ω) R) +
        (∑ ω : Ω, (μ ω).toReal * amplifiedMRMProb step (A (z ω)) (G ω) (acc (z ω)) (S ω) R) +
        (∑ ω : Ω, (μ ω).toReal * amplifiedExtractProb step (A (z ω)) (H ω) (S ω) R)) := by
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (((abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])).trans
    (Cslib.Probability.PMF.sum_toReal_mul_mono_support μ fun ω hmem =>
      amplified_symmetric_o2h_deterministic step (A (z ω)) (hagree ω hmem) (acc (z ω)) hR
        ((hq ω hmem).trans hRsq))).trans_eq ?_
  simp only [mul_left_comm (μ _).toReal 8, ← mul_sum, mul_add, sum_add_distrib]

end AmplifiedSymmetric

/-! ### `Cslib.Crypto.Game` Game-Playing Bridges -/

section GamePlayingBridges

variable {Ω Z ι V W α : Type*} [Fintype ι] [Fintype V] [Fintype W] [DecidableEq ι]

/-- Nonnegative `R`-round amplified MRM extraction probability in `ℝ≥0`. -/
noncomputable def qromAmplifiedMRMProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) (R : ℕ) : ℝ≥0 :=
  ⟨amplifiedMRMProb step A H acc S R, amplifiedMRMProb_nonneg step A H acc S R⟩

/-- Real coercion of `qromAmplifiedMRMProb`. -/
@[simp, scoped grind =]
theorem coe_qromAmplifiedMRMProb
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (H : ι → α) (acc : Finset (ι × V × W))
    (S : Finset ι) (R : ℕ) :
    (qromAmplifiedMRMProb step A H acc S R : ℝ) = amplifiedMRMProb step A H acc S R := by
  rfl

/-- For subnormalized `‖A.init‖ ≤ 1`, `qromAmplifiedMRMProb ≤ 1`. -/
theorem qromAmplifiedMRMProb_le_one
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    (H : ι → α) (acc : Finset (ι × V × W)) (S : Finset ι) (R : ℕ) :
    qromAmplifiedMRMProb step A H acc S R ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromAmplifiedMRMProb]
  exact amplifiedMRMProb_le_one step A hinit H acc S R

/-- Nonnegative expected `R`-round amplified MRM extraction probability over `μ : PMF Ω`. -/
noncomputable def qromJointAmplifiedMRMProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (R : ℕ) : ℝ≥0 :=
  ⟨∑ ω : Ω, (μ ω).toReal * amplifiedMRMProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) R,
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (amplifiedMRMProb_nonneg ..)⟩

/-- Real coercion of `qromJointAmplifiedMRMProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointAmplifiedMRMProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (R : ℕ) :
    (qromJointAmplifiedMRMProb step μ H S z A acc R : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * amplifiedMRMProb step (A (z ω)) (H ω) (acc (z ω)) (S ω) R := by
  rfl

/-- For subnormalized initial states on `μ.support`, `qromJointAmplifiedMRMProb ≤ 1`. -/
theorem qromJointAmplifiedMRMProb_le_one [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (R : ℕ)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1) :
    qromJointAmplifiedMRMProb step μ H S z A acc R ≤ 1 := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_qromJointAmplifiedMRMProb]
  exact Cslib.Probability.PMF.sum_toReal_mul_le_of_support μ fun ω hmem =>
    amplifiedMRMProb_le_one step (A (z ω)) (hinit ω hmem) (H ω) (acc (z ω)) (S ω) R

/-- Nonnegative expected `R`-round amplified forward O2H extraction probability over `μ`. -/
noncomputable def qromJointAmplifiedExtractProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (R : ℕ) : ℝ≥0 :=
  ⟨∑ ω : Ω, (μ ω).toReal * amplifiedExtractProb step (A (z ω)) (H ω) (S ω) R,
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (amplifiedExtractProb_nonneg ..)⟩

/-- Real coercion of `qromJointAmplifiedExtractProb`. -/
@[simp, scoped grind =]
theorem coe_qromJointAmplifiedExtractProb [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (R : ℕ) :
    (qromJointAmplifiedExtractProb step μ H S z A R : ℝ) =
      ∑ ω : Ω, (μ ω).toReal * amplifiedExtractProb step (A (z ω)) (H ω) (S ω) R := by
  rfl

/-- **Deterministic Amplified Punctured-Rewound `Game.advantage` Hop**:
`Game.advantage G_G G_H ≤ 2 * P_find + 8 * ε_amp,MRM^G + 8 * ε_amp,MRM^H` in `ℝ≥0` at
`R = ampO2HRounds A.queries` (absorbing `O(√q)` coherent `O_S` reflection rounds). -/
theorem advantage_amplified_punctured_o2h_deterministic
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : QuantumOracleAlg ι V W) (hinit : ‖A.init‖ ≤ 1)
    {G H : ι → α} {S : Finset ι} (hagree : ∀ i ∉ S, G i = H i)
    (acc : Finset (ι × V × W)) :
    Game.advantage (fixedOracleGame step A hinit G acc)
      (fixedOracleGame step A hinit H acc) ≤
      2 * qromFindProb step A H S +
        8 * qromAmplifiedMRMProb step A G acc S (ampO2HRounds A.queries) +
        8 * qromAmplifiedMRMProb step A H acc S (ampO2HRounds A.queries) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_stateQromGame, Real.coe_toNNReal _ (measureProb_nonneg _ _),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_qromFindProb, coe_qromAmplifiedMRMProb]
  exact amplified_punctured_o2h_deterministic step A hagree acc
    (one_le_ampO2HRounds A.queries) (le_ampO2HRounds_sq A.queries)

/-- **Probabilistic Amplified Punctured-Rewound `Game.advantage` Hop**:
for any finite joint distribution `μ : PMF Ω` with `(A (z ω)).queries ≤ q`,
`Game.advantage G_G G_H ≤ 2 * E[P_find] + 8 * E[ε_amp,MRM^G] + 8 * E[ε_amp,MRM^H]` in `ℝ≥0` at
`R = ampO2HRounds q` (absorbing `O(√q)` coherent `O_S` reflection rounds). -/
theorem advantage_amplified_punctured_o2h [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      2 * qromJointFindProb step μ H S z A +
        8 * qromJointAmplifiedMRMProb step μ G S z A acc (ampO2HRounds q) +
        8 * qromJointAmplifiedMRMProb step μ H S z A acc (ampO2HRounds q) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_jointQromGame,
    Real.coe_toNNReal _
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_qromJointFindProb,
    coe_qromJointAmplifiedMRMProb]
  exact amplified_punctured_o2h step μ G H S z A acc q (ampO2HRounds q) hq hagree
    (one_le_ampO2HRounds q) (le_ampO2HRounds_sq q)

/-- **Probabilistic Symmetric Amplified `Game.advantage` Hop**:
`Game.advantage G_G G_H ≤ 8 * (E[ε_amp,MRM^H] + E[ε_amp,O2H^G] + E[ε_amp,MRM^G] + E[ε_amp,O2H^H])`
in `ℝ≥0` at `R = ampO2HRounds q` (without `semiClassicalFindProb`, still relying on coherent `O_S`
inside `ampAvgProb`). -/
theorem advantage_amplified_symmetric_o2h [Fintype Ω]
    (step : α → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (μ : PMF Ω) (G H : Ω → ι → α) (S : Ω → Finset ι) (z : Ω → Z)
    (A : Z → QuantumOracleAlg ι V W) (acc : Z → Finset (ι × V × W)) (q : ℕ)
    (hq : ∀ ω ∈ μ.support, (A (z ω)).queries ≤ q)
    (hinit : ∀ ω ∈ μ.support, ‖(A (z ω)).init‖ ≤ 1)
    (hagree : ∀ ω ∈ μ.support, ∀ i ∉ S ω, G ω i = H ω i) :
    Game.advantage (jointQromGame step μ G z A acc hinit)
      (jointQromGame step μ H z A acc hinit) ≤
      8 * (qromJointAmplifiedMRMProb step μ H S z A acc (ampO2HRounds q) +
        qromJointAmplifiedExtractProb step μ G S z A (ampO2HRounds q) +
        qromJointAmplifiedMRMProb step μ G S z A acc (ampO2HRounds q) +
        qromJointAmplifiedExtractProb step μ H S z A (ampO2HRounds q)) := by
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  simp only [succProbability_jointQromGame,
    Real.coe_toNNReal _
      (sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (measureProb_nonneg _ _)),
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, coe_qromJointAmplifiedMRMProb,
    coe_qromJointAmplifiedExtractProb]
  exact amplified_symmetric_o2h step μ G H S z A acc q (ampO2HRounds q) hq hagree
    (one_le_ampO2HRounds q) (le_ampO2HRounds_sq q)

end GamePlayingBridges

/-! ### Inline Non-Vacuity Witness (`q = 2`, Non-Identity Rewinding, Uniform `Bool` PMF) -/

section NonVacuity

private noncomputable def swap02Iso :
    ValueState (Fin 3) Bool Unit →ₗᵢ[ℂ] ValueState (Fin 3) Bool Unit where
  toFun ψ := WithLp.toLp 2 fun (x, v, w) => ψ.ofLp (Equiv.swap (0 : Fin 3) 2 x, v, w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.swap (0 : Fin 3) 2) (Equiv.refl _))
      _ _ fun _ => rfl

private theorem swap02Iso_ket (x : Fin 3) (v : Bool) :
    swap02Iso (ket (x, v, ())) = ket (Equiv.swap (0 : Fin 3) 2 x, v, ()) := by
  ext ⟨y, v', w'⟩
  change (ket (x, v, ())).ofLp (Equiv.swap (0 : Fin 3) 2 y, v', w') = _
  simp only [ket_apply, Prod.mk.injEq]
  have hiff : Equiv.swap (0 : Fin 3) 2 y = x ↔ y = Equiv.swap (0 : Fin 3) 2 x := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_swap]
  simp only [hiff]

private noncomputable def witnessInit : ValueState (Fin 3) Bool Unit :=
  ((1 / 16 : ℝ) : ℂ) • ket ((0 : Fin 3), false, ()) +
    ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 3), false, ())

private noncomputable def witnessAlg : QuantumOracleAlg (Fin 3) Bool Unit where
  queries := 2
  init := witnessInit
  unitary := fun t => if t = 1 then swap02Iso else LinearIsometry.id

private theorem norm_sq_witnessInit : ‖witnessInit‖ ^ 2 = 1 := by
  rw [witnessInit, norm_add_sq (𝕜 := ℂ)]
  have hinner : inner ℂ (ket ((0 : Fin 3), false, ())) (ket ((1 : Fin 3), false, ())) = 0 := by
    rw [PiLp.inner_apply]
    refine sum_eq_zero fun p _ => ?_
    simp only [ket_apply]
    split_ifs with h1 h2
    · exact absurd (congrArg Prod.fst (h1.symm.trans h2)) (by decide)
    · simp
    · simp
    · simp
  rw [inner_smul_left, inner_smul_right, hinner, mul_zero, mul_zero, RCLike.re_to_complex,
    Complex.zero_re, mul_zero, add_zero, norm_smul, norm_smul, norm_ket, norm_ket, mul_one,
    mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 255)]
  norm_num

private theorem witness_runAt_one (F : Fin 3 → Bool) :
    witnessAlg.runAt addStep F 1 =
      ((1 / 16 : ℝ) : ℂ) • ket ((2 : Fin 3), F 0, ()) +
        ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 3), F 1, ()) := by
  have h0 (b : Bool) : (false : Bool) + b = b := by cases b <;> rfl
  change witnessAlg.unitary 1 (valueOracle addStep F (witnessAlg.unitary 0 witnessInit)) = _
  simp only [witnessAlg, zero_ne_one, ↓reduceIte, LinearIsometry.id_apply, witnessInit,
    map_add, map_smul, valueOracle_addStep_ket, h0, swap02Iso_ket, Equiv.swap_apply_left,
    show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]

private theorem witness_run (F : Fin 3 → Bool) (h1 : F 1 = false) (h2 : F 2 = false) :
    witnessAlg.run addStep F =
      ((1 / 16 : ℝ) : ℂ) • ket ((2 : Fin 3), F 0, ()) +
        ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 3), false, ()) := by
  have h0 (b : Bool) : b + (false : Bool) = b := by cases b <;> rfl
  change witnessAlg.unitary 2 (valueOracle addStep F (witnessAlg.runAt addStep F 1)) = _
  rw [witness_runAt_one, h1]
  simp only [witnessAlg, OfNat.ofNat_ne_one, ↓reduceIte, LinearIsometry.id_apply, map_add,
    map_smul, valueOracle_addStep_ket, h1, h2, h0]

private theorem witness_rewind_zero (F : Fin 3 → Bool) (h1 : F 1 = false) (h2 : F 2 = false)
    (v : Bool) :
    rewindAfter addStep witnessAlg F 0 (ket ((2 : Fin 3), v, ())) = ket ((0 : Fin 3), v, ()) ∧
      rewindAfter addStep witnessAlg F 0 (ket ((1 : Fin 3), v, ())) = ket ((1 : Fin 3), v, ()) := by
  have h0 (b : Bool) : b + (false : Bool) = b := by cases b <;> rfl
  have hinv (x : Fin 3) (hx : F (Equiv.swap (0 : Fin 3) 2 x) = false) :
      rewindAfter addStep witnessAlg F 0 (ket (Equiv.swap (0 : Fin 3) 2 x, v, ())) =
        ket (x, v, ()) := by
    unfold rewindAfter
    apply ((isometryEquiv (witnessAlg.unitary 1)).trans
      (runFromEquiv addStep witnessAlg F 1 (witnessAlg.queries - 1))).injective
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply,
      isometryEquiv_apply, runFromEquiv_apply]
    change ket (Equiv.swap (0 : Fin 3) 2 x, v, ()) =
      witnessAlg.unitary 2 (valueOracle addStep F (witnessAlg.unitary 1 (ket (x, v, ()))))
    simp only [witnessAlg, OfNat.ofNat_ne_one, ↓reduceIte, LinearIsometry.id_apply, swap02Iso_ket,
      valueOracle_addStep_ket, hx, h0]
  exact ⟨by simpa only [Equiv.swap_apply_left] using hinv 0 (by simpa using h2),
    by simpa only [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using
      hinv 1 (by simpa [show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using h1)⟩

private theorem witness_setQueryProj_ket (x : Fin 3) (v : Bool) :
    setQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) (ket (x, v, ())) =
      if x = 0 then ket (x, v, ()) else 0 := by
  ext ⟨y, v', w'⟩
  rw [setQueryProj, projOutcomes_apply]
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, mem_singleton]
    by_cases hy : y = 0 <;> simp [hy, ket_apply]
  · simp only [hx, ↓reduceIte, mem_singleton, PiLp.zero_apply]
    by_cases hy : y = 0
    · subst hy
      simp only [↓reduceIte, ket_apply, Prod.mk.injEq, Ne.symm hx, false_and]
    · simp only [hy, ↓reduceIte]

private def witnessAcc : Finset (Fin 3 × Bool × Unit) := {((2 : Fin 3), true, ())}

private theorem witness_measureProb (F : Fin 3 → Bool) (h1 : F 1 = false) (h2 : F 2 = false) :
    measureProb (witnessAlg.run addStep F) witnessAcc = if F 0 then 1 / 256 else 0 := by
  rw [witness_run F h1 h2, witnessAcc, measureProb, sum_singleton]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, Prod.mk.injEq,
    show (2 : Fin 3) ≠ 1 by decide, false_and, ↓reduceIte, mul_zero, add_zero, true_and, and_true]
  cases F 0
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero, norm_zero,
      zero_pow two_ne_zero]
  · simp only [↓reduceIte, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num

private theorem witness_find_prob :
    semiClassicalFindProb addStep witnessAlg (fun _ => false) {0} = 1 / 256 := by
  rw [semiClassicalFindProb]
  change (∑ k ∈ range 2, ‖setQueryProj ({(0 : Fin 3)} : Finset (Fin 3))
    (runPunctured addStep witnessAlg (fun _ => false) {0} k)‖ ^ 2) = 1 / 256
  rw [sum_range_succ, sum_range_one]
  have hrun0 : runPunctured addStep witnessAlg (fun _ => false) {0} 0 = witnessInit := rfl
  have h0 : ‖setQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) witnessInit‖ ^ 2 = 1 / 256 := by
    rw [witnessInit, map_add, map_smul, map_smul, witness_setQueryProj_ket,
      witness_setQueryProj_ket]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, smul_zero, add_zero, norm_smul,
      norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  have hcomp : complQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) witnessInit =
      ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 3), false, ()) := by
    have hsum := setQueryProj_add_complQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) witnessInit
    rw [witnessInit, map_add, map_smul, map_smul, witness_setQueryProj_ket,
      witness_setQueryProj_ket] at hsum
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, smul_zero, add_zero] at hsum
    exact add_left_cancel hsum
  have hrun1 : runPunctured addStep witnessAlg (fun _ => false) {0} 1 =
      ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 3), false + false, ()) := by
    change swap02Iso (valueOracle addStep (fun _ => false)
      (complQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) witnessInit)) = _
    rw [hcomp, map_smul, valueOracle_addStep_ket, map_smul, swap02Iso_ket,
      show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]
  rw [hrun0, h0, hrun1, map_smul, witness_setQueryProj_ket]
  simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, smul_zero, norm_zero,
    zero_pow two_ne_zero, add_zero]

private theorem witness_extract_prob (F : Fin 3 → Bool) :
    extractProb addStep witnessAlg F {0} = 1 / 512 := by
  rw [extractProb]
  change (2 : ℝ)⁻¹ * ∑ k ∈ range 2,
    ‖setQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) (witnessAlg.runAt addStep F k)‖ ^ 2 = 1 / 512
  rw [sum_range_succ, sum_range_one]
  have h0 : ‖setQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) (witnessAlg.runAt addStep F 0)‖ ^ 2 =
      1 / 256 := by
    change ‖setQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) witnessInit‖ ^ 2 = 1 / 256
    rw [witnessInit, map_add, map_smul, map_smul, witness_setQueryProj_ket,
      witness_setQueryProj_ket]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, smul_zero, add_zero, norm_smul,
      norm_ket, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  have h1 : ‖setQueryProj ({(0 : Fin 3)} : Finset (Fin 3)) (witnessAlg.runAt addStep F 1)‖ ^ 2 =
      0 := by
    rw [witness_runAt_one, map_add, map_smul, map_smul, witness_setQueryProj_ket,
      witness_setQueryProj_ket]
    simp only [show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      smul_zero, add_zero, norm_zero, zero_pow two_ne_zero]
  rw [h0, h1]
  norm_num

private theorem witness_proj_acc_ket (x : Fin 3) (v : Bool) :
    projOutcomes (· ∈ witnessAcc) (ket (x, v, ())) =
      if x = 2 ∧ v = true then ket (x, v, ()) else 0 := by
  ext ⟨y, v', w'⟩
  rw [projOutcomes_apply]
  simp only [witnessAcc, mem_singleton, Prod.mk.injEq, and_true]
  by_cases h : x = 2 ∧ v = true
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hy : y = 2 ∧ v' = true
    · rcases hy with ⟨rfl, rfl⟩
      simp [ket_apply]
    · simp [hy, ket_apply]
  · simp only [h, ↓reduceIte, PiLp.zero_apply]
    by_cases hy : y = 2 ∧ v' = true
    · rcases hy with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, ket_apply, Prod.mk.injEq, and_true]
      have hne : ¬((2 : Fin 3) = x ∧ true = v) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
      simp only [hne, ↓reduceIte]
    · simp only [hy, ↓reduceIte]

private theorem witness_mrm_prob (F : Fin 3 → Bool) (h1 : F 1 = false) (h2 : F 2 = false) :
    mrmTotalExtractProb addStep witnessAlg F witnessAcc {0} = 1 / 512 := by
  classical
  rw [mrmTotalExtractProb, mrmBranchExtractProb_eq_pred, mrmComplBranchExtractProb_eq_pred]
  have hrew1 (ψ : ValueState (Fin 3) Bool Unit) : rewindAfter addStep witnessAlg F 1 ψ = ψ := by
    unfold rewindAfter
    apply ((isometryEquiv (witnessAlg.unitary 2)).trans
      (runFromEquiv addStep witnessAlg F 2 (witnessAlg.queries - 2))).injective
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.trans_apply,
      isometryEquiv_apply, runFromEquiv_apply]
    rfl
  have hrun := witness_run F h1 h2
  have hrew_zero := witness_rewind_zero F h1 h2
  have hrun_acc : projOutcomes (· ∈ witnessAcc) (witnessAlg.run addStep F) =
      if F 0 then ((1 / 16 : ℝ) : ℂ) • ket ((2 : Fin 3), true, ()) else 0 := by
    rw [hrun, map_add, map_smul, map_smul, witness_proj_acc_ket, witness_proj_acc_ket]
    simp only [show (1 : Fin 3) ≠ 2 by decide, false_and, ↓reduceIte, smul_zero, add_zero]
    cases F 0 <;> simp
  have hrun_nacc : projOutcomes (· ∉ witnessAcc) (witnessAlg.run addStep F) =
      if F 0 then ((Real.sqrt 255 / 16 : ℝ) : ℂ) • ket ((1 : Fin 3), false, ())
      else witnessAlg.run addStep F := by
    have hsum := projOutcomes_add_projOutcomes_not (· ∈ witnessAcc) (witnessAlg.run addStep F)
    rw [hrun_acc] at hsum
    cases hF0 : F 0
    · simp only [hF0, Bool.false_eq_true, ↓reduceIte, zero_add] at hsum ⊢
      exact hsum
    · simp only [hF0, ↓reduceIte] at hsum ⊢
      exact add_left_cancel (by simpa only [hF0] using hsum.trans hrun)
  rw [mrmPredExtractProb, mrmPredExtractProb]
  change (2 : ℝ)⁻¹ * (∑ k ∈ range 2, ‖setQueryProj ({(0 : Fin 3)} : Finset (Fin 3))
        (rewindAfter addStep witnessAlg F k
          (projOutcomes (· ∈ witnessAcc) (witnessAlg.run addStep F)))‖ ^ 2) +
    (2 : ℝ)⁻¹ * (∑ k ∈ range 2, ‖setQueryProj ({(0 : Fin 3)} : Finset (Fin 3))
        (rewindAfter addStep witnessAlg F k
          (projOutcomes (· ∉ witnessAcc) (witnessAlg.run addStep F)))‖ ^ 2) =
    1 / 512
  rw [sum_range_succ, sum_range_one, sum_range_succ, sum_range_one, hrun_acc, hrun_nacc, hrew1,
    hrew1]
  cases hF0 : F 0
  · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, norm_zero, zero_pow two_ne_zero,
      add_zero, mul_zero, zero_add, hrun, hF0, map_add, map_smul, (hrew_zero false).1,
      (hrew_zero false).2, witness_setQueryProj_ket, show (2 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 0 by decide, smul_zero, norm_smul, norm_ket, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    norm_num
  · simp only [↓reduceIte, map_smul, (hrew_zero true).1, (hrew_zero false).2,
      witness_setQueryProj_ket, show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide,
      smul_zero, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero, norm_smul, norm_ket,
      mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num

private theorem witness_ampAvg_two_le {κ : Type*} [Fintype κ] (ψ : EuclideanSpace ℂ κ)
    (good : κ → Prop) [DecidablePred good] (hnorm : ‖ψ‖ ^ 2 = 1)
    (hprob : measureProb ψ (univ.filter good) = 1 / 512) :
    ampAvgProb ψ good 2 ≤ 5 / 512 := by
  have h1 : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
  have hψ0 : ψ ≠ 0 := fun h => by
    rw [h, norm_zero] at h1
    norm_num at h1
  set θ := ampAngle ψ good
  have hsin_sq : Real.sin θ ^ 2 = 1 / 512 := by
    rw [sin_ampAngle hψ0, h1, div_one, norm_projOutcomes_sq, hprob]
  rw [ampAvgProb_eq_avg_sin_sq _ _ (by omega), h1, one_pow, one_mul, sum_range_succ, sum_range_one]
  change ((2 : ℕ) : ℝ)⁻¹ *
      (Real.sin ((2 * (0 : ℕ) + 1) * θ) ^ 2 + Real.sin ((2 * (1 : ℕ) + 1) * θ) ^ 2) ≤ 5 / 512
  rw [show (2 * ((0 : ℕ) : ℝ) + 1) * θ = θ by ring,
    show (2 * ((1 : ℕ) : ℝ) + 1) * θ = 3 * θ by norm_num, Real.sin_three_mul]
  have h3 : (3 * Real.sin θ - 4 * Real.sin θ ^ 3) ^ 2 =
      Real.sin θ ^ 2 * (3 - 4 * Real.sin θ ^ 2) ^ 2 := by ring
  rw [h3, hsin_sq]
  norm_num

private theorem witness_adv_eq :
    let μ : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
    let G : Bool → Fin 3 → Bool := fun b => if b then (fun x => decide (x = 0)) else fun _ => false
    let H : Bool → Fin 3 → Bool := fun _ _ => false
    let hinit : ∀ b ∈ μ.support, ‖witnessAlg.init‖ ≤ 1 := fun _ _ => by
      change ‖witnessInit‖ ≤ 1
      nlinarith [norm_sq_witnessInit, norm_nonneg witnessInit]
    (Game.advantage (jointQromGame addStep μ G id (fun _ => witnessAlg) (fun _ => witnessAcc) hinit)
      (jointQromGame addStep μ H id (fun _ => witnessAlg) (fun _ => witnessAcc) hinit) : ℝ) =
      1 / 512 := by
  intro μ G H hinit
  simp only [Game.coe_advantage, succProbability_jointQromGame,
    Fintype.sum_bool, μ, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat, G, H, ↓reduceIte, Bool.false_eq_true,
    witness_measureProb (fun x => decide (x = 0)) rfl rfl,
    witness_measureProb (fun _ => false) rfl rfl]
  norm_num

-- Non-vacuity check 1 (`q = 2`, non-identity `unitary 1 = swap02Iso`, uniform `Bool` PMF):
-- `rewindAfter ... 0 ≠ id`, `0 < 1/512 = Adv ≤ RHS < 1` for `advantage_rewound_mrm_o2h` and
-- `advantage_rewound_punctured_o2h`.
private example :
    let μ : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
    let G : Bool → Fin 3 → Bool := fun b => if b then (fun x => decide (x = 0)) else fun _ => false
    let H : Bool → Fin 3 → Bool := fun _ _ => false
    let S : Bool → Finset (Fin 3) := fun _ => {0}
    let hinit : ∀ b ∈ μ.support, ‖witnessAlg.init‖ ≤ 1 := fun _ _ => by
      change ‖witnessInit‖ ≤ 1
      nlinarith [norm_sq_witnessInit, norm_nonneg witnessInit]
    let adv := Game.advantage
      (jointQromGame addStep μ G id (fun _ => witnessAlg) (fun _ => witnessAcc) hinit)
      (jointQromGame addStep μ H id (fun _ => witnessAlg) (fun _ => witnessAcc) hinit)
    let rhs1 : ℝ≥0 := ((2 : ℕ) : ℝ≥0) *
      (qromJointMRMProb addStep μ H S id (fun _ => witnessAlg) (fun _ => witnessAcc) +
        qromJointExtractProb addStep μ G S id (fun _ => witnessAlg) +
        qromJointMRMProb addStep μ G S id (fun _ => witnessAlg) (fun _ => witnessAcc) +
        qromJointExtractProb addStep μ H S id (fun _ => witnessAlg))
    let rhs2 : ℝ≥0 := NNReal.sqrt ((2 : ℕ) : ℝ≥0) *
      (2 * qromJointFindProb addStep μ H S id (fun _ => witnessAlg) +
        qromJointMRMProb addStep μ G S id (fun _ => witnessAlg) (fun _ => witnessAcc) +
        qromJointMRMProb addStep μ H S id (fun _ => witnessAlg) (fun _ => witnessAcc))
    rewindAfter addStep witnessAlg (G true) 0 (ket ((2 : Fin 3), true, ())) =
        ket ((0 : Fin 3), true, ()) ∧
      (adv : ℝ) = 1 / 512 ∧ (0 : ℝ) < (adv : ℝ) ∧
      adv ≤ rhs1 ∧ (rhs1 : ℝ) < 1 ∧ adv ≤ rhs2 ∧ (rhs2 : ℝ) < 1 := by
  intro μ G H S hinit adv rhs1 rhs2
  have hagree : ∀ b ∈ μ.support, ∀ i ∉ S b, G b i = H b i := fun b _ i hi => by
    have hne : i ≠ 0 := by simpa [S] using hi
    cases b <;> simp [G, H, hne]
  have hbound1 := advantage_rewound_mrm_o2h addStep μ G H S id (fun _ => witnessAlg)
    (fun _ => witnessAcc) 2 (fun _ _ => le_rfl) hinit hagree
  have hbound2 := advantage_rewound_punctured_o2h addStep μ G H S id (fun _ => witnessAlg)
    (fun _ => witnessAcc) 2 (fun _ _ => le_rfl) hinit hagree
  have hfindJ : (qromJointFindProb addStep μ H S id (fun _ => witnessAlg) : ℝ) = 1 / 256 := by
    simp only [coe_qromJointFindProb, Fintype.sum_bool, μ,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, H, S, witness_find_prob]
    norm_num
  have hextJ (O : Bool → Fin 3 → Bool) :
      (qromJointExtractProb addStep μ O S id (fun _ => witnessAlg) : ℝ) = 1 / 512 := by
    simp only [coe_qromJointExtractProb, Fintype.sum_bool, μ,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, S, witness_extract_prob]
    norm_num
  have hmrmJ (O : Bool → Fin 3 → Bool) (h1 : ∀ b, O b 1 = false) (h2 : ∀ b, O b 2 = false) :
      (qromJointMRMProb addStep μ O S id (fun _ => witnessAlg) (fun _ => witnessAcc) : ℝ) =
        1 / 512 := by
    simp only [coe_qromJointMRMProb, Fintype.sum_bool, μ,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, S,
      witness_mrm_prob (O true) (h1 true) (h2 true),
      witness_mrm_prob (O false) (h1 false) (h2 false)]
    norm_num
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr1 : (rhs1 : ℝ) < 1 := by
    dsimp only [rhs1]
    simp only [NNReal.coe_mul, NNReal.coe_add, Nat.cast_ofNat, hextJ,
      hmrmJ G (fun b => by cases b <;> rfl) (fun b => by cases b <;> rfl),
      hmrmJ H (fun _ => rfl) (fun _ => rfl)]
    norm_num
  have hr2 : (rhs2 : ℝ) < 1 := by
    dsimp only [rhs2]
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, Real.coe_sqrt,
      Nat.cast_ofNat, hfindJ,
      hmrmJ G (fun b => by cases b <;> rfl) (fun b => by cases b <;> rfl),
      hmrmJ H (fun _ => rfl) (fun _ => rfl)]
    nlinarith
  exact ⟨(witness_rewind_zero (G true) rfl rfl true).1, witness_adv_eq,
    witness_adv_eq ▸ by norm_num, hbound1, hr1, hbound2, hr2⟩

-- Non-vacuity check 2 (same `q = 2` non-identity witness):
-- `0 < 1/512 = Adv ≤ RHS < 1` for `advantage_amplified_punctured_o2h` and
-- `advantage_amplified_symmetric_o2h`.
private example :
    let μ : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
    let G : Bool → Fin 3 → Bool := fun b => if b then (fun x => decide (x = 0)) else fun _ => false
    let H : Bool → Fin 3 → Bool := fun _ _ => false
    let S : Bool → Finset (Fin 3) := fun _ => {0}
    let hinit : ∀ b ∈ μ.support, ‖witnessAlg.init‖ ≤ 1 := fun _ _ => by
      change ‖witnessInit‖ ≤ 1
      nlinarith [norm_sq_witnessInit, norm_nonneg witnessInit]
    let adv := Game.advantage
      (jointQromGame addStep μ G id (fun _ => witnessAlg) (fun _ => witnessAcc) hinit)
      (jointQromGame addStep μ H id (fun _ => witnessAlg) (fun _ => witnessAcc) hinit)
    let rhs1 : ℝ≥0 := 2 * qromJointFindProb addStep μ H S id (fun _ => witnessAlg) +
      8 * qromJointAmplifiedMRMProb addStep μ G S id (fun _ => witnessAlg) (fun _ => witnessAcc)
        (ampO2HRounds 2) +
      8 * qromJointAmplifiedMRMProb addStep μ H S id (fun _ => witnessAlg) (fun _ => witnessAcc)
        (ampO2HRounds 2)
    let rhs2 : ℝ≥0 := 8 *
      (qromJointAmplifiedMRMProb addStep μ H S id (fun _ => witnessAlg) (fun _ => witnessAcc)
          (ampO2HRounds 2) +
        qromJointAmplifiedExtractProb addStep μ G S id (fun _ => witnessAlg) (ampO2HRounds 2) +
        qromJointAmplifiedMRMProb addStep μ G S id (fun _ => witnessAlg) (fun _ => witnessAcc)
          (ampO2HRounds 2) +
        qromJointAmplifiedExtractProb addStep μ H S id (fun _ => witnessAlg) (ampO2HRounds 2))
    (adv : ℝ) = 1 / 512 ∧ (0 : ℝ) < (adv : ℝ) ∧
      adv ≤ rhs1 ∧ (rhs1 : ℝ) < 1 ∧ adv ≤ rhs2 ∧ (rhs2 : ℝ) < 1 := by
  intro μ G H S hinit adv rhs1 rhs2
  have hagree : ∀ b ∈ μ.support, ∀ i ∉ S b, G b i = H b i := fun b _ i hi => by
    have hne : i ≠ 0 := by simpa [S] using hi
    cases b <;> simp [G, H, hne]
  have hbound1 := advantage_amplified_punctured_o2h addStep μ G H S id (fun _ => witnessAlg)
    (fun _ => witnessAcc) 2 (fun _ _ => le_rfl) hinit hagree
  have hbound2 := advantage_amplified_symmetric_o2h addStep μ G H S id (fun _ => witnessAlg)
    (fun _ => witnessAcc) 2 (fun _ _ => le_rfl) hinit hagree
  have hfindJ : (qromJointFindProb addStep μ H S id (fun _ => witnessAlg) : ℝ) = 1 / 256 := by
    simp only [coe_qromJointFindProb, Fintype.sum_bool, μ,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, H, S, witness_find_prob]
    norm_num
  have hrounds : ampO2HRounds 2 = 2 := by
    have h1 := Nat.sqrt_le 2
    have h2 := Nat.lt_succ_sqrt 2
    rw [ampO2HRounds]
    nlinarith
  have hampMJ (O : Bool → Fin 3 → Bool) (h1 : ∀ b, O b 1 = false) (h2 : ∀ b, O b 2 = false) :
      (qromJointAmplifiedMRMProb addStep μ O S id (fun _ => witnessAlg) (fun _ => witnessAcc)
        (ampO2HRounds 2) : ℝ) ≤ 5 / 512 := by
    have hpt (b : Bool) :
        amplifiedMRMProb addStep witnessAlg (O b) witnessAcc {0} (ampO2HRounds 2) ≤ 5 / 512 := by
      rw [amplifiedMRMProb, hrounds]
      exact witness_ampAvg_two_le _ _
        ((norm_sq_mrmCoherentState addStep witnessAlg (O b) witnessAcc (by decide)).trans
          norm_sq_witnessInit)
        ((measureProb_mrmCoherentState ..).trans (witness_mrm_prob (O b) (h1 b) (h2 b)))
    simp only [coe_qromJointAmplifiedMRMProb, Fintype.sum_bool, μ,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, S]
    linarith [hpt true, hpt false]
  have hampEJ (O : Bool → Fin 3 → Bool) :
      (qromJointAmplifiedExtractProb addStep μ O S id (fun _ => witnessAlg)
        (ampO2HRounds 2) : ℝ) ≤ 5 / 512 := by
    have hpt (b : Bool) :
        amplifiedExtractProb addStep witnessAlg (O b) {0} (ampO2HRounds 2) ≤ 5 / 512 := by
      rw [amplifiedExtractProb, hrounds]
      exact witness_ampAvg_two_le _ _
        ((norm_sq_o2hCoherentState addStep witnessAlg (O b) (by decide)).trans norm_sq_witnessInit)
        ((measureProb_o2hCoherentState ..).trans (witness_extract_prob (O b)))
    simp only [coe_qromJointAmplifiedExtractProb, Fintype.sum_bool, μ,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, S]
    linarith [hpt true, hpt false]
  have hr1 : (rhs1 : ℝ) < 1 := by
    simp only [rhs1, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, hfindJ]
    linarith [hampMJ G (fun b => by cases b <;> rfl) (fun b => by cases b <;> rfl),
      hampMJ H (fun _ => rfl) (fun _ => rfl)]
  have hr2 : (rhs2 : ℝ) < 1 := by
    simp only [rhs2, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith [hampMJ H (fun _ => rfl) (fun _ => rfl), hampEJ G,
      hampMJ G (fun b => by cases b <;> rfl) (fun b => by cases b <;> rfl), hampEJ H]
  exact ⟨witness_adv_eq, witness_adv_eq ▸ by norm_num, hbound1, hr1, hbound2, hr2⟩

end NonVacuity

end Cslib.Crypto.QROM
