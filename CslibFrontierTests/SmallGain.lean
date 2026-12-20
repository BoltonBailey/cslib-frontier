/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the small-gain certificates)

import CslibFrontier.Algorithms.LinearAlgebra.SmallGainCertificate
import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Tests for the banded small-gain certificates

Every acceptance and rejection is closed by `decide +kernel`; the stability statements come from
`Cslib.LinearAlgebra.RatLTI.feedback_isHurwitz_of_loopGainCheck`, with the Hurwitz property of
each part from a Lyapunov certificate.

* **The counterexample.** Two copies of `G(s) = 2 / (s + 1)` in positive feedback: each part is
  stable, but the closed-loop state matrix `[[-1, 2], [2, -1]]` has the eigenvalue `1`. The loop
  gain is `4` at `ω = 0`, and the check rejects every band list (by soundness, since the loop is
  unstable), in particular the single band `[0, ∞)`.
* **A loop that passes only with banding.** `G₁(s) = 2 / (s + 1)` (a low-pass, peak `|G₁|² = 4`
  at `ω = 0`) and `G₂(s) = 2 s / (s + 100)` (a high-pass, `|G₂|² → 4` as `ω → ∞`), in positive
  feedback. With the bands `[0, 10]` and `[10, ∞)` the products of the per-band bounds are
  `4 · 1/25` and `1/25 · 4`, both below `1`, so the loop is internally stable. A single band
  `[0, ∞)` is rejected for every pair of bounds: `|G₁(0)|² = 4` and `|G₂(1000 i)|² = 400/101`.
* **An LC input filter feeding a negative-resistance load.** The filter is a series inductor
  `L = 1` with resistance `R = 1/10` and a shunt capacitor `C = 1` (normalized units), with the
  input source shorted; its output impedance is `Z(s) = (s + 1/10) / (s² + s/10 + 1)`, with peak
  `|Z|² ≈ 101.00002` near `ω = 1`. The load draws `i = g v`, the incremental conductance
  `g = -P/V²` of a constant-power load linearized at its operating point. The loop is `v = Z i_in`,
  `i_in = -g v`: negative feedback with `G₂ = g`. For `g = -1/12` the single band `[0, ∞)` with
  bounds `102` and `1/143` certifies stability (Middlebrook's condition `|Z g| < 1`). For
  `g = -1/5` the closed-loop state matrix has trace `1/10 > 0`, so it is not Hurwitz, and the
  check rejects every band list. The exact stability boundary of this loop is `|g| = R C / L =
  1/10`; the small-gain bound `|g| < 1 / max |Z| ≈ 0.0995` is close to it.
* **Robust stability.** `M(s) = 1/2 · 1 / (s + 1)` has `|M| ≤ 1/2`; the check `|M| < 1` accepts, so
  `M` in a loop with any stable SISO `Δ` of gain at most `1` is internally stable.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SmallGain

open Complex Matrix Cslib.LinearAlgebra Mathlib.Tactic.Matrix
open Cslib.ForMathlib.Matrix (IsHurwitz)
open Cslib.ForMathlib.LTISystem (WellPosed feedback wellPosed_of_D_eq_zero feedback_A_of_D_eq_zero)

/-! ### Helpers -/

/-- A real square matrix with a complex eigenvector for an eigenvalue in `re μ ≥ 0` is not
Hurwitz. -/
private theorem not_isHurwitz_of_mulVec_eq_zero {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} {μ : ℂ} (hμ : 0 ≤ μ.re) {v : k → ℂ} (hv : v ≠ 0)
    (h : (μ • (1 : Matrix k k ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ v = 0) : ¬ IsHurwitz A := by
  intro hA
  have hdet := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, h⟩
  have hs : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  exact absurd (hA μ hs) (not_lt.2 hμ)

/-- The trace of a Hurwitz matrix, the sum of its eigenvalues, is at most `0`. -/
private theorem trace_nonpos_of_isHurwitz {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : IsHurwitz A) : A.trace ≤ 0 := by
  have hre : (A.map (algebraMap ℝ ℂ)).trace.re = A.trace := by
    simp [Matrix.trace, Complex.re_sum]
  rw [← hre, Matrix.trace_eq_sum_roots_charpoly]
  have hroots : ∀ μ ∈ (A.map (algebraMap ℝ ℂ)).charpoly.roots, μ.re < 0 := fun μ hμ =>
    Matrix.isHurwitz_iff_isRoot_charpoly.1 hA μ (by
      rw [← Matrix.charpoly_map]
      exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hμ)
  generalize (A.map (algebraMap ℝ ℂ)).charpoly.roots = r at hroots
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a r ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    have := hroots a (Multiset.mem_cons_self a r)
    have := ih fun μ hμ => hroots μ (Multiset.mem_cons_of_mem hμ)
    linarith

/-- A `0 × 0` matrix is Hurwitz: its spectrum is empty. -/
private theorem isHurwitz_fin_zero (A : Matrix (Fin 0) (Fin 0) ℝ) : IsHurwitz A := fun _ hμ =>
  absurd (isUnit_of_subsingleton _) (spectrum.mem_iff.1 hμ)

/-- `ẋ = -x + u`, `y = 2 x`: `G(s) = 2 / (s + 1)`. -/
def lowPass : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[2]], [[0]]⟩

/-- `P = 1` and `-(Aᵀ P + P A) = 2` for `A = -1`. -/
def lowPassCert : LyapunovCert := ⟨⟨[[1]], [1]⟩, ⟨[[1]], [2]⟩⟩

theorem lowPassCert_ok : lowPassCert.check 1 lowPass.A [[1]] = true := by decide +kernel

theorem isHurwitz_lowPass : IsHurwitz lowPass.toSystem.A :=
  isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check lowPassCert_ok)

/-- The low-pass has no direct feedthrough. -/
theorem D_lowPass : lowPass.toSystem.D = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [lowPass, RatLTI.toSystem, ofLists_apply, ofList_apply]

theorem wellPosed_lowPass {k : ℕ} (G₂ : RatLTI k 1 1) (σ : ℚ) :
    WellPosed lowPass.toSystem G₂.toSystem σ :=
  wellPosed_of_D_eq_zero _ _ D_lowPass

/-! ### The counterexample -/

/-- The positive-feedback loop of two copies of `2 / (s + 1)` has the eigenvalue `1`. -/
theorem not_isHurwitz_counterexample :
    ¬ IsHurwitz (feedback lowPass.toSystem lowPass.toSystem ((1 : ℚ) : ℝ)
      (wellPosed_lowPass lowPass 1)).A := by
  rw [feedback_A_of_D_eq_zero _ _ _ D_lowPass]
  refine not_isHurwitz_of_mulVec_eq_zero (μ := 1) (by simp) (v := fun _ => 1)
    (fun h => one_ne_zero (congrFun h (Sum.inl 0))) ?_
  ext x
  rcases x with x | x <;> fin_cases x <;>
    simp [lowPass, RatLTI.toSystem, ofLists_apply, ofList_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply, Matrix.sub_apply, Matrix.mul_apply] <;> norm_num

/-- **The counterexample is rejected for every band list**, by soundness of the check. -/
theorem counterexample_rejected (bands : List LoopBand) :
    loopGainCheck lowPass lowPass 1 bands = false := by
  by_contra h
  exact not_isHurwitz_counterexample (RatLTI.feedback_isHurwitz_of_loopGainCheck _
    isHurwitz_lowPass isHurwitz_lowPass (Bool.not_eq_false _ ▸ h))

/-- The single band `[0, ∞)` with the bounds `|G|² ≤ 4` is rejected (`σ² · 16 > 1`). -/
example : loopGainCheck lowPass lowPass 1 [⟨0, 4, 4⟩] = false := by decide +kernel

/-! ### A loop that passes only with banding -/

/-- `ẋ = -100 x + u`, `y = -200 x + 2 u`: `G₂(s) = 2 - 200 / (s + 100) = 2 s / (s + 100)`. -/
def highPass : RatLTI 1 1 1 := ⟨[[-100]], [[1]], [[-200]], [[2]]⟩

/-- `P = 1` and `-(Aᵀ P + P A) = 200` for `A = -100`. -/
def highPassCert : LyapunovCert := ⟨⟨[[1]], [1]⟩, ⟨[[1]], [200]⟩⟩

theorem highPassCert_ok : highPassCert.check 1 highPass.A [[1]] = true := by decide +kernel

theorem isHurwitz_highPass : IsHurwitz highPass.toSystem.A :=
  isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check highPassCert_ok)

/-- The bands `[0, 10]` and `[10, ∞)`: on the first `|G₁|² ≤ 4`, `|G₂|² ≤ 1/25`; on the second
`|G₁|² ≤ 1/25`, `|G₂|² ≤ 4`. -/
def splitBands : List LoopBand := [⟨0, 4, 1 / 25⟩, ⟨10, 1 / 25, 4⟩]

theorem splitBands_ok : loopGainCheck lowPass highPass 1 splitBands = true := by decide +kernel

/-- **The banded loop is internally stable.** -/
theorem isHurwitz_banded :
    IsHurwitz (feedback lowPass.toSystem highPass.toSystem ((1 : ℚ) : ℝ)
      (wellPosed_lowPass highPass 1)).A :=
  RatLTI.feedback_isHurwitz_of_loopGainCheck _ isHurwitz_lowPass isHurwitz_highPass splitBands_ok

/-- `|G₁(0)|² = 4`. -/
theorem lowPass_point : lowPass.pointOk ⟨0, none⟩ 0 = true ∧ lowPass.sqGainAt 0 0 0 = 4 := by
  decide +kernel

/-- `|G₂(1000 i)|² = 400 / 101`. -/
theorem highPass_point :
    highPass.pointOk ⟨0, none⟩ 1000 = true ∧ highPass.sqGainAt 0 0 1000 = 400 / 101 := by
  decide +kernel

/-- **No single band works**: the bound on `|G₁|²` is at least `|G₁(0)|² = 4` and the bound on
`|G₂|²` at least `|G₂(1000 i)|² = 400/101`, so their product exceeds `1`. -/
theorem single_band_rejected (a b : ℚ) :
    loopGainCheck lowPass highPass 1 [⟨0, a, b⟩] = false := by
  by_contra h
  simp only [Bool.not_eq_false, loopGainCheck, coverBands, Bool.and_eq_true, decide_eq_true_eq,
    List.all_cons, List.all_nil, Bool.and_true, List.head?_cons, Option.map_some] at h
  obtain ⟨-, ⟨h₁, h₂⟩, hab⟩ := h
  have e₁ := lowPass.sq_norm_le_of_gainLe h₁ (ω := ((0 : ℚ) : ℝ))
    (lowPass.sq_norm_eq_sqGainAt lowPass_point.1 0 0).1
  have e₂ := highPass.sq_norm_le_of_gainLe h₂ (ω := ((1000 : ℚ) : ℝ))
    (highPass.sq_norm_eq_sqGainAt highPass_point.1 0 0).1
  rw [(lowPass.sq_norm_eq_sqGainAt lowPass_point.1 0 0).2.2, lowPass_point.2] at e₁
  rw [(highPass.sq_norm_eq_sqGainAt highPass_point.1 0 0).2.2, highPass_point.2] at e₂
  have e₁' : (4 : ℚ) ≤ a := by exact_mod_cast e₁
  have e₂' : (400 / 101 : ℚ) ≤ b := by exact_mod_cast e₂
  nlinarith

/-! ### An LC input filter feeding a negative-resistance load -/

/-- The filter's output impedance: state `(i_L, v)`, `i_L' = -i_L / 10 - v`, `v' = i_L + i_in`,
output `v`. `Z(s) = (s + 1/10) / (s² + s/10 + 1)`. -/
def lcFilter : RatLTI 2 1 1 := ⟨[[-1 / 10, -1], [1, 0]], [[0], [1]], [[0, 1]], [[0]]⟩

/-- `P = [[10, 1/2], [1/2, 201/20]] = L diag (10, 401/40) Lᵀ` with `L = [[1, 0], [1/20, 1]]`,
and `-(Aᵀ P + P A) = 1`. -/
def lcFilterCert : LyapunovCert := ⟨⟨[[1], [1 / 20, 1]], [10, 401 / 40]⟩, ⟨[[1], [0, 1]], [1, 1]⟩⟩

theorem lcFilterCert_ok :
    lcFilterCert.check 2 lcFilter.A [[10, 1 / 2], [1 / 2, 201 / 20]] = true := by decide +kernel

theorem isHurwitz_lcFilter : IsHurwitz lcFilter.toSystem.A :=
  isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check lcFilterCert_ok)

/-- The LC filter has no direct feedthrough. -/
theorem D_lcFilter : lcFilter.toSystem.D = 0 := by
  ext i j
  fin_cases i; fin_cases j
  simp [lcFilter, RatLTI.toSystem, ofLists_apply, ofList_apply]

theorem wellPosed_lcFilter {k : ℕ} (G₂ : RatLTI k 1 1) (σ : ℚ) :
    WellPosed lcFilter.toSystem G₂.toSystem σ :=
  wellPosed_of_D_eq_zero _ _ D_lcFilter

/-- The load's incremental conductance `g` as a system without state. -/
def load (g : ℚ) : RatLTI 0 1 1 := ⟨[], [], [[]], [[g]]⟩

/-- The stable load, `g = -1/12`: `|Z|² ≤ 102` and `|g|² ≤ 1/143` on `[0, ∞)`. -/
theorem lc_stable_ok : loopGainCheck lcFilter (load (-1 / 12)) (-1) [⟨0, 102, 1 / 143⟩] = true := by
  decide +kernel

/-- **The filter with the load `g = -1/12` is internally stable.** -/
theorem isHurwitz_lc_stable :
    IsHurwitz (feedback lcFilter.toSystem (load (-1 / 12)).toSystem ((-1 : ℚ) : ℝ)
      (wellPosed_lcFilter _ _)).A :=
  RatLTI.feedback_isHurwitz_of_loopGainCheck _ isHurwitz_lcFilter (isHurwitz_fin_zero _)
    lc_stable_ok

/-- **The filter with the load `g = -1/5` is unstable**: the closed-loop state matrix
`[[-1/10, -1], [1, 1/5]]` has trace `1/10 > 0`. -/
theorem not_isHurwitz_lc_unstable :
    ¬ IsHurwitz (feedback lcFilter.toSystem (load (-1 / 5)).toSystem ((-1 : ℚ) : ℝ)
      (wellPosed_lcFilter _ _)).A := by
  intro h
  have ht := trace_nonpos_of_isHurwitz h
  rw [feedback_A_of_D_eq_zero _ _ _ D_lcFilter, Matrix.trace_fromBlocks] at ht
  simp [lcFilter, load, RatLTI.toSystem, ofLists_apply, ofList_apply, Matrix.trace,
    Fin.sum_univ_two, Matrix.mul_apply] at ht
  norm_num at ht

/-- **The unstable load is rejected for every band list**, by soundness. -/
theorem lc_unstable_rejected (bands : List LoopBand) :
    loopGainCheck lcFilter (load (-1 / 5)) (-1) bands = false := by
  by_contra h
  exact not_isHurwitz_lc_unstable (RatLTI.feedback_isHurwitz_of_loopGainCheck _
    isHurwitz_lcFilter (isHurwitz_fin_zero _) (Bool.not_eq_false _ ▸ h))

/-! ### Robust stability against a unit-bounded block -/

/-- `ẋ = -x + u`, `y = x / 2`: `M(s) = 1 / (2 (s + 1))`, `|M| ≤ 1/2`. Its feedthrough `[[0]]` is
the low-pass's, so `D_lowPass` also proves `halfLowPass.toSystem.D = 0`. -/
def halfLowPass : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[1 / 2]], [[0]]⟩

theorem halfLowPassCert_ok : lowPassCert.check 1 halfLowPass.A [[1]] = true := by decide +kernel

theorem halfLowPass_ok : gainBelowOneCheck halfLowPass [⟨0, 1 / 4⟩] = true := by decide +kernel

/-- **Robust stability**: `M` in a loop with any stable SISO `Δ` with `|Δ(iω)| ≤ 1` and any
`|σ| ≤ 1` is internally stable. -/
example {k : Type*} [Fintype k] [DecidableEq k] (Δ : LTISystem k (Fin 1) (Fin 1))
    (hΔ : IsHurwitz Δ.A) (hΔ1 : ∀ ω : ℝ, ‖Δ.transferFunction (ω * I) 0 0‖ ≤ 1) {σ : ℝ}
    (hσ : |σ| ≤ 1) :
    IsHurwitz (feedback halfLowPass.toSystem Δ σ
      (wellPosed_of_D_eq_zero _ _ D_lowPass)).A :=
  RatLTI.feedback_isHurwitz_of_gainBelowOneCheck _
    (isHurwitz_of_isExponentiallyStable
      (LyapunovCert.isExponentiallyStable_of_check halfLowPassCert_ok)) hΔ hσ hΔ1 halfLowPass_ok

end CslibFrontierTests.SmallGain
