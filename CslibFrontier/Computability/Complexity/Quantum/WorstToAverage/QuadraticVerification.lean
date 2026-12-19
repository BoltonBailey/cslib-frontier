/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Quantum.WorstToAverage.Tessellation
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Data.Finset.Card

import CslibFrontier.Computability.QueryComplexity.Quantum.Progress
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Quadratic Mismatch Verification and Random Thresholds (TR26-360 §7.1 & Appendix B)

This module formalizes Section 7.1 and Appendix B of Castro-Silva, Golovnev, Gur, and Wolf
(*A Quadratic Bogolyubov Theorem and Quantum Worst-Case to Average-Case Reductions*, ECCC TR26-360
/ arXiv:2612.09000), building directly on `Cslib.Quantum` (`orSearch`, `orSearch_spec`, `run`,
`phaseOracle`, `ctrlProj`, `sum_sq_norm_ctrlProj_le`, `measureProb_run_mem_lowDegree`),
`Cslib.BitString.flipOn`, and `Cslib.Probability.IsKWiseIndependentHash`:

1. **Quantum coordinate-mismatch verification (`quadMapMismatchOracle`, `quadVerifyReps`,
   `quadVerifyRejectProb`, `quadVerify_completeness`, `quadVerify_soundness`,
   `quadVerifyOracleQueries_le`, Lemma 7.2 / `lem:qVerification` & Appendix B.1):**
   applying `Cslib.Quantum.orSearch` to the coordinate-mismatch oracle
   `h(i) = decide (Q.eval v i ≠ b i)` and amplifying by `R = Nat.clog 3 ⌈1 / ε⌉` independent
   repetitions yields a one-sided quantum verifier accepting every valid evaluation `Q.eval v = b`
   with probability `1`, rejecting any invalid `b ≠ Q.eval v` with probability at least `1 - ε`,
   using at most `R * (8 * √n + 8)` coordinate-mismatch oracle queries. (Modeling the `O(n²)`
   matrix-entry subcircuit realizing each coordinate evaluation from a matrix-entry oracle remains
   tracked in `#18399`.)
2. **BBBV flip-sensitivity for arbitrary Boolean phase oracles (`queryProb`,
   `sum_queryProb_flipOn_le`, Appendix B.2 Eq. `eq:threshold-flip`):**
   for any `T`-query algorithm from a unit initial state and any oracle `b`,
   `∑ z, w_{t,z}(flipOn {z} b) ≤ (2 t + 1) ^ 2`.
3. **Random-threshold boundary query mass and hybrid simulation (`thresholdGrid`,
   `boundaryEvent`, `thresholdOracle`, `expect_boundary_queryProb_le`,
   `randomThreshold_hybrid_error_le`, `randomThreshold_params_le`, Lemma 7.3 /
   `lem:random-thresholds` & Appendix B.2 Eq. `eq:threshold-mass`):**
   for uniform grid thresholds `r_z ∈ {τ (1 + j / M) | 0 ≤ j < M}`, the boundary probability
   `Pr[|a(z) - r_z| ≤ γ] ≤ 2 γ / τ + 2 / M =: λ`, expected boundary query mass is at most
   `λ (1 + (2 t + 1) ^ 2)`, and the hybrid simulation error `2 ∑_{t < q} √(λ (1 + (2t + 1)^2) + β)`
   is at most `ξ` for explicit polynomial parameters `(γ, β, M)`.
4. **`(2 q + 1)`-wise independent hash sufficiency (`queryProb_mem_lowDegree`,
   `expect_boundary_queryProb_eq_of_kWiseIndependent`, Appendix B.2):**
   via `Cslib.Quantum.measureProb_run_mem_lowDegree` and
   `Cslib.Probability.IsKWiseIndependentHash.expect_restrict`, any `(2 q + 1)`-wise independent
   hash family `h : Seed → Fin N → Fin M` achieves the exact same expected boundary query mass as
   fully independent uniform thresholds.

## Main definitions

* `Cslib.Complexity.Quantum.WorstToAverage.quadMapMismatchOracle`, `quadVerifyReps`,
  `quadVerifyRejectProb`.
* `Cslib.Complexity.Quantum.WorstToAverage.queryProb`, `thresholdGrid`,
  `boundaryEvent`, `thresholdOracle`.

## Main results

* `quadVerify_completeness`, `quadVerify_soundness`, `quadVerifyOracleQueries_le`
  (Lemma 7.2 / `lem:qVerification` coordinate-mismatch oracle layer).
* `sum_queryProb_flipOn_le`, `expect_boundary_queryProb_le`, `randomThreshold_hybrid_error_le`,
  `randomThreshold_params_le`, `queryProb_mem_lowDegree`,
  `expect_boundary_queryProb_eq_of_kWiseIndependent` (Lemma 7.3 / `lem:random-thresholds`).

## References

* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), §7.1 &
  Appendix B.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Complexity.Quantum.WorstToAverage

open Finset Cslib.Quantum Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### Part 1: Quantum coordinate-mismatch verification (`lem:qVerification`) -/

/-- Coordinate mismatch Boolean oracle `h(i) = 1_{Q(v)_i ≠ b_i}` for an explicit quadratic map
`Q : QuadMap (ZMod 2) n`. -/
@[expose] def quadMapMismatchOracle {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) : Fin n → Bool :=
  fun i => decide (Q.eval v i ≠ b i)

/-- Characterization of `quadMapMismatchOracle` returning `true`. -/
@[simp, scoped grind =]
theorem quadMapMismatchOracle_eq_true {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) (i : Fin n) :
    quadMapMismatchOracle Q v b i = true ↔ Q.eval v i ≠ b i := by
  simp only [quadMapMismatchOracle, decide_eq_true_eq]

/-- Characterization of `quadMapMismatchOracle` returning `false`. -/
@[simp, scoped grind =]
theorem quadMapMismatchOracle_eq_false {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) (i : Fin n) :
    quadMapMismatchOracle Q v b i = false ↔ Q.eval v i = b i := by
  simp only [quadMapMismatchOracle, decide_eq_false_iff_not, not_not]

/-- When `Q.eval v = b`, the mismatch oracle is identically `false`. -/
private theorem quadMapMismatchOracle_eq_zero_of_eq {n : ℕ} {Q : QuadMap (ZMod 2) n}
    {v b : Fin n → ZMod 2} (h : Q.eval v = b) :
    quadMapMismatchOracle Q v b = fun _ => false := by
  ext i
  rw [quadMapMismatchOracle_eq_false]
  exact congrFun h i

/-- Exact one-sided completeness of `Cslib.Quantum.orSearch` on the all-false input: acceptance
probability is identically `0`. -/
private theorem orSearch_all_false_eq_zero {n : ℕ} (hn : 0 < n) :
    measureProb (run (orSearch n) (orSearchInit n) (fun _ => false) (orRange n + orRange n))
      (orAccept n) = 0 := by
  rw [measureProb_run_orSearch hn]
  have hw : weight (fun _ : Fin n => false) = 0 := by simp [weight]
  simp [hw, searchAngle_zero]

/-- On any input with a marked coordinate, `Cslib.Quantum.orSearch` accepts with probability at
least `2 / 3`. -/
private theorem orSearch_exists_true_ge {n : ℕ} (hn : 0 < n) {x : Fin n → Bool}
    (hx : ∃ i, x i = true) :
    (2 / 3 : ℝ) ≤
      measureProb (run (orSearch n) (orSearchInit n) x (orRange n + orRange n)) (orAccept n) := by
  have hspec := abs_measureProb_run_orSearch_sub_le hn x
  rw [threshold_one_right, decide_eq_true hx, bitVal_true] at hspec
  linarith [(abs_le.mp hspec).1]

/-- Amplification repetition count `R = ⌈log_3(⌈1 / ε⌉)⌉` for one-sided error `≤ ε`. -/
@[expose] noncomputable def quadVerifyReps (ε : ℝ) : ℕ :=
  Nat.clog 3 (Nat.ceil (1 / ε))

/-- Defining equation of `quadVerifyReps`. -/
@[simp, scoped grind =]
theorem quadVerifyReps_eq (ε : ℝ) : quadVerifyReps ε = Nat.clog 3 (Nat.ceil (1 / ε)) :=
  rfl

/-- Rejection probability of `R` independent amplified runs of `Cslib.Quantum.orSearch` on the
quadratic mismatch oracle `quadMapMismatchOracle Q v b`: rejects iff at least one run detects a
mismatch coordinate. -/
@[expose] noncomputable def quadVerifyRejectProb {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) (R : ℕ) : ℝ :=
  1 - (1 - measureProb (run (orSearch n) (orSearchInit n) (quadMapMismatchOracle Q v b)
    (orRange n + orRange n)) (orAccept n)) ^ R

/-- **Completeness of `Q_verify` (TR26-360 Lemma 7.2 / `lem:qVerification`)**: if `Q.eval v = b`,
then `Q_verify` rejects with probability `0` (accepts with probability `1`). -/
theorem quadVerify_completeness {n : ℕ} (hn : 0 < n) (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) (R : ℕ) (h : Q.eval v = b) :
    quadVerifyRejectProb Q v b R = 0 := by
  unfold quadVerifyRejectProb
  rw [quadMapMismatchOracle_eq_zero_of_eq h, orSearch_all_false_eq_zero hn]
  simp

/-- **Soundness of `Q_verify` (TR26-360 Lemma 7.2 / `lem:qVerification`)**: if `Q.eval v ≠ b`, then
`R = quadVerifyReps ε` amplified runs of `orSearch` reject with probability at least `1 - ε`. -/
theorem quadVerify_soundness {n : ℕ} (Q : QuadMap (ZMod 2) n)
    (v b : Fin n → ZMod 2) {ε : ℝ} (hε : 0 < ε) (hne : Q.eval v ≠ b) :
    1 - ε ≤ quadVerifyRejectProb Q v b (quadVerifyReps ε) := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    exact hne (funext fun i => Fin.elim0 i)
  have hex : ∃ i, quadMapMismatchOracle Q v b i = true := by
    by_contra hnone
    push Not at hnone
    apply hne
    ext i
    exact (quadMapMismatchOracle_eq_false Q v b i).mp (Bool.eq_false_iff.mpr (hnone i))
  set p := measureProb (run (orSearch n) (orSearchInit n) (quadMapMismatchOracle Q v b)
    (orRange n + orRange n)) (orAccept n)
  have hp_ge : (2 / 3 : ℝ) ≤ p := orSearch_exists_true_ge hn hex
  have hp_le : p ≤ 1 := by
    have hle := measureProb_le_measureProb_univ
      (run (orSearch n) (orSearchInit n) (quadMapMismatchOracle Q v b) (orRange n + orRange n))
      (orAccept n)
    rw [measureProb_univ, norm_run, norm_orSearchInit hn, one_pow] at hle
    exact hle
  have hpow : (1 - p) ^ quadVerifyReps ε ≤ (1 / 3 : ℝ) ^ quadVerifyReps ε :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3R : 1 / ε ≤ (3 : ℝ) ^ quadVerifyReps ε := by
    have hclog : Nat.ceil (1 / ε) ≤ 3 ^ quadVerifyReps ε :=
      Nat.le_pow_clog (by decide : 1 < 3) _
    exact (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hclog)
  have h13 : (1 / 3 : ℝ) ^ quadVerifyReps ε ≤ ε := by
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hε]
    simpa [one_div] using h3R
  unfold quadVerifyRejectProb
  linarith

/-- **Coordinate-mismatch oracle query bound for `R` amplified runs of `orSearch` (TR26-360
Lemma 7.2 / `lem:qVerification` oracle-query layer)**: `R` independent runs of `orSearch n` make
at most `R * (8 * √n + 8)` quantum queries to `quadMapMismatchOracle Q v b`. (Implementing each
coordinate evaluation via `O(n²)` matrix-entry queries is tracked in `#18399`.) -/
theorem quadVerifyOracleQueries_le {n R : ℕ} :
    ((R * (orRange n + orRange n) : ℕ) : ℝ) ≤ (R : ℝ) * (8 * Real.sqrt n + 8) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [orRange]
  · have hor : ((orRange n + orRange n : ℕ) : ℝ) ≤ 8 * Real.sqrt n + 8 := (orSearch_spec hn).2.1
    push_cast only [Nat.cast_mul]
    gcongr

/-! ### Part 2: BBBV flip-sensitivity and Random Thresholds (`lem:random-thresholds`) -/

/-- Query weight `w_{t,z}(b) = ‖Π_z ψ_t^b‖^2` on coordinate `z` immediately before the `(t + 1)`-st
query of `(U, ψ₀)` on Boolean phase oracle `b`. -/
@[expose] noncomputable def queryProb {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (t : ℕ) (z : Fin N) : ℝ :=
  ‖ctrlProj z (run U ψ₀ b t)‖ ^ 2

/-- Defining equation of `queryProb`. -/
@[simp, scoped grind =]
theorem queryProb_eq {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (t : ℕ) (z : Fin N) :
    queryProb U ψ₀ b t z = ‖ctrlProj z (run U ψ₀ b t)‖ ^ 2 :=
  rfl

/-- Nonnegativity of `queryProb`. -/
theorem queryProb_nonneg {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (t : ℕ) (z : Fin N) :
    0 ≤ queryProb U ψ₀ b t z :=
  sq_nonneg _

scoped grind_pattern queryProb_nonneg => queryProb U ψ₀ b t z

/-- Total query probability at step `t` is at most `1` for any unit initial state. -/
theorem sum_queryProb_le_one {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (b : Fin N → Bool) (t : ℕ) :
    ∑ z : Fin N, queryProb U ψ₀ b t z ≤ 1 :=
  sum_sq_norm_ctrlProj_le U hψ₀ b t

/-- `ctrlProj z` is linear on subtraction. -/
private theorem ctrlProj_sub {N : ℕ} {W : Type*} (z : Fin N) (ψ φ : State N W) :
    ctrlProj z (ψ - φ) = ctrlProj z ψ - ctrlProj z φ := by
  ext ⟨i, c, w⟩
  simp only [ctrlProj, PiLp.toLp_apply, PiLp.sub_apply]
  split_ifs <;> simp

/-- `ctrlProj z` is contractive (`‖ctrlProj z ψ‖ ≤ ‖ψ‖`). -/
private theorem norm_ctrlProj_le {N : ℕ} {W : Type*} [Fintype W] (z : Fin N) (ψ : State N W) :
    ‖ctrlProj z ψ‖ ≤ ‖ψ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 := norm_sq_ctrlProj_le z ψ
  have h2 := norm_sq_proj z ψ
  have h4 : ‖proj z ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_proj_le z ψ) 2
  linarith

/-- Flipping bit `z` of oracle `b` changes `phaseOracle b ψ` by `±2 • ctrlProj z ψ`. -/
private theorem phaseOracle_flipOn_sub {N : ℕ} {W : Type*} (b : Fin N → Bool) (z : Fin N)
    (ψ : State N W) :
    phaseOracle (flipOn {z} b) ψ - phaseOracle b ψ =
      (if b z then (2 : ℂ) else -2) • ctrlProj z ψ := by
  ext ⟨i, c, w⟩
  simp only [PiLp.sub_apply, phaseOracle_apply, PiLp.smul_apply, ctrlProj, smul_eq_mul]
  cases c
  · simp
  · by_cases hi : i = z
    · subst hi
      cases hbz : b i <;> simp [flipOn_singleton_self, hbz] <;> ring
    · simp [flipOn_singleton_of_ne hi, hi]

/-- **BBBV single-bit flip hybrid bound for arbitrary base Boolean phase oracle `b`**:
`‖ψ_t^{b^z} - ψ_t^b‖ ≤ 2 ∑_{j < t} ‖Π_z ψ_j^b‖`. -/
private theorem norm_run_flipOn_sub_le {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (z : Fin N) (t : ℕ) :
    ‖run U ψ₀ (flipOn {z} b) t - run U ψ₀ b t‖ ≤
      2 * ∑ j ∈ range t, ‖ctrlProj z (run U ψ₀ b j)‖ := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    set ψ₁ := run U ψ₀ (flipOn {z} b) t
    set ψ₂ := run U ψ₀ b t
    have hstep : run U ψ₀ (flipOn {z} b) (t + 1) - run U ψ₀ b (t + 1) =
        U (t + 1) (phaseOracle (flipOn {z} b) ψ₁ - phaseOracle b ψ₂) := by
      simp only [run, map_sub, ψ₁, ψ₂]
    rw [hstep, LinearIsometry.norm_map, sum_range_succ, mul_add]
    have hdiff : ‖phaseOracle (flipOn {z} b) ψ₂ - phaseOracle b ψ₂‖ = 2 * ‖ctrlProj z ψ₂‖ := by
      rw [phaseOracle_flipOn_sub, norm_smul]; cases b z <;> simp
    calc ‖phaseOracle (flipOn {z} b) ψ₁ - phaseOracle b ψ₂‖
        ≤ ‖phaseOracle (flipOn {z} b) ψ₁ - phaseOracle (flipOn {z} b) ψ₂‖ +
            ‖phaseOracle (flipOn {z} b) ψ₂ - phaseOracle b ψ₂‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖ψ₁ - ψ₂‖ + 2 * ‖ctrlProj z ψ₂‖ := by rw [← map_sub, norm_phaseOracle, hdiff]
      _ ≤ 2 * ∑ j ∈ range t, ‖ctrlProj z (run U ψ₀ b j)‖ + 2 * ‖ctrlProj z ψ₂‖ := by linarith

/-- Pointwise square-root query-weight sensitivity under flipping coordinate `z`
(TR26-360 Appendix B.2): `√w_{t,z}(b^z) ≤ √w_{t,z}(b) + 2 ∑_{j < t} √w_{j,z}(b)`. -/
private theorem sqrt_queryProb_flipOn_le {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W)
    (b : Fin N → Bool) (z : Fin N) (t : ℕ) :
    ‖ctrlProj z (run U ψ₀ (flipOn {z} b) t)‖ ≤
      ‖ctrlProj z (run U ψ₀ b t)‖ + 2 * ∑ j ∈ range t, ‖ctrlProj z (run U ψ₀ b j)‖ := by
  have h1 := norm_sub_norm_le (ctrlProj z (run U ψ₀ (flipOn {z} b) t)) (ctrlProj z (run U ψ₀ b t))
  have h2 : ‖ctrlProj z (run U ψ₀ (flipOn {z} b) t) - ctrlProj z (run U ψ₀ b t)‖ ≤
      ‖run U ψ₀ (flipOn {z} b) t - run U ψ₀ b t‖ := by
    rw [← ctrlProj_sub]; exact norm_ctrlProj_le z _
  linarith [norm_run_flipOn_sub_le U ψ₀ b z t]

/-- **Equation `eq:threshold-flip` of TR26-360 (Appendix B.2)**: for any unit initial state `ψ₀`
and any Boolean oracle `b`, `∑ z, w_{t,z}(flipOn {z} b) ≤ (2 t + 1) ^ 2`. -/
theorem sum_queryProb_flipOn_le {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (b : Fin N → Bool) (t : ℕ) :
    ∑ z : Fin N, queryProb U ψ₀ (flipOn {z} b) t z ≤ (2 * (t : ℝ) + 1) ^ 2 := by
  let v : ℕ → EuclideanSpace ℝ (Fin N) := fun j =>
    WithLp.toLp 2 fun z => ‖ctrlProj z (run U ψ₀ b j)‖
  have hv_le : ∀ j : ℕ, ‖v j‖ ≤ 1 := fun j => by
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    simpa [v, queryProb, Real.norm_eq_abs, sq_abs] using sum_queryProb_le_one U hψ₀ b j
  let w : EuclideanSpace ℝ (Fin N) := v t + (2 : ℝ) • ∑ j ∈ range t, v j
  have hw_norm : ‖w‖ ≤ 2 * (t : ℝ) + 1 := by
    calc ‖w‖ ≤ ‖v t‖ + ‖(2 : ℝ) • ∑ j ∈ range t, v j‖ := norm_add_le _ _
      _ = ‖v t‖ + 2 * ‖∑ j ∈ range t, v j‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≤ 1 + 2 * ∑ j ∈ range t, ‖v j‖ := by linarith [hv_le t, norm_sum_le (range t) v]
      _ ≤ 1 + 2 * ∑ _j ∈ range t, (1 : ℝ) := by gcongr with j _; exact hv_le j
      _ = 2 * (t : ℝ) + 1 := by simp [Finset.sum_const]; ring
  have hpoint : ∀ z : Fin N, queryProb U ψ₀ (flipOn {z} b) t z ≤ ‖w.ofLp z‖ ^ 2 := fun z => by
    have hwz : w.ofLp z =
        ‖ctrlProj z (run U ψ₀ b t)‖ + 2 * ∑ j ∈ range t, ‖ctrlProj z (run U ψ₀ b j)‖ := by
      simp [w, v, PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply]
    rw [queryProb, Real.norm_eq_abs, sq_abs, hwz]
    exact pow_le_pow_left₀ (norm_nonneg _) (sqrt_queryProb_flipOn_le U ψ₀ b z t) 2
  calc ∑ z : Fin N, queryProb U ψ₀ (flipOn {z} b) t z
      ≤ ∑ z : Fin N, ‖w.ofLp z‖ ^ 2 := Finset.sum_le_sum fun z _ => hpoint z
    _ = ‖w‖ ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
    _ ≤ (2 * (t : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2

/-! ### Grid thresholds, boundary mass, hybrid error, and `(2q + 1)`-wise independence -/

/-- Uniform grid threshold `τ (1 + j / M) ∈ [τ, 2 τ)` for `j : Fin M`. -/
@[expose] noncomputable def thresholdGrid (τ : ℝ) (M : ℕ) (j : Fin M) : ℝ :=
  τ * (1 + (j.val : ℝ) / (M : ℝ))

/-- Evaluation formula for `thresholdGrid`. -/
@[simp, scoped grind =]
theorem thresholdGrid_apply (τ : ℝ) (M : ℕ) (j : Fin M) :
    thresholdGrid τ M j = τ * (1 + (j.val : ℝ) / (M : ℝ)) :=
  rfl

/-- Every grid point lies in `[τ, 2 τ]` when `τ ≥ 0`. -/
theorem thresholdGrid_mem_Icc {τ : ℝ} (hτ : 0 ≤ τ) {M : ℕ} (j : Fin M) :
    τ ≤ thresholdGrid τ M j ∧ thresholdGrid τ M j ≤ 2 * τ := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hj_lt : (j.val : ℝ) ≤ M := by exact_mod_cast j.isLt.le
  rw [thresholdGrid_apply]
  exact ⟨by have : (0 : ℝ) ≤ (j.val : ℝ) / M := by positivity
            nlinarith,
    by have : (j.val : ℝ) / M ≤ 1 := (div_le_one hM0).mpr hj_lt
       nlinarith⟩

/-- Boundary event `E_z(j) : |a z - r_j| ≤ γ` at coordinate `z`. -/
@[expose] def boundaryEvent {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ) (γ : ℝ)
    (z : Fin N) (j : Fin M) : Prop :=
  |a z - thresholdGrid τ M j| ≤ γ

/-- Defining equivalence for `boundaryEvent`. -/
@[simp, scoped grind =]
theorem boundaryEvent_iff {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ) (γ : ℝ)
    (z : Fin N) (j : Fin M) :
    boundaryEvent a τ M γ z j ↔ |a z - thresholdGrid τ M j| ≤ γ :=
  Iff.rfl

/-- Threshold oracle `b_r(z) = 1_{a(z) ≥ r_z}` induced by grid assignment `r : Fin N → Fin M`. -/
@[expose] noncomputable def thresholdOracle {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ)
    (r : Fin N → Fin M) : Fin N → Bool :=
  open Classical in fun z => decide (thresholdGrid τ M (r z) ≤ a z)

/-- Characterization of `thresholdOracle` returning `true`. -/
@[simp, scoped grind =]
theorem thresholdOracle_eq_true {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ)
    (r : Fin N → Fin M) (z : Fin N) :
    thresholdOracle a τ M r z = true ↔ thresholdGrid τ M (r z) ≤ a z := by
  unfold thresholdOracle
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Characterization of `thresholdOracle` returning `false`. -/
@[simp, scoped grind =]
theorem thresholdOracle_eq_false {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ)
    (r : Fin N → Fin M) (z : Fin N) :
    thresholdOracle a τ M r z = false ↔ a z < thresholdGrid τ M (r z) := by
  unfold thresholdOracle
  rw [@decide_eq_false_iff_not _ (Classical.propDecidable _), not_le]

/-- Updating threshold `r` at coordinate `z` either leaves `thresholdOracle` unchanged or flips
only bit `z`. -/
private theorem thresholdOracle_update_eq_or_flipOn {N : ℕ} (a : Fin N → ℝ) (τ : ℝ) (M : ℕ)
    (r : Fin N → Fin M) (z : Fin N) (j : Fin M) :
    thresholdOracle a τ M (Function.update r z j) = thresholdOracle a τ M r ∨
    thresholdOracle a τ M (Function.update r z j) = flipOn {z} (thresholdOracle a τ M r) := by
  by_cases h : thresholdOracle a τ M (Function.update r z j) z = thresholdOracle a τ M r z
  · left; ext i; by_cases hi : i = z
    · subst hi; exact h
    · rw [Bool.eq_iff_iff, thresholdOracle_eq_true, thresholdOracle_eq_true,
        Function.update_of_ne hi]
  · right; ext i; by_cases hi : i = z
    · subst hi; rw [flipOn_singleton_self]
      cases h1 : thresholdOracle a τ M (Function.update r i j) i <;>
        cases h2 : thresholdOracle a τ M r i <;> simp_all
    · rw [flipOn_singleton_of_ne hi, Bool.eq_iff_iff, thresholdOracle_eq_true,
        thresholdOracle_eq_true, Function.update_of_ne hi]

/-- **Boundary probability bound on the `M`-point grid**: for `τ > 0`, `M ≥ 1`, `γ ≥ 0`,
`Pr_{j ∈ Fin M}[|a z - τ(1 + j / M)| ≤ γ] ≤ 2 γ / τ + 2 / M`. -/
private theorem card_boundaryEvent_le {N : ℕ} (a : Fin N → ℝ) {τ γ : ℝ} {M : ℕ}
    (hτ : 0 < τ) (hM : 0 < M) (hγ : 0 ≤ γ) (z : Fin N)
    [DecidablePred (boundaryEvent a τ M γ z)] :
    ((univ.filter (boundaryEvent a τ M γ z)).card : ℝ) / (M : ℝ) ≤
      2 * γ / τ + 2 / (M : ℝ) := by
  set s := univ.filter (boundaryEvent a τ M γ z)
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rcases s.eq_empty_or_nonempty with hemp | hne
  · simp only [hemp, card_empty, Nat.cast_zero, zero_div]; positivity
  · set jMin : Fin M := s.min' hne
    set jMax : Fin M := s.max' hne
    have hmin_le : jMin.val ≤ jMax.val := Finset.min'_le s jMax (Finset.max'_mem s hne)
    have hcard_le : s.card ≤ jMax.val - jMin.val + 1 := by
      have h1 := Finset.card_le_card (show s ⊆ Finset.Icc jMin jMax from fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le s j hj, Finset.le_max' s j hj⟩)
      rw [Fin.card_Icc] at h1; omega
    have hgrid_diff : thresholdGrid τ M jMax - thresholdGrid τ M jMin ≤ 2 * γ := by
      have h1 := abs_le.mp (mem_filter.mp (Finset.min'_mem s hne)).2
      have h2 := abs_le.mp (mem_filter.mp (Finset.max'_mem s hne)).2
      linarith
    have hspan : τ * ((jMax.val - jMin.val : ℕ) : ℝ) / (M : ℝ) =
        thresholdGrid τ M jMax - thresholdGrid τ M jMin := by
      rw [thresholdGrid_apply, thresholdGrid_apply, Nat.cast_sub hmin_le]; ring
    have hspan_le : ((jMax.val - jMin.val : ℕ) : ℝ) / (M : ℝ) ≤ 2 * γ / τ := by
      rw [div_le_div_iff₀ hM0 hτ]
      linarith [(div_le_iff₀ hM0).mp (hspan.le.trans hgrid_diff)]
    have hcardR : (s.card : ℝ) / (M : ℝ) ≤
        ((jMax.val - jMin.val : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hM0.le; cast_linarith [hcard_le]
    have h12 : (1 : ℝ) / (M : ℝ) ≤ 2 / (M : ℝ) := by gcongr; norm_num
    linarith

/-- **Equation `eq:threshold-mass` of TR26-360 (Appendix B.2)**: under uniform grid thresholds
`r : Fin N → Fin M`, the expected boundary query mass at step `t` is at most
`(2 γ / τ + 2 / M) * (1 + (2 t + 1) ^ 2)`. -/
theorem expect_boundary_queryProb_le {N M : ℕ} [NeZero M] {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (a : Fin N → ℝ) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (t : ℕ)
    [∀ z, DecidablePred (boundaryEvent a τ M γ z)] :
    (𝔼 r : Fin N → Fin M, ∑ z : Fin N,
      if boundaryEvent a τ M γ z (r z) then
        queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) ≤
      (2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set lam : ℝ := 2 * γ / τ + 2 / (M : ℝ)
  have hlam0 : 0 ≤ lam := by positivity
  rw [Finset.expect_sum_comm]
  have hcoord : ∀ z : Fin N,
      (𝔼 r : Fin N → Fin M,
        if boundaryEvent a τ M γ z (r z) then
          queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) ≤
      lam * 𝔼 r : Fin N → Fin M,
        (queryProb U ψ₀ (thresholdOracle a τ M r) t z +
          queryProb U ψ₀ (flipOn {z} (thresholdOracle a τ M r)) t z) := fun z => by
    rw [← Fintype.expect_expect_update _ z, Finset.mul_expect]
    refine Finset.expect_le_expect fun r _ => ?_
    set S_r : ℝ := queryProb U ψ₀ (thresholdOracle a τ M r) t z +
      queryProb U ψ₀ (flipOn {z} (thresholdOracle a τ M r)) t z
    have hpt : ∀ j : Fin M,
        (if boundaryEvent a τ M γ z (Function.update r z j z) then
          queryProb U ψ₀ (thresholdOracle a τ M (Function.update r z j)) t z else 0) ≤
        (if boundaryEvent a τ M γ z j then (1 : ℝ) else 0) * S_r := fun j => by
      simp only [Function.update_self]
      split_ifs
      · rw [one_mul]
        rcases thresholdOracle_update_eq_or_flipOn a τ M r z j with heq | heq
        · rw [heq]; linarith [queryProb_nonneg U ψ₀ (flipOn {z} (thresholdOracle a τ M r)) t z]
        · rw [heq]; linarith [queryProb_nonneg U ψ₀ (thresholdOracle a τ M r) t z]
      · simp
    calc _ ≤ 𝔼 j : Fin M, (if boundaryEvent a τ M γ z j then (1 : ℝ) else 0) * S_r :=
            Finset.expect_le_expect fun j _ => hpt j
      _ = (𝔼 j : Fin M, if boundaryEvent a τ M γ z j then (1 : ℝ) else 0) * S_r :=
            (Finset.expect_mul _ _ _).symm
      _ ≤ lam * S_r := mul_le_mul_of_nonneg_right
            (by rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_boole]
                exact card_boundaryEvent_le a hτ hM hγ z)
            (add_nonneg (queryProb_nonneg _ _ _ _ _) (queryProb_nonneg _ _ _ _ _))
  calc ∑ z : Fin N, (𝔼 r : Fin N → Fin M,
          if boundaryEvent a τ M γ z (r z) then
            queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0)
      ≤ lam * 𝔼 r : Fin N → Fin M,
          (∑ z : Fin N, queryProb U ψ₀ (thresholdOracle a τ M r) t z +
            ∑ z : Fin N, queryProb U ψ₀ (flipOn {z} (thresholdOracle a τ M r)) t z) := by
        refine (Finset.sum_le_sum fun z _ => hcoord z).trans_eq ?_
        rw [← Finset.mul_sum, ← Finset.expect_sum_comm]
        exact congrArg _ (Finset.expect_congr rfl fun _ _ => Finset.sum_add_distrib)
    _ ≤ lam * (1 + (2 * (t : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left
        ((Finset.expect_le_expect fun r _ => add_le_add
          (sum_queryProb_le_one U hψ₀ (thresholdOracle a τ M r) t)
          (sum_queryProb_flipOn_le U hψ₀ (thresholdOracle a τ M r) t)).trans_eq (by simp)) hlam0

/-- **Hybrid simulation error bound (TR26-360 Lemma 7.3 / `lem:random-thresholds`, Appendix B.2)**:
if a `q`-query simulated state sequence `ψSim r t` starts at `U 0 ψ₀` and incurs per-step
oracle error at most `2 * √(∑ z, (if E_z (r z) then 1 else β) * w_{t,z}(b_r))`, then its expected
final distance from `run U ψ₀ (thresholdOracle a τ M r) q` is at most
`2 * ∑ t ∈ range q, √(λ * (1 + (2 t + 1) ^ 2) + β)`. -/
theorem randomThreshold_hybrid_error_le {N M : ℕ} [NeZero M] {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (a : Fin N → ℝ) {τ γ β : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    [∀ z, DecidablePred (boundaryEvent a τ M γ z)]
    (ψSim : (Fin N → Fin M) → ℕ → State N W)
    (hinit : ∀ r, ψSim r 0 = U 0 ψ₀)
    (hstep : ∀ r t, ‖ψSim r (t + 1) - run U ψ₀ (thresholdOracle a τ M r) (t + 1)‖ ≤
      ‖ψSim r t - run U ψ₀ (thresholdOracle a τ M r) t‖ +
      2 * Real.sqrt (∑ z : Fin N,
        (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
          queryProb U ψ₀ (thresholdOracle a τ M r) t z))
    (q : ℕ) :
    (𝔼 r : Fin N → Fin M, ‖ψSim r q - run U ψ₀ (thresholdOracle a τ M r) q‖) ≤
      2 * ∑ t ∈ range q,
        Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β) := by
  have htele : ∀ r : Fin N → Fin M,
      ‖ψSim r q - run U ψ₀ (thresholdOracle a τ M r) q‖ ≤
        2 * ∑ t ∈ range q, Real.sqrt (∑ z : Fin N,
          (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
            queryProb U ψ₀ (thresholdOracle a τ M r) t z) := fun r => by
    induction q with
    | zero => simp [run, hinit]
    | succ k ih => rw [Finset.sum_range_succ, mul_add]; linarith [hstep r k]
  calc (𝔼 r : Fin N → Fin M, ‖ψSim r q - run U ψ₀ (thresholdOracle a τ M r) q‖)
      ≤ 2 * ∑ t ∈ range q, 𝔼 r : Fin N → Fin M, Real.sqrt (∑ z : Fin N,
          (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
            queryProb U ψ₀ (thresholdOracle a τ M r) t z) := by
        rw [← Finset.expect_sum_comm, Finset.mul_expect]
        exact Finset.expect_le_expect fun r _ => htele r
    _ ≤ 2 * ∑ t ∈ range q,
          Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by norm_num)
        refine (Fintype.expect_sqrt_le_sqrt_expect _ fun r => Finset.sum_nonneg fun z _ =>
          mul_nonneg (by split_ifs <;> linarith) (queryProb_nonneg _ _ _ _ _)).trans
            (Real.sqrt_le_sqrt ?_)
        have hsplit : ∀ r : Fin N → Fin M,
            (∑ z : Fin N, (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
              queryProb U ψ₀ (thresholdOracle a τ M r) t z) ≤
            (∑ z : Fin N, if boundaryEvent a τ M γ z (r z) then
              queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) + β := fun r => by
          have h1 : (∑ z : Fin N, (if boundaryEvent a τ M γ z (r z) then (1 : ℝ) else β) *
              queryProb U ψ₀ (thresholdOracle a τ M r) t z) ≤
            (∑ z : Fin N, if boundaryEvent a τ M γ z (r z) then
              queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) +
            β * ∑ z : Fin N, queryProb U ψ₀ (thresholdOracle a τ M r) t z := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun z _ => ?_
            split_ifs <;> nlinarith [queryProb_nonneg U ψ₀ (thresholdOracle a τ M r) t z]
          nlinarith [sum_queryProb_le_one U hψ₀ (thresholdOracle a τ M r) t]
        calc _ ≤ (𝔼 r : Fin N → Fin M, ∑ z : Fin N, if boundaryEvent a τ M γ z (r z) then
                queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) + β := by
              refine (Finset.expect_le_expect fun r _ => hsplit r).trans_eq ?_
              rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
          _ ≤ _ := by gcongr; exact expect_boundary_queryProb_le U hψ₀ a hτ hγ t

/-- **Explicit parameter choice for `lem:random-thresholds` (TR26-360 Appendix B.2)**:
choosing `γ = τ ξ ^ 2 / (128 (q + 1) ^ 4)`, `β = ξ ^ 2 / (32 (q + 1) ^ 2)`, and
`M ≥ 128 (q + 1) ^ 4 / ξ ^ 2` guarantees `2 ∑_{t < q} √(λ (1 + (2 t + 1) ^ 2) + β) ≤ ξ`. -/
theorem randomThreshold_params_le {q M : ℕ} {τ ξ : ℝ} (hτ : 0 < τ) (hξ : 0 < ξ)
    (hM : 128 * ((q + 1 : ℕ) : ℝ) ^ 4 / ξ ^ 2 ≤ (M : ℝ)) :
    let γ := τ * ξ ^ 2 / (128 * ((q + 1 : ℕ) : ℝ) ^ 4)
    let β := ξ ^ 2 / (32 * ((q + 1 : ℕ) : ℝ) ^ 2)
    2 * ∑ t ∈ range q,
      Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β) ≤ ξ := by
  intro γ β
  set Q : ℝ := ((q + 1 : ℕ) : ℝ)
  have hQ_pos : 0 < Q := by positivity
  have hQ_ge1 : 1 ≤ Q := by dsimp only [Q]; exact_mod_cast Nat.succ_pos q
  have hM_pos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hlam : 2 * γ / τ + 2 / (M : ℝ) ≤ ξ ^ 2 / (32 * Q ^ 4) := by
    have h1 : 2 * γ / τ = ξ ^ 2 / (64 * Q ^ 4) := by dsimp only [γ]; field_simp; ring
    have h2 : 2 / (M : ℝ) ≤ ξ ^ 2 / (64 * Q ^ 4) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < ξ ^ 2)).mp hM]
    linarith [show ξ ^ 2 / (64 * Q ^ 4) + ξ ^ 2 / (64 * Q ^ 4) = ξ ^ 2 / (32 * Q ^ 4) by ring]
  have hterm : ∀ t ∈ range q,
      Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β) ≤
        ξ / (2 * Q) := fun t ht => by
    have ht_lt : t < q := mem_range.mp ht
    have h2t : 2 * (t : ℝ) + 1 ≤ 2 * Q := by dsimp only [Q]; cast_linarith [ht_lt]
    have hquad : 1 + (2 * (t : ℝ) + 1) ^ 2 ≤ 5 * Q ^ 2 := by
      have hsq : (2 * (t : ℝ) + 1) ^ 2 ≤ (2 * Q) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2t 2
      nlinarith
    have hrad : (2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β ≤
        (ξ / (2 * Q)) ^ 2 := by
      have hprod := mul_le_mul hlam hquad (by positivity) (by positivity)
      have hsimp : (ξ ^ 2 / (32 * Q ^ 4)) * (5 * Q ^ 2) + β = (3 / 16 : ℝ) * (ξ ^ 2 / Q ^ 2) := by
        dsimp only [β]; field_simp; ring
      have hrhs : (ξ / (2 * Q)) ^ 2 = (1 / 4 : ℝ) * (ξ ^ 2 / Q ^ 2) := by ring
      have hpos : (0 : ℝ) ≤ ξ ^ 2 / Q ^ 2 := by positivity
      linarith
    exact (Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by positivity))
  calc 2 * ∑ t ∈ range q,
        Real.sqrt ((2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) + β)
      ≤ 2 * ∑ _t ∈ range q, (ξ / (2 * Q)) := by gcongr with t ht; exact hterm t ht
    _ = ((q : ℝ) / Q) * ξ := by simp [Finset.sum_const]; field_simp
    _ ≤ ξ := by
        have hqQ : (q : ℝ) ≤ Q := by dsimp only [Q]; cast_linarith
        have hdiv : (q : ℝ) / Q ≤ 1 := (div_le_one hQ_pos).mpr hqQ
        nlinarith

/-! ### `(2 q + 1)`-wise independent hash sufficiency (Appendix B.2) -/

/-- `queryProb U ψ₀ b t z` as a function of the Boolean oracle `b` has multilinear degree at most
`2 * t` (direct corollary of `Cslib.Quantum.measureProb_run_mem_lowDegree`). -/
theorem queryProb_mem_lowDegree {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (t : ℕ) (z : Fin N) :
    (fun b => queryProb U ψ₀ b t z) ∈ lowDegree ℝ (Fin N) (2 * t) := by
  classical
  let S : Finset (Fin N × Bool × W) := univ.filter fun (i, c, _) => i = z ∧ c = true
  have heq : (fun b => queryProb U ψ₀ b t z) = fun b => measureProb (run U ψ₀ b t) S := by
    ext b
    unfold queryProb measureProb
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun ⟨i, c, w⟩ hp => ?_
      have ⟨hi, hc⟩ := (mem_filter.mp hp).2
      simp [ctrlProj, hi, hc]
    · intro ⟨i, c, w⟩ _ hp
      have hnot : ¬ (i = z ∧ c = true) := by simpa [S] using hp
      simp [ctrlProj, hnot]
  rw [heq]
  exact measureProb_run_mem_lowDegree U ψ₀ t S

/-- **Sufficiency of `(2 q + 1)`-wise independent thresholds (TR26-360 Appendix B.2)**:
for ANY `(2 q + 1)`-wise independent hash family `h : Seed → Fin N → Fin M`
(`Cslib.Probability.IsKWiseIndependentHash`) and any `t ≤ q`, the expected boundary query mass
under `h` equals the fully independent uniform expectation, and hence obeys the exact same bound
`(2 γ / τ + 2 / M) * (1 + (2 t + 1) ^ 2)`. -/
theorem expect_boundary_queryProb_eq_of_kWiseIndependent {Seed : Type*} [Fintype Seed]
    {N M q t : ℕ} [NeZero M] {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1)
    (a : Fin N → ℝ) {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 ≤ γ) (htq : t ≤ q)
    [∀ z, DecidablePred (boundaryEvent a τ M γ z)]
    {h : Seed → Fin N → Fin M} (hh : IsKWiseIndependentHash (2 * q + 1) h) :
    (𝔼 s : Seed, ∑ z : Fin N,
      if boundaryEvent a τ M γ z (h s z) then
        queryProb U ψ₀ (thresholdOracle a τ M (h s)) t z else 0) =
    (𝔼 r : Fin N → Fin M, ∑ z : Fin N,
      if boundaryEvent a τ M γ z (r z) then
        queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) ∧
    (𝔼 s : Seed, ∑ z : Fin N,
      if boundaryEvent a τ M γ z (h s z) then
        queryProb U ψ₀ (thresholdOracle a τ M (h s)) t z else 0) ≤
      (2 * γ / τ + 2 / (M : ℝ)) * (1 + (2 * (t : ℝ) + 1) ^ 2) := by
  have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  have hid : IsKWiseIndependentHash (2 * q + 1) (id : (Fin N → Fin M) → Fin N → Fin M) :=
    isKWiseIndependentHash_id (2 * q + 1)
  have heq :
      (𝔼 s : Seed, ∑ z : Fin N,
        if boundaryEvent a τ M γ z (h s z) then
          queryProb U ψ₀ (thresholdOracle a τ M (h s)) t z else 0) =
      (𝔼 r : Fin N → Fin M, ∑ z : Fin N,
        if boundaryEvent a τ M γ z (r z) then
          queryProb U ψ₀ (thresholdOracle a τ M r) t z else 0) := by
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    let ind : (Fin N → Fin M) → ℝ := fun r => if boundaryEvent a τ M γ z (r z) then 1 else 0
    have hprod_eq : ∀ (g : (Fin N → Bool) → ℝ), g ∈ lowDegree ℝ (Fin N) (2 * t) →
        (𝔼 s : Seed, ind (h s) * g (thresholdOracle a τ M (h s))) =
          𝔼 r : Fin N → Fin M, ind r * g (thresholdOracle a τ M r) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem m hm =>
        obtain ⟨S, hS, rfl⟩ := hm
        have hS' : #S ≤ 2 * t := by simpa using hS
        let T : Finset (Fin N) := insert z S
        have hT : #T ≤ 2 * q + 1 := (Finset.card_insert_le z S).trans (by omega)
        let F : (T → Fin M) → ℝ := fun y =>
          (if boundaryEvent a τ M γ z (y ⟨z, mem_insert_self z S⟩) then (1 : ℝ) else 0) *
            if ∀ i : S, thresholdGrid τ M (y ⟨i.val, mem_insert_of_mem i.property⟩) ≤ a i.val then
              1 else 0
        have hfac : ∀ r : Fin N → Fin M,
            ind r * monomial ℝ S (thresholdOracle a τ M r) = F (T.restrict r) := fun r => by
          simp only [ind, F, T, Finset.restrict, monomial_apply, thresholdOracle_eq_true]
          exact congrArg _ (if_congr (by simp [Subtype.forall]) rfl rfl)
        simp_rw [hfac]
        exact (hh.expect_restrict hT F).trans (hid.expect_restrict hT F).symm
      | zero => simp
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        simp only [Pi.add_apply, mul_add, Finset.expect_add_distrib, ih₁, ih₂]
      | smul c g₁ _ ih =>
        have hmul (r : Fin N → Fin M) : ind r * (c • g₁) (thresholdOracle a τ M r) =
            c * (ind r * g₁ (thresholdOracle a τ M r)) := by
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hmul, ← Finset.mul_expect, ih]
    have hfinal := hprod_eq _ (queryProb_mem_lowDegree U ψ₀ t z)
    convert hfinal using 2 with s r <;> (simp only [ind]; split_ifs <;> ring)
  exact ⟨heq, heq.le.trans (expect_boundary_queryProb_le U hψ₀ a hτ hγ t)⟩

end Cslib.Complexity.Quantum.WorstToAverage
