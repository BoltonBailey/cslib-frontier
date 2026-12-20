/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.SingleQubitLayer
public import CslibFrontier.Computability.Circuit.Quantum.Synthesis.EulerSU2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Quantum.Approximation
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existential `SU(2)` Solovay–Kitaev word-length bounds for Clifford+T

**Intermediate step toward #3350 (not the full algorithmic Solovay–Kitaev theorem):**
this module establishes noncomputable, purely existential (`Prop`-valued) polylogarithmic
word-length bounds for single-qubit `SU(2)` and `U(2)` approximation, together with single-qubit
wire placements in `Cslib.Quantum.Circuit n`, after [Dawson & Nielsen][DawsonNielsen2006] and
[Nielsen & Chuang][NielsenChuang2010].

Scope relative to the full cited Solovay–Kitaev theorem (open gaps tracked under #3350):

1. **Existential word length only (no classical runtime bound):** every synthesis theorem below is
   a `noncomputable` `Prop`-valued existence statement (`∃ w, ...`) and does not construct an
   executable classical polylogarithmic-time synthesis algorithm or prove any runtime bound.
2. **Single-qubit `SU(2)` / `U(2)` scope:** results cover `Gate 1` (`SU(2)` / `U(2)`) and
   single-qubit placements via `Cslib.Quantum.singleWireEmb` in `Circuit n`, not multi-qubit
   `SU(2^n)` synthesis.
3. **Degree-`4` `Nat.clog` relaxation in density and Clifford+T corollaries:**
   `solovayKitaev_polylog_length` proves the sharp exponent `Real.log 5 / Real.log (3 / 2)` from a
   base `ε₀`-net, whereas `solovayKitaev_of_dense`, `solovayKitaev_cliffordTSU2`,
   `solovayKitaev_cliffordT`, and `solovayKitaev_compile_singleQubit` state the relaxed integer
   degree-`4` bound `C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4` via `5 < (3 / 2) ^ 4 = 81 / 16`.

## Contents

1. **Group-commutator perturbation (`norm_groupCommutator_sub_le_of_mem_unitary`):**
   Unconditional C*-ring bound showing that if unitaries `v', w'` approximate `v, w` within `ε`
   and `‖v - 1‖, ‖w - 1‖ ≤ δ`, then `‖v' w' v'† w'† - v w v† w†‖ ≤ 8 δ ε + 2 ε²`.
2. **Recursive contraction and existential polylogarithmic length bound
   (`solovayKitaev_polylog_length`):**
   Combining `norm_groupCommutator_sub_le_of_mem_unitary` with `su2_commutator_factor` gives
   super-exponential error decay `(1 / 100) * (100 * ε₀) ^ ((3 / 2) ^ n)` at word length
   `≤ 5 ^ n * L₀`, yielding the sharp exponent `log 5 / log (3 / 2)`.
3. **Density of Clifford+T in `SU(2)` and compactness base net (`cliffordTSU2_dense`,
   `exists_baseNet_of_dense`, `solovayKitaev_of_dense`):**
   The product `R_z(π / 4) R_x(π / 4)` in `⟨H_SU2, T_SU2⟩` rotates by
   `θ₁ = 2 arccos(cos²(π / 8))` about
   `n₁ = (cos(π / 8), sin(π / 8), cos(π / 8)) / √(1 + cos²(π / 8))`.
   If `θ₁ / (4 π)` were rational, then `ζ = exp(i θ₁ / 2)` would be integral over `ℤ`, making
   `(ζ + ζ⁻¹ - 1)² = 1 / 2` integral over `ℤ`, contradicting `IsIntegral.mem_range_ratCast_iff`.
   By `dense_addSubgroupClosure_pair_iff`, signed integer powers of `V₁` are dense along `n₁`;
   conjugating by `R_z(π / 2) = T_SU2²` gives a second axis `n₂` with `(n₁ · n₂)² < 1 / 4 ≤ 1 / 2`,
   and `su2_five_factor_axes` lifts density to all of `SU(2)`. Compactness of `SU(2)` then yields a
   finite `ε₀`-net of bounded word length; passing to group commutators eliminates any `det = 1`
   requirement on the generators of `G`.
4. **Existential Clifford+T word-length bounds (`solovayKitaev_cliffordTSU2`,
   `solovayKitaev_cliffordT`, `solovayKitaev_compile_singleQubit`):**
   Instantiates the degree-`4` `Nat.clog` bound over `cliffordTSU2` (no global phase), over
   `{Gate.hadamard, Gate.phaseT}` (up to global phase, eliminating `T† = T⁷`), and on any wire
   `q : Fin n` of an `n`-qubit circuit via `Cslib.Quantum.singleWireEmb`.

## Main definitions

* `Cslib.Quantum.Synthesis.hadamardSU2`, `Cslib.Quantum.Synthesis.phaseTSU2`,
  `Cslib.Quantum.Synthesis.cliffordTSU2`: exposed `SU(2)`-normalized Hadamard and `T` generators
  and their inverse-closed generating set.

## Main results

* `Cslib.Quantum.Synthesis.norm_groupCommutator_sub_le_of_mem_unitary`: unconditional C*-ring
  group-commutator perturbation bound `8 δ ε + 2 ε²`.
* `Cslib.Quantum.Synthesis.solovayKitaev_polylog_length`: existential single-qubit `SU(2)`
  word-length bound with sharp exponent `log 5 / log (3 / 2)` from a base `ε₀`-net (intermediate
  step toward #3350).
* `Cslib.Quantum.Synthesis.cliffordTSU2_dense`,
  `Cslib.Quantum.Synthesis.exists_baseNet_of_dense`,
  `Cslib.Quantum.Synthesis.solovayKitaev_of_dense`: density of Clifford+T in `SU(2)`, compactness
  extraction of a finite `ε₀`-net, and existential degree-`4` word-length bound from any
  inverse-closed single-qubit gate set whose finite words are dense in `SU(2)`.
* `Cslib.Quantum.Synthesis.solovayKitaev_cliffordTSU2`,
  `Cslib.Quantum.Synthesis.solovayKitaev_cliffordT`,
  `Cslib.Quantum.Synthesis.solovayKitaev_compile_singleQubit`: existential degree-`4` Clifford+T
  word-length bounds on `SU(2)`, `U(2)`, and single-wire placements in `Circuit n` (intermediate
  steps toward #3350).

## References

* [C. M. Dawson, M. A. Nielsen, *The Solovay–Kitaev algorithm*][DawsonNielsen2006]
  (`arXiv:quant-ph/0505030v2`).
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010].
-/

public section

namespace Cslib.Quantum.Synthesis

open Matrix Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### 1. Group-commutator error contraction -/

/-- Shorthand for single-qubit `2 × 2` complex matrices. -/
local notation "M1" => Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ

private lemma prod_reverse_map_star (w : List (Gate 1)) :
    (w.reverse.map star).prod = star w.prod := by
  induction w with
  | nil => simp
  | cons g t ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append, ih]
    simp [star_mul]

private def commWord (v w : List (Gate 1)) : List (Gate 1) :=
  v ++ w ++ v.reverse.map star ++ w.reverse.map star

private lemma commWord_prod (v w : List (Gate 1)) :
    (commWord v w).prod = v.prod * w.prod * star v.prod * star w.prod := by
  simp only [commWord, List.prod_append, prod_reverse_map_star]

private lemma commWord_length (v w : List (Gate 1)) :
    (commWord v w).length = 2 * v.length + 2 * w.length := by
  simp only [commWord, List.length_append, List.length_map, List.length_reverse]
  omega

private lemma commWord_mem {G : Set (Gate 1)} (hGstar : ∀ g ∈ G, star g ∈ G)
    {v w : List (Gate 1)} (hv : ∀ g ∈ v, g ∈ G) (hw : ∀ g ∈ w, g ∈ G) :
    ∀ g ∈ commWord v w, g ∈ G := by
  intro g hg
  simp only [commWord, List.mem_append, List.mem_map, List.mem_reverse] at hg
  rcases hg with (((hg | hg) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
  · exact hv g hg
  · exact hw g hg
  · exact hGstar a (hv a ha)
  · exact hGstar a (hw a ha)

private lemma det_list_prod {G : Set (Gate 1)}
    (hGdet : ∀ g ∈ G, Matrix.det (g : M1) = 1)
    {w : List (Gate 1)} (hw : ∀ g ∈ w, g ∈ G) :
    Matrix.det ((w.prod : Gate 1) : M1) = 1 := by
  induction w with
  | nil => simp
  | cons g t ih =>
    rw [List.prod_cons, Submonoid.coe_mul, Matrix.det_mul, hGdet g (hw g List.mem_cons_self),
      ih fun x hx => hw x (List.mem_cons_of_mem g hx), one_mul]

private lemma norm_comm_le_of_le {E : Type*} [NormedRing E] {a b : E} {x y : ℝ}
    (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) : ‖a * b - b * a‖ ≤ 2 * x * y :=
  (norm_sub_le _ _).trans <| by
    nlinarith [norm_mul_le a b, norm_mul_le b a, norm_nonneg a, norm_nonneg b]

private lemma groupCommutator_sub_one_of_mem_unitary {E : Type*} [Ring E] [StarRing E]
    {a b : E} (ha : a ∈ unitary E) (hb : b ∈ unitary E) :
    a * b * star a * star b - 1 = (a * b - b * a) * (star a * star b) := by
  have hcancel : b * a * (star a * star b) = 1 := by
    rw [mul_assoc b, ← mul_assoc a, (Unitary.mem_iff.mp ha).2, one_mul, (Unitary.mem_iff.mp hb).2]
  rw [sub_mul, hcancel]
  simp only [mul_assoc]

/-- **C*-ring group-commutator perturbation bound** (an intermediate step toward #3350, after
[Dawson & Nielsen][DawsonNielsen2006]): in any unital C*-ring `E`, if unitaries `v, w, v', w'`
satisfy `‖v - 1‖, ‖w - 1‖ ≤ δ` and `‖v' - v‖, ‖w' - w‖ ≤ ε`, then
`‖v' * w' * star v' * star w' - v * w * star v * star w‖ ≤ 8 * δ * ε + 2 * ε ^ 2`. -/
theorem norm_groupCommutator_sub_le_of_mem_unitary
    {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    {v w v' w' : E}
    (hv : v ∈ unitary E) (hw : w ∈ unitary E)
    (hv' : v' ∈ unitary E) (hw' : w' ∈ unitary E)
    {δ ε : ℝ}
    (hV : ‖v - 1‖ ≤ δ) (hW : ‖w - 1‖ ≤ δ)
    (hV' : ‖v' - v‖ ≤ ε) (hW' : ‖w' - w‖ ≤ ε) :
    ‖v' * w' * star v' * star w' - v * w * star v * star w‖ ≤ 8 * δ * ε + 2 * ε ^ 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hV
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hV'
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [Subsingleton.elim (v' * w' * star v' * star w') (v * w * star v * star w), sub_self,
      norm_zero]
    positivity
  have hsplit :
      v' * w' * star v' * star w' - v * w * star v * star w =
        ((v' * w' - w' * v') - (v * w - w * v)) * (star v' * star w') +
          (v * w - w * v) * (star v' * star w' - star v * star w) := by
    rw [show v' * w' * star v' * star w' - v * w * star v * star w =
        (v' * w' * star v' * star w' - 1) - (v * w * star v * star w - 1) by abel,
      groupCommutator_sub_one_of_mem_unitary hv' hw',
      groupCommutator_sub_one_of_mem_unitary hv hw]
    noncomm_ring
  have hterm1 : ‖((v' * w' - w' * v') - (v * w - w * v)) * (star v' * star w')‖ ≤
      4 * δ * ε + 2 * ε ^ 2 := by
    let A := (v' - v) * (w - 1) - (w - 1) * (v' - v)
    let B := (v - 1) * (w' - w) - (w' - w) * (v - 1)
    let C := (v' - v) * (w' - w) - (w' - w) * (v' - v)
    have hid : (v' * w' - w' * v') - (v * w - w * v) = A + B + C := by
      dsimp only [A, B, C]
      noncomm_ring
    rw [CStarRing.norm_mul_mem_unitary _
        (Submonoid.mul_mem _ (Unitary.star_mem hv') (Unitary.star_mem hw')), hid]
    linarith [norm_add_le (A + B) C, norm_add_le A B,
      norm_comm_le_of_le hV' hW, norm_comm_le_of_le hV hW', norm_comm_le_of_le hV' hW']
  have hcomm_vw : ‖v * w - w * v‖ ≤ 2 * δ := by
    by_cases hδ1 : δ ≤ 1
    · rw [show v * w - w * v = (v - 1) * (w - 1) - (w - 1) * (v - 1) by noncomm_ring]
      nlinarith [norm_comm_le_of_le hV hW]
    · have htri := norm_sub_le (v * w) (w * v)
      rw [CStarRing.norm_of_mem_unitary (Submonoid.mul_mem _ hv hw),
        CStarRing.norm_of_mem_unitary (Submonoid.mul_mem _ hw hv)] at htri
      linarith
  have hstar_diff : ‖star v' * star w' - star v * star w‖ ≤ 2 * ε := by
    have hmul := norm_mul_sub_mul_le_of_mem_unitary (b := star v) (u := star w')
      (Unitary.star_mem hv') (Unitary.star_mem hw)
    rw [← star_sub, ← star_sub, norm_star, norm_star] at hmul
    linarith
  rw [hsplit]
  exact (norm_add_le _ _).trans <| by
    nlinarith [norm_mul_le (v * w - w * v) (star v' * star w' - star v * star w),
      norm_nonneg (v * w - w * v), norm_nonneg (star v' * star w' - star v * star w)]

/-! ### 2. Recursive Solovay–Kitaev approximation and polylogarithmic word length -/

private lemma norm_gate_comm_sub_le {V W V' W' : Gate 1} {δ ε : ℝ}
    (hV : ‖(V : M1) - 1‖ ≤ δ) (hW : ‖(W : M1) - 1‖ ≤ δ)
    (hV' : ‖(V' : M1) - V‖ ≤ ε) (hW' : ‖(W' : M1) - W‖ ≤ ε) :
    ‖((V' * W' * star V' * star W' : Gate 1) : M1) - (V * W * star V * star W : Gate 1)‖ ≤
      8 * δ * ε + 2 * ε ^ 2 := by
  simpa only [Submonoid.coe_mul, Unitary.coe_star] using
    norm_groupCommutator_sub_le_of_mem_unitary V.property W.property V'.property W'.property
      hV hW hV' hW'

private lemma norm_gate_mul_right_sub (A B U : Gate 1) :
    ‖((A * U : Gate 1) : M1) - (B * U : Gate 1)‖ = ‖(A : M1) - B‖ := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← sub_mul]
  exact CStarRing.norm_mul_mem_unitary _ U.property

private lemma norm_gate_mul_star_sub_one (A B : Gate 1) :
    ‖((A * star B : Gate 1) : M1) - 1‖ = ‖(A : M1) - B‖ := by
  simpa only [Unitary.mul_star_self, OneMemClass.coe_one] using
    norm_gate_mul_right_sub A B (star B)

private lemma norm_gate_conj_sub (S A B : Gate 1) :
    ‖((S * A * star S : Gate 1) : M1) - (S * B * star S : Gate 1)‖ = ‖(A : M1) - B‖ := by
  rw [norm_gate_mul_right_sub (S * A) (S * B) (star S), Submonoid.coe_mul, Submonoid.coe_mul,
    ← mul_sub]
  exact CStarRing.norm_mem_unitary_mul _ S.property

private lemma solovayKitaevStep {G : Set (Gate 1)}
    (hGdet : ∀ g ∈ G, Matrix.det (g : M1) = 1)
    (hGstar : ∀ g ∈ G, star g ∈ G)
    {L : ℕ} {η : ℝ} (hη1 : η ≤ 1)
    (hnet : ∀ U : Gate 1, Matrix.det (U : M1) = 1 →
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ L ∧
        ‖((w.prod : Gate 1) : M1) - U‖ ≤ η)
    {U : Gate 1} (hU : Matrix.det (U : M1) = 1) :
    ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ 5 * L ∧
      ‖((w.prod : Gate 1) : M1) - U‖ ≤ 10 * Real.sqrt η * η := by
  obtain ⟨u, huG, hulen, huerr⟩ := hnet U hU
  have hη0 : 0 ≤ η := (norm_nonneg _).trans huerr
  set Δ : Gate 1 := U * star u.prod
  have hdetΔ : Matrix.det (Δ : M1) = 1 := by
    rw [Submonoid.coe_mul, Matrix.det_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose, hU, det_list_prod hGdet huG, star_one, mul_one]
  have hΔnorm : ‖(Δ : M1) - 1‖ ≤ η := by
    rw [norm_gate_mul_star_sub_one, norm_sub_rev]
    exact huerr
  obtain ⟨V, W, hdetV, hdetW, hΔcomm, hVnorm, hWnorm⟩ := su2_commutator_factor hdetΔ
  obtain ⟨v, hvG, hvlen, hverr⟩ := hnet V hdetV
  obtain ⟨w, hwG, hwlen, hwerr⟩ := hnet W hdetW
  refine ⟨commWord v w ++ u,
    fun g hg => (List.mem_append.mp hg).elim (commWord_mem hGstar hvG hwG g) (huG g), ?_, ?_⟩
  · simp only [List.length_append, commWord_length]
    omega
  · have hUeq : U = V * W * star V * star W * u.prod := by
      rw [← hΔcomm, mul_assoc, Unitary.star_mul_self, mul_one]
    rw [List.prod_append, commWord_prod, hUeq, norm_gate_mul_right_sub]
    have hcomm := norm_gate_comm_sub_le (hVnorm.trans (Real.sqrt_le_sqrt hΔnorm))
      (hWnorm.trans (Real.sqrt_le_sqrt hΔnorm)) hverr hwerr
    have hsq : η ^ 2 = Real.sqrt η * (Real.sqrt η * η) := by
      rw [sq, ← mul_assoc, Real.mul_self_sqrt hη0]
    nlinarith [Real.sqrt_le_one.mpr hη1, mul_nonneg (Real.sqrt_nonneg η) hη0]

private lemma log_inv_pos_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < Real.log (1 / q) := by
  rw [one_div, Real.log_inv]
  linarith [Real.log_neg hq0 hq1]

private lemma exists_word_approx_of_baseNet {G : Set (Gate 1)}
    (hGdet : ∀ g ∈ G, Matrix.det (g : M1) = 1)
    (hGstar : ∀ g ∈ G, star g ∈ G)
    {L₀ : ℕ} {ε₀ : ℝ} (hε₀ : 100 * ε₀ ≤ 1)
    (hnet : ∀ U : Gate 1, Matrix.det (U : M1) = 1 →
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ L₀ ∧
        ‖((w.prod : Gate 1) : M1) - U‖ ≤ ε₀) :
    ∀ n : ℕ, ∀ U : Gate 1, Matrix.det (U : M1) = 1 →
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ 5 ^ n * L₀ ∧
        ‖((w.prod : Gate 1) : M1) - U‖ ≤ (1 / 100 : ℝ) * (100 * ε₀) ^ ((3 / 2 : ℝ) ^ n) := by
  have hε₀0 : 0 ≤ ε₀ := by
    obtain ⟨_, _, _, hw⟩ := hnet 1 Matrix.det_one
    exact (norm_nonneg _).trans hw
  intro n
  induction n with
  | zero =>
    intro U hU
    simpa only [pow_zero, one_mul, Real.rpow_one, one_div,
      inv_mul_cancel_left₀ (by norm_num : (100 : ℝ) ≠ 0)] using hnet U hU
  | succ n ih =>
    intro U hU
    set q : ℝ := 100 * ε₀
    have hq0 : 0 ≤ q := by positivity
    set η : ℝ := (1 / 100 : ℝ) * q ^ ((3 / 2 : ℝ) ^ n)
    have hη1 : η ≤ 1 := by
      dsimp only [η]
      linarith [Real.rpow_le_one hq0 hε₀ (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) ^ n)]
    obtain ⟨w, hwG, hwlen, hwerr⟩ := solovayKitaevStep hGdet hGstar hη1 ih hU
    refine ⟨w, hwG, hwlen.trans_eq (by ring), hwerr.trans_eq ?_⟩
    have hsqrt_η : Real.sqrt η = (1 / 10 : ℝ) * q ^ ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n) := by
      have h10 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
        rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), h10, Real.sqrt_eq_rpow, ← Real.rpow_mul hq0,
        mul_comm ((3 / 2 : ℝ) ^ n)]
    rw [hsqrt_η]
    dsimp only [η]
    rw [show 10 * ((1 / 10 : ℝ) * q ^ ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n)) *
        ((1 / 100 : ℝ) * q ^ ((3 / 2 : ℝ) ^ n)) =
        (1 / 100 : ℝ) * (q ^ ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n) * q ^ ((3 / 2 : ℝ) ^ n)) by ring,
      ← Real.rpow_add' hq0 (by positivity)]
    congr 2
    ring

/-- **Existential single-qubit `SU(2)` Solovay–Kitaev word-length bound (sharp exponent)**
(an intermediate step toward #3350, after [Dawson & Nielsen][DawsonNielsen2006]): this is a
noncomputable `Prop`-valued word-length bound for single-qubit `SU(2)` gates, not a classical
polylogarithmic-time synthesis algorithm and not multi-qubit `SU(2^n)` synthesis. Given an
inverse-closed `SU(2)` gate set `G` with a base `ε₀`-net of word length at most `L₀` (`0 < ε₀`,
`100 * ε₀ < 1`), every `U ∈ SU(2)` is approximated within `ε > 0` by a word over `G` of length at
most `L₀ * (max 1 ((3 / 2) * (log (1 / ε) / log (1 / (100 * ε₀))))) ^ (log 5 / log (3 / 2))`. -/
theorem solovayKitaev_polylog_length {G : Set (Gate 1)}
    (hGdet : ∀ g ∈ G, Matrix.det (g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1)
    (hGstar : ∀ g ∈ G, star g ∈ G)
    {L₀ : ℕ} {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀ : 100 * ε₀ < 1)
    (hnet : ∀ U : Gate 1, Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 →
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ L₀ ∧
        ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - U‖ ≤ ε₀)
    {U : Gate 1} (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧
      ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - U‖ ≤ ε ∧
      (w.length : ℝ) ≤
        (L₀ : ℝ) *
          (max 1 ((3 / 2 : ℝ) * (Real.log (1 / ε) / Real.log (1 / (100 * ε₀))))) ^
            (Real.log 5 / Real.log (3 / 2)) := by
  classical
  set q : ℝ := 100 * ε₀
  have hlog_inv_q_pos : 0 < Real.log (1 / q) := log_inv_pos_of_lt_one (by positivity) hε₀
  set T : ℝ := Real.log (1 / ε) / Real.log (1 / q)
  have hex : ∃ n : ℕ, T ≤ (3 / 2 : ℝ) ^ n :=
    (pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 3 / 2)).imp fun _ h => h.le
  let n : ℕ := Nat.find hex
  have hn_ge : T ≤ (3 / 2 : ℝ) ^ n := Nat.find_spec hex
  have hn_le : (3 / 2 : ℝ) ^ n ≤ max 1 ((3 / 2 : ℝ) * T) := by
    rcases hn0 : n with _ | m
    · exact le_max_left _ _
    · have hm_lt : (3 / 2 : ℝ) ^ m < T := lt_of_not_ge (Nat.find_min hex (by omega))
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left hm_lt.le (by norm_num)).trans (le_max_right _ _)
  obtain ⟨w, hwG, hwlen, hwerr⟩ :=
    exists_word_approx_of_baseNet hGdet hGstar hε₀.le hnet n U hU
  have herr_le : (1 / 100 : ℝ) * q ^ ((3 / 2 : ℝ) ^ n) ≤ ε := by
    have h1 : Real.log (1 / ε) ≤ (3 / 2 : ℝ) ^ n * Real.log (1 / q) :=
      (div_le_iff₀ hlog_inv_q_pos).mp hn_ge
    have hrpow : q ^ ((3 / 2 : ℝ) ^ n) ≤ ε := by real_log [h1]
    linarith
  have h5_rpow : ((5 ^ n : ℕ) : ℝ) = ((3 / 2 : ℝ) ^ n) ^ (Real.log 5 / Real.log (3 / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne',
      Real.exp_log (by norm_num), Real.rpow_natCast]
    norm_cast
  refine ⟨w, hwG, hwerr.trans herr_le, ?_⟩
  have hexp_nn : 0 ≤ Real.log 5 / Real.log (3 / 2) :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  calc (w.length : ℝ)
      ≤ (L₀ : ℝ) * ((3 / 2 : ℝ) ^ n) ^ (Real.log 5 / Real.log (3 / 2)) := by
        rw [← h5_rpow]
        exact_mod_cast (hwlen.trans_eq (mul_comm _ _))
    _ ≤ (L₀ : ℝ) * (max 1 ((3 / 2 : ℝ) * T)) ^ (Real.log 5 / Real.log (3 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn_le hexp_nn)
          (Nat.cast_nonneg L₀)

private lemma solovayKitaev_clog_length {G : Set (Gate 1)}
    (hGdet : ∀ g ∈ G, Matrix.det (g : M1) = 1)
    (hGstar : ∀ g ∈ G, star g ∈ G)
    {L₀ : ℕ} {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀ : 100 * ε₀ < 1)
    (hnet : ∀ U : Gate 1, Matrix.det (U : M1) = 1 →
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ L₀ ∧
        ‖((w.prod : Gate 1) : M1) - U‖ ≤ ε₀) :
    ∃ C : ℕ, ∀ U : Gate 1, Matrix.det (U : M1) = 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧
          ‖((w.prod : Gate 1) : M1) - U‖ ≤ ε ∧
          w.length ≤ C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 := by
  set q : ℝ := 100 * ε₀
  have hlog_inv_q_pos : 0 < Real.log (1 / q) := log_inv_pos_of_lt_one (by positivity) hε₀
  set A : ℝ := max 1 ((3 / 2 : ℝ) * (Real.log 2 / Real.log (1 / q)))
  have hA1 : 1 ≤ A := le_max_left _ _
  refine ⟨L₀ * Nat.ceil (A ^ 4), fun U hU ε hε => ?_⟩
  obtain ⟨w, hwG, hwerr, hwlen⟩ :=
    solovayKitaev_polylog_length hGdet hGstar hε₀_pos hε₀ hnet hU hε
  refine ⟨w, hwG, hwerr, ?_⟩
  set k : ℕ := Nat.clog 2 ⌈1 / ε⌉₊
  have hlog_le : Real.log (1 / ε) ≤ (k : ℝ) * Real.log 2 :=
    (Real.log_le_log (by positivity)
      ((Nat.le_ceil (1 / ε)).trans
        (by exact_mod_cast Nat.le_pow_clog (by norm_num) ⌈1 / ε⌉₊))).trans_eq
      (Real.log_pow 2 k)
  set B : ℝ := max 1 ((3 / 2 : ℝ) * (Real.log (1 / ε) / Real.log (1 / q)))
  have hB_le : B ≤ A * ((k + 1 : ℕ) : ℝ) := by
    push_cast
    refine max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) ?_
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlog_inv_q_pos.le)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hA_ge : (3 / 2 : ℝ) * (Real.log 2 / Real.log (1 / q)) ≤ A := le_max_right _ _
    have hrew : (3 / 2 : ℝ) * ((k : ℝ) * Real.log 2 / Real.log (1 / q)) =
        ((3 / 2 : ℝ) * (Real.log 2 / Real.log (1 / q))) * (k : ℝ) := by ring
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hexp_le : Real.log 5 / Real.log (3 / 2) ≤ 4 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))]
    real_log [show (5 : ℝ) ≤ (3 / 2) ^ 4 by norm_num]
  exact_mod_cast show (w.length : ℝ) ≤ ((L₀ * Nat.ceil (A ^ 4) * (k + 1) ^ 4 : ℕ) : ℝ) by
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB4 : B ^ 4 ≤ (Nat.ceil (A ^ 4) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 4 :=
      (pow_le_pow_left₀ (by linarith) hB_le 4).trans <| by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    calc (w.length : ℝ)
        ≤ (L₀ : ℝ) * B ^ (Real.log 5 / Real.log (3 / 2)) := hwlen
      _ ≤ (L₀ : ℝ) * B ^ ((4 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hB1 (by exact_mod_cast hexp_le))
            (Nat.cast_nonneg L₀)
      _ ≤ (L₀ : ℝ) * ((Nat.ceil (A ^ 4) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 4) := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left hB4 (Nat.cast_nonneg L₀)
      _ = ((L₀ * Nat.ceil (A ^ 4) * (k + 1) ^ 4 : ℕ) : ℝ) := by
          push_cast
          ring

/-! ### 3. Density of Clifford+T in `SU(2)` and compactness base net -/

/-- The `SU(2)`-normalized Hadamard gate `(-i) • H = R_{(1/√2, 0, 1/√2)}(π)`. -/
@[expose] noncomputable def hadamardSU2 : Gate 1 :=
  rotAxis ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num) Real.pi

/-- The `SU(2)`-normalized `T` gate `e^{-i π / 8} • T = R_z(π / 4)`. -/
@[expose] noncomputable def phaseTSU2 : Gate 1 :=
  rotZ (Real.pi / 4)

/-- The inverse-closed `SU(2)`-normalized Clifford+T generating set
`{H_SU2, H_SU2†, T_SU2, T_SU2†}`. -/
@[expose] noncomputable def cliffordTSU2 : Set (Gate 1) :=
  {hadamardSU2, star hadamardSU2, phaseTSU2, star phaseTSU2}

/-- Matrix relation `hadamardSU2 = (-i) • Gate.hadamard`. -/
theorem hadamardSU2_eq_smul_hadamard :
    (hadamardSU2 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      (-Complex.I) • (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [hadamardSU2, rotAxis_apply, Gate.hadamard_apply, Matrix.smul_apply, smul_eq_mul,
      hy, hx, Bool.false_eq_true, Bool.true_eq_false, Bool.and_false, Bool.false_and,
      Bool.and_self, ↓reduceIte, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
      Complex.ofReal_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_div,
      Complex.ofReal_inv, mul_one, mul_zero, add_zero, zero_sub, neg_mul, mul_neg] <;>
    ring

/-- Every generator in `cliffordTSU2` lies in `SU(2)` (`det g = 1`). -/
theorem det_mem_cliffordTSU2 :
    ∀ g ∈ cliffordTSU2, Matrix.det (g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
  rintro g (rfl | rfl | rfl | rfl) <;>
    simp [hadamardSU2, phaseTSU2, rotZ_eq_rotAxis, det_rotAxis]

/-- `cliffordTSU2` is closed under adjoints (`star`). -/
theorem star_mem_cliffordTSU2 : ∀ g ∈ cliffordTSU2, star g ∈ cliffordTSU2 := by
  rintro g (rfl | rfl | rfl | rfl) <;> simp [cliffordTSU2]

private lemma star_hadamard : star Gate.hadamard = Gate.hadamard := by
  apply Subtype.ext
  ext y x
  simpa only [Unitary.coe_star, Matrix.star_apply, Gate.hadamard_apply, Gate.hadamardMatrix] using
    congrFun (congrFun Gate.star_hadamardMatrix (y 0)) (x 0)

private lemma hadamardSU2_conj (A : Gate 1) :
    hadamardSU2 * A * star hadamardSU2 = Gate.hadamard * A * Gate.hadamard := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star, Submonoid.coe_mul, Submonoid.coe_mul,
    hadamardSU2_eq_smul_hadamard, star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
    ← Unitary.coe_star, star_hadamard, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    show Complex.I * -Complex.I = 1 by linear_combination -Complex.I_sq, one_smul]

private lemma phaseTSU2_sq_eq_rotZ : phaseTSU2 * phaseTSU2 = rotZ (Real.pi / 2) := by
  rw [phaseTSU2, rotZ_eq_rotAxis, rotZ_eq_rotAxis, ← rotAxis_add]
  congr 1
  ring

/-! #### The irrational-angle rotation `R_z(π / 4) * R_x(π / 4)` -/

private lemma cos_sq_pi_div_eight :
    Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
  have h1 := Real.cos_two_mul (Real.pi / 8)
  rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h1
  linarith

private lemma sin_pi_div_eight_pos : 0 < Real.sin (Real.pi / 8) :=
  Real.sin_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private noncomputable def skAxis1 : Fin 3 → ℝ :=
  let c := Real.cos (Real.pi / 8)
  let s := Real.sin (Real.pi / 8)
  let R := Real.sqrt (1 + c ^ 2)
  ![c / R, s / R, c / R]

private lemma skAxis1_unit : skAxis1 0 ^ 2 + skAxis1 1 ^ 2 + skAxis1 2 ^ 2 = 1 := by
  simp only [skAxis1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpos : 0 < 1 + Real.cos (Real.pi / 8) ^ 2 := by positivity
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  linarith [Real.cos_sq_add_sin_sq (Real.pi / 8), Real.sq_sqrt hpos.le]

private noncomputable def cliffordTAngle : ℝ :=
  2 * Real.arccos (Real.cos (Real.pi / 8) ^ 2)

private lemma cos_half_cliffordTAngle :
    Real.cos (cliffordTAngle / 2) = Real.cos (Real.pi / 8) ^ 2 := by
  dsimp only [cliffordTAngle]
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact Real.cos_arccos (by nlinarith) (by nlinarith [Real.cos_sq_add_sin_sq (Real.pi / 8)])

private lemma sin_half_cliffordTAngle :
    Real.sin (cliffordTAngle / 2) =
      Real.sin (Real.pi / 8) * Real.sqrt (1 + Real.cos (Real.pi / 8) ^ 2) := by
  dsimp only [cliffordTAngle]
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos,
    show 1 - (Real.cos (Real.pi / 8) ^ 2) ^ 2 =
        Real.sin (Real.pi / 8) ^ 2 * (1 + Real.cos (Real.pi / 8) ^ 2) by
      nlinarith [Real.cos_sq_add_sin_sq (Real.pi / 8)],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq sin_pi_div_eight_pos.le]

private lemma rotZ_mul_rotX_eq_rotAxis :
    rotZ (Real.pi / 4) * rotX (Real.pi / 4) = rotAxis skAxis1 skAxis1_unit cliffordTAngle := by
  rw [rotZ_eq_rotAxis]
  apply Subtype.ext
  rw [Submonoid.coe_mul]
  have hRC : (Real.sqrt (1 + Real.cos (Real.pi / 8) ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi8R : (Real.pi / 4 : ℝ) / 2 = Real.pi / 8 := by ring
  have hsymm (b : Bool) : (Equiv.funUnique (Fin 1) Bool).symm b 0 = b := rfl
  ext y x
  rw [Matrix.mul_apply, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [rotX_apply, rotAxis_apply, hy, hx, hsymm, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero, mul_one, hpi8R, cos_half_cliffordTAngle,
      sin_half_cliffordTAngle, skAxis1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_div] <;>
    field_simp [hRC] <;>
    ring

private lemma irrational_cliffordT_angle : Irrational (cliffordTAngle / (4 * Real.pi)) := by
  intro ⟨q, hq⟩
  set α : ℝ := cliffordTAngle / 2
  set ζ : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hζ_pow : ζ ^ q.den = 1 := by
    have h1 : ((q.num : ℝ) / (q.den : ℝ)) * (4 * Real.pi) = cliffordTAngle := by
      rw [← Rat.cast_def, hq, div_mul_cancel₀ _ (by positivity)]
    have hα : (q.den : ℝ) * α = (q.num : ℝ) * (2 * Real.pi) := by
      have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      field_simp [hden] at h1
      dsimp only [α]
      linarith
    have hαC : ((q.den : ℝ) * α : ℂ) = ((q.num : ℝ) * (2 * Real.pi) : ℂ) := by exact_mod_cast hα
    rw [← Complex.exp_natCast_mul, show (q.den : ℂ) * (Complex.I * (α : ℂ)) =
        (q.num : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast at hαC ⊢
      linear_combination Complex.I * hαC, Complex.exp_int_mul_two_pi_mul_I]
  have hmonic : (Polynomial.X ^ q.den - 1 : Polynomial ℤ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 q.pos.ne'
  have hint_sq : IsIntegral ℤ ((ζ + ζ⁻¹ - 1) ^ 2) :=
    ((IsIntegral.add ⟨_, hmonic, by simp [hζ_pow]⟩
      ⟨_, hmonic, by simp [inv_pow, hζ_pow]⟩).sub isIntegral_one).pow 2
  have hval : (ζ + ζ⁻¹ - 1) ^ 2 = (1 / 2 : ℂ) := by
    have hsum : ζ + ζ⁻¹ = ((1 + Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [show (1 + Real.sqrt 2 / 2 : ℝ) = 2 * Real.cos α by
          rw [show α = cliffordTAngle / 2 from rfl, cos_half_cliffordTAngle, cos_sq_pi_div_eight]
          ring,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      simp only [ζ, ← Complex.exp_neg, mul_comm Complex.I, neg_mul]
      ring
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    rw [hsum]
    push_cast
    linear_combination hsq / 4
  rw [hval] at hint_sq
  obtain ⟨k, hk⟩ := hint_sq.mem_range_ratCast_iff.mp ⟨(1 / 2 : ℚ), by norm_num⟩
  have h2k : (2 * k : ℤ) = 1 := by
    have : ((2 * k : ℤ) : ℂ) = 1 := by
      push_cast
      linear_combination 2 * hk
    exact_mod_cast this
  omega

/-! #### Density along `skAxis1` and `R_z(π / 2) · skAxis1` -/

private lemma rotAxis_add_int_four_pi (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) (m : ℤ) :
    rotAxis n hn (θ + (m : ℝ) * (4 * Real.pi)) = rotAxis n hn θ := by
  apply Subtype.ext
  change (rotAxis n hn (θ + (m : ℝ) * (4 * Real.pi)) : M1) = (rotAxis n hn θ : M1)
  rw [rotAxis_coe, rotAxis_coe,
    show (θ + (m : ℝ) * (4 * Real.pi)) / 2 = θ / 2 + (m : ℝ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma rotAxis_pow_nat (n : Fin 3 → ℝ)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (θ : ℝ) (k : ℕ) :
    rotAxis n hn θ ^ k = rotAxis n hn ((k : ℝ) * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← rotAxis_add, Nat.cast_succ]
    congr 1
    ring

private lemma exists_cliffordTSU2_approx_rotAxis1 (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ cliffordTSU2) ∧
      ‖((w.prod : Gate 1) : M1) - rotAxis skAxis1 skAxis1_unit θ‖ < ε := by
  have hdense := dense_addSubgroupClosure_pair_iff.mpr irrational_cliffordT_angle
  obtain ⟨_, hdist, hx⟩ := Metric.dense_iff.mp hdense θ (2 * ε) (by positivity)
  obtain ⟨k, m, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
  let genWord : List (Gate 1) := [phaseTSU2, hadamardSU2, phaseTSU2, star hadamardSU2]
  have hgen_eval : genWord.prod = rotAxis skAxis1 skAxis1_unit cliffordTAngle := by
    rw [show genWord.prod = phaseTSU2 * (hadamardSU2 * phaseTSU2 * star hadamardSU2) by
      simp [genWord, mul_assoc], hadamardSU2_conj, phaseTSU2, hadamard_conj_rotZ,
      rotZ_mul_rotX_eq_rotAxis]
  have hgen_mem : ∀ g ∈ genWord, g ∈ cliffordTSU2 := fun g hg => by
    simp only [genWord, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [cliffordTSU2]
  let base : List (Gate 1) := if 0 ≤ k then genWord else genWord.reverse.map star
  refine ⟨(List.replicate k.natAbs base).flatten, fun g hg => ?_, ?_⟩
  · obtain ⟨_, hmem, hgl⟩ := List.mem_flatten.mp hg
    rw [(List.mem_replicate.mp hmem).2] at hgl
    by_cases hk : 0 ≤ k
    · exact hgen_mem g (by simpa only [base, hk, ↓reduceIte] using hgl)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (by simpa only [base, hk, ↓reduceIte] using hgl)
      exact star_mem_cliffordTSU2 a (hgen_mem a (List.mem_reverse.mp ha))
  · have hw_eval : (List.replicate k.natAbs base).flatten.prod =
        rotAxis skAxis1 skAxis1_unit ((k : ℝ) * cliffordTAngle) := by
      rw [List.prod_flatten, List.map_replicate, List.prod_replicate]
      by_cases hk : 0 ≤ k
      · simp only [base, hk, ↓reduceIte, hgen_eval, rotAxis_pow_nat]
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hk]
      · simp only [base, hk, ↓reduceIte, prod_reverse_map_star, hgen_eval, star_rotAxis,
          rotAxis_pow_nat]
        rw [mul_neg, ← neg_mul, ← Int.cast_natCast, ← Int.cast_neg,
          show -(k.natAbs : ℤ) = k by omega]
    set φ : ℝ := (k : ℝ) * cliffordTAngle + (m : ℝ) * (4 * Real.pi) - θ
    have hφ_eq :
        (List.replicate k.natAbs base).flatten.prod * star (rotAxis skAxis1 skAxis1_unit θ) =
        rotAxis skAxis1 skAxis1_unit φ := by
      rw [hw_eval, show (k : ℝ) * cliffordTAngle = (φ + θ) + ((-m : ℤ) : ℝ) * (4 * Real.pi) by
        dsimp only [φ]
        push_cast
        ring, rotAxis_add_int_four_pi, star_rotAxis, ← rotAxis_add]
      congr 1
      ring
    rw [← norm_gate_mul_star_sub_one, hφ_eq, norm_rotAxis_sub_one]
    rw [Metric.mem_ball, Real.dist_eq] at hdist
    have hφ_lt : |φ| < 2 * ε := by simpa only [φ, zsmul_eq_mul] using hdist
    have hsin : |Real.sin (φ / 4)| ≤ |φ| / 4 := by
      simpa [abs_div] using (Real.abs_sin_le_abs : |Real.sin (φ / 4)| ≤ |φ / 4|)
    linarith

private noncomputable def skAxis2 : Fin 3 → ℝ :=
  ![-(skAxis1 1), skAxis1 0, skAxis1 2]

private lemma skAxis2_unit : skAxis2 0 ^ 2 + skAxis2 1 ^ 2 + skAxis2 2 ^ 2 = 1 := by
  simp only [skAxis2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith [skAxis1_unit]

private lemma exists_cliffordTSU2_approx_rotAxis2 (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ cliffordTSU2) ∧
      ‖((w.prod : Gate 1) : M1) - rotAxis skAxis2 skAxis2_unit θ‖ < ε := by
  obtain ⟨w, hwG, hwerr⟩ := exists_cliffordTSU2_approx_rotAxis1 θ hε
  let w' : List (Gate 1) := [phaseTSU2, phaseTSU2] ++ w ++ [star phaseTSU2, star phaseTSU2]
  refine ⟨w', fun g hg => ?_, ?_⟩
  · simp only [w', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((rfl | rfl) | hg) | (rfl | rfl) <;>
      first | exact hwG g hg | simp [cliffordTSU2]
  · have heval : w'.prod = rotZ (Real.pi / 2) * w.prod * star (rotZ (Real.pi / 2)) := by
      simp only [w', List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        ← phaseTSU2_sq_eq_rotZ, star_mul, mul_assoc]
    have hrot2 : rotZ (Real.pi / 2) * rotAxis skAxis1 skAxis1_unit θ * star (rotZ (Real.pi / 2)) =
        rotAxis skAxis2 skAxis2_unit θ := by
      rw [rotZ_conj_rotAxis (Real.pi / 2) skAxis1 skAxis1_unit θ]
      congr 1
      funext i
      fin_cases i <;> simp [skAxis2, Real.cos_pi_div_two, Real.sin_pi_div_two]
    rwa [heval, ← hrot2, norm_gate_conj_sub]

/-- **Density of `cliffordTSU2` in `SU(2)`** (an intermediate step toward #3350, after
[Nielsen & Chuang][NielsenChuang2010]): every single-qubit gate `U ∈ SU(2)` is approximated
arbitrarily closely in `ℓ²` operator norm by a finite word over `cliffordTSU2`. This is a
noncomputable existential statement with no word-length or classical runtime bound. -/
theorem cliffordTSU2_dense {U : Gate 1}
    (hU : Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ cliffordTSU2) ∧
      ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - U‖ < ε := by
  have hdot : (skAxis1 0 * skAxis2 0 + skAxis1 1 * skAxis2 1 + skAxis1 2 * skAxis2 2) ^ 2 ≤
      1 / 2 := by
    set a : ℝ := skAxis1 0 * skAxis2 0 + skAxis1 1 * skAxis2 1 + skAxis1 2 * skAxis2 2
    have ha_eq : a = Real.cos (Real.pi / 8) ^ 2 / (1 + Real.cos (Real.pi / 8) ^ 2) := by
      simp only [a, skAxis2, skAxis1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hpos : 0 < 1 + Real.cos (Real.pi / 8) ^ 2 := by positivity
      field_simp [(Real.sqrt_pos.mpr hpos).ne']
      linear_combination -Real.cos (Real.pi / 8) ^ 2 * Real.sq_sqrt hpos.le
    have ha_lt : a < 1 / 2 := by
      rw [ha_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [sq_pos_of_pos sin_pi_div_eight_pos, Real.cos_sq_add_sin_sq (Real.pi / 8)]
    have ha0 : 0 ≤ a := ha_eq ▸ by positivity
    nlinarith
  obtain ⟨t, α, β, γ, hUeq⟩ := su2_five_factor_axes skAxis1_unit skAxis2_unit hdot hU
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨w₁, hw₁G, hw₁⟩ := exists_cliffordTSU2_approx_rotAxis1 α hε5
  obtain ⟨w₂, hw₂G, hw₂⟩ := exists_cliffordTSU2_approx_rotAxis2 t hε5
  obtain ⟨w₃, hw₃G, hw₃⟩ := exists_cliffordTSU2_approx_rotAxis1 β hε5
  obtain ⟨w₄, hw₄G, hw₄⟩ := exists_cliffordTSU2_approx_rotAxis2 (-t) hε5
  obtain ⟨w₅, hw₅G, hw₅⟩ := exists_cliffordTSU2_approx_rotAxis1 γ hε5
  refine ⟨w₁ ++ w₂ ++ w₃ ++ w₄ ++ w₅, fun g hg => ?_, ?_⟩
  · simp only [List.mem_append] at hg
    grind
  · rw [hUeq]
    simp only [List.prod_append]
    have hmul (A B C D : Gate 1) :
        ‖((A * B : Gate 1) : M1) - (C * D : Gate 1)‖ ≤
          ‖(B : M1) - D‖ + ‖(A : M1) - C‖ := by
      rw [Submonoid.coe_mul, Submonoid.coe_mul]
      exact norm_mul_sub_mul_le_of_mem_unitary A.property D.property
    set R1 := rotAxis skAxis1 skAxis1_unit α
    set R2 := rotAxis skAxis2 skAxis2_unit t
    set R3 := rotAxis skAxis1 skAxis1_unit β
    set R4 := rotAxis skAxis2 skAxis2_unit (-t)
    set R5 := rotAxis skAxis1 skAxis1_unit γ
    linarith [hmul w₁.prod w₂.prod R1 R2, hmul (w₁.prod * w₂.prod) w₃.prod (R1 * R2) R3,
      hmul (w₁.prod * w₂.prod * w₃.prod) w₄.prod (R1 * R2 * R3) R4,
      hmul (w₁.prod * w₂.prod * w₃.prod * w₄.prod) w₅.prod (R1 * R2 * R3 * R4) R5]

/-- **Compactness extraction of a finite `ε₀`-net in `SU(2)`** (an intermediate step toward #3350):
any gate set `G` whose finite words are dense in `SU(2)` admits a bounded word length `L₀` forming
an `ε₀`-net of `SU(2)` for every `ε₀ > 0`. This extraction is noncomputable. -/
theorem exists_baseNet_of_dense {G : Set (Gate 1)}
    (hdense : ∀ U : Gate 1, Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧
        ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - U‖ < ε)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ L₀ : ℕ, ∀ U : Gate 1, Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 →
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ L₀ ∧
        ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - U‖ ≤ ε₀ := by
  let S : Set M1 := {M | M * star M = 1 ∧ Matrix.det M = 1}
  have hS_closed : IsClosed S :=
    (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have hS_sub : S ⊆ Metric.closedBall (0 : M1) 1 := fun M hM => by
    rw [Metric.mem_closedBall, dist_zero_right,
      CStarRing.norm_of_mem_unitary (Matrix.mem_unitaryGroup_iff.mpr hM.1)]
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : M1) 1).of_isClosed_subset hS_closed hS_sub
  let ι := {w : List (Gate 1) // ∀ g ∈ w, g ∈ G}
  let ballOf : ι → Set M1 := fun w => Metric.ball ((w.val.prod : Gate 1) : M1) ε₀
  have hcover : S ⊆ ⋃ w : ι, ballOf w := fun M hM => by
    obtain ⟨w, hwG, hwerr⟩ := hdense ⟨M, Matrix.mem_unitaryGroup_iff.mpr hM.1⟩ hM.2 ε₀ hε₀
    exact Set.mem_iUnion.mpr ⟨⟨w, hwG⟩, by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]⟩
  obtain ⟨F, hF⟩ := hS_compact.elim_finite_subcover ballOf (fun _ => Metric.isOpen_ball) hcover
  refine ⟨F.sup (fun w => w.val.length), fun U hU => ?_⟩
  obtain ⟨w, hwF, hball⟩ := by
    simpa only [Set.mem_iUnion, exists_prop] using
      hF (show (U : M1) ∈ S from ⟨Matrix.mem_unitaryGroup_iff.mp U.property, hU⟩)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hball
  exact ⟨w.val, w.property, Finset.le_sup (f := fun x : ι => x.val.length) hwF, hball.le⟩

private lemma exists_su2_commutator_baseNet {G : Set (Gate 1)}
    (hGstar : ∀ g ∈ G, star g ∈ G) {L₀ : ℕ}
    (hnet₀ : ∀ U : Gate 1, Matrix.det (U : M1) = 1 →
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ L₀ ∧
        ‖((w.prod : Gate 1) : M1) - U‖ ≤ 1 / 4000) :
    ∃ G' : Set (Gate 1),
      (∀ h ∈ G', Matrix.det (h : M1) = 1) ∧
      (∀ h ∈ G', star h ∈ G') ∧
      (∀ h ∈ G', ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ 4 * L₀ ∧ w.prod = h) ∧
      (∀ U : Gate 1, Matrix.det (U : M1) = 1 →
        ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G') ∧ w.length ≤ 1 ∧
          ‖((w.prod : Gate 1) : M1) - U‖ ≤ 1 / 200) := by
  let G' : Set (Gate 1) :=
    {h | Matrix.det (h : M1) = 1 ∧
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ 4 * L₀ ∧ w.prod = h}
  refine ⟨G', fun _ hh => hh.1, ?_, fun _ hh => hh.2, ?_⟩
  · rintro h ⟨hdet, w, hwG, hwlen, rfl⟩
    refine ⟨by rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        hdet, star_one], w.reverse.map star,
      fun g hg => ?_,
      by simpa only [List.length_map, List.length_reverse] using hwlen, prod_reverse_map_star w⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact hGstar a (hwG a (List.mem_reverse.mp ha))
  · intro U hU
    obtain ⟨V, W, hdetV, hdetW, hUcomm, _, _⟩ := su2_commutator_factor hU
    obtain ⟨v, hvG, hvlen, hverr⟩ := hnet₀ V hdetV
    obtain ⟨w, hwG, hwlen, hwerr⟩ := hnet₀ W hdetW
    have hu_mem : (commWord v w).prod ∈ G' := by
      refine ⟨?_, commWord v w, commWord_mem hGstar hvG hwG, ?_, rfl⟩
      · rw [commWord_prod]
        calc Matrix.det ((v.prod * w.prod * star v.prod * star w.prod : Gate 1) : M1)
            = Matrix.det ((v.prod * star v.prod : Gate 1) : M1) *
                Matrix.det ((w.prod * star w.prod : Gate 1) : M1) := by
              simp only [Submonoid.coe_mul, Matrix.det_mul, Unitary.coe_star,
                Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
              ring
          _ = 1 := by
              rw [Unitary.mul_star_self, Unitary.mul_star_self]
              simp
      · rw [commWord_length]
        omega
    have hunit_sub (X : Gate 1) : ‖(X : M1) - 1‖ ≤ 2 := by
      have h1 := norm_sub_le (X : M1) 1
      rw [CStarRing.norm_of_mem_unitary X.property,
        CStarRing.norm_of_mem_unitary (OneMemClass.one_mem _)] at h1
      linarith
    refine ⟨[(commWord v w).prod], by simpa using hu_mem, by simp, ?_⟩
    rw [List.prod_singleton, commWord_prod, hUcomm]
    linarith [norm_gate_comm_sub_le (hunit_sub V) (hunit_sub W) hverr hwerr]

/-- **Existential degree-`4` `SU(2)` Solovay–Kitaev word-length bound from density** (an
intermediate step toward #3350, after [Dawson & Nielsen][DawsonNielsen2006]): a noncomputable
`Prop`-valued single-qubit `SU(2)` word-length bound (no classical synthesis algorithm/runtime
bound, no multi-qubit `SU(2^n)` synthesis, and relaxed integer degree-`4` `Nat.clog` exponent
rather than `Real.log 5 / Real.log (3 / 2)`). Any inverse-closed single-qubit gate set
`G : Set (Gate 1)` whose finite words are dense in `SU(2)` admits a constant `C : ℕ` such that
every `U ∈ SU(2)` is approximated within `ε > 0` by a word over `G` of length at most
`C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4`. -/
theorem solovayKitaev_of_dense {G : Set (Gate 1)}
    (hGstar : ∀ g ∈ G, star g ∈ G)
    (hdense : ∀ U : Gate 1, Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 →
      ∀ ε : ℝ, 0 < ε → ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧
        ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - U‖ < ε) :
    ∃ C : ℕ, ∀ U : Gate 1, Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧
          ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - U‖ ≤ ε ∧
          w.length ≤ C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 := by
  obtain ⟨L₀, hnet₀⟩ := exists_baseNet_of_dense hdense (ε₀ := 1 / 4000) (by norm_num)
  obtain ⟨G', hG'det, hG'star, hG'word, hnet'⟩ := exists_su2_commutator_baseNet hGstar hnet₀
  obtain ⟨C', hC'⟩ :=
    solovayKitaev_clog_length hG'det hG'star (by norm_num) (by norm_num) hnet'
  have hexpand : ∀ w' : List (Gate 1), (∀ h ∈ w', h ∈ G') →
      ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ G) ∧ w.length ≤ 4 * L₀ * w'.length ∧ w.prod = w'.prod := by
    intro w' hw'
    induction w' with
    | nil => exact ⟨[], by simp, by simp, rfl⟩
    | cons h t ih =>
      obtain ⟨wh, hwhG, hwhlen, hwhprod⟩ := hG'word h (hw' h List.mem_cons_self)
      obtain ⟨wt, hwtG, hwtlen, hwtprod⟩ := ih fun x hx => hw' x (List.mem_cons_of_mem h hx)
      exact ⟨wh ++ wt, fun g hg => (List.mem_append.mp hg).elim (hwhG g) (hwtG g),
        by
          simp only [List.length_append, List.length_cons]
          nlinarith,
        by rw [List.prod_append, List.prod_cons, hwhprod, hwtprod]⟩
  refine ⟨4 * L₀ * C', fun U hU ε hε => ?_⟩
  obtain ⟨w', hw'G', hw'err, hw'len⟩ := hC' U hU ε hε
  obtain ⟨w, hwG, hwlen, hwprod⟩ := hexpand w' hw'G'
  exact ⟨w, hwG, hwprod ▸ hw'err,
    (hwlen.trans (Nat.mul_le_mul_left _ hw'len)).trans_eq (by ring)⟩

/-! ### 4. Existential Clifford+T word-length bounds and single-qubit circuit placement -/

/-- **Existential degree-`4` `SU(2)` word-length bound over `cliffordTSU2`** (an intermediate step
toward #3350, after [Dawson & Nielsen][DawsonNielsen2006]): a noncomputable `Prop`-valued
single-qubit `SU(2)` word-length bound (no classical synthesis algorithm/runtime bound, no
multi-qubit `SU(2^n)` synthesis, and relaxed degree-`4` `Nat.clog` exponent rather than
`Real.log 5 / Real.log (3 / 2)`). There exists a universal constant `C : ℕ` such that every
`U ∈ SU(2)` (in particular `rotZ θ` and `rotY θ`) is approximated with no global phase within
`ε > 0` by a word over `cliffordTSU2` of length at most `C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4`. -/
theorem solovayKitaev_cliffordTSU2 :
    ∃ C : ℕ, ∀ U : Gate 1, Matrix.det (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 →
      ∀ ε : ℝ, 0 < ε →
        ∃ w : List (Gate 1), (∀ g ∈ w, g ∈ cliffordTSU2) ∧
          ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - U‖ ≤ ε ∧
          w.length ≤ C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 :=
  solovayKitaev_of_dense star_mem_cliffordTSU2
    fun _ hU _ hε => cliffordTSU2_dense hU hε

private lemma phaseT_pow_eight : Gate.phaseT ^ 8 = 1 := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, phaseT_eq_globalPhase_rotZ, smul_pow, ← SubmonoidClass.coe_pow,
    rotZ_eq_rotAxis, rotAxis_pow_nat]
  have hexp : Complex.exp (Complex.I * (Real.pi / 8)) ^ 8 = -1 := by
    rw [← Complex.exp_natCast_mul, Nat.cast_ofNat,
      show (8 : ℂ) * (Complex.I * ((Real.pi : ℂ) / 8)) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hrot : (rotAxis ![0, 0, 1] (by norm_num) (((8 : ℕ) : ℝ) * (Real.pi / 4)) : M1) =
      (-1 : ℂ) • 1 := by
    rw [rotAxis_coe, Nat.cast_ofNat, show (8 : ℝ) * (Real.pi / 4) / 2 = Real.pi by ring,
      Real.cos_pi, Real.sin_pi]
    simp
  rw [hexp, hrot]
  simp

private lemma star_phaseT_eq_pow_seven :
    star Gate.phaseT = (List.replicate 7 Gate.phaseT).prod := by
  rw [List.prod_replicate, ← mul_one (star Gate.phaseT), ← phaseT_pow_eight,
    show (8 : ℕ) = 1 + 7 by rfl, pow_add, pow_one, ← mul_assoc, Unitary.star_mul_self, one_mul]

private lemma exists_cliffordTGates_gen (g : Gate 1) (hg : g ∈ cliffordTSU2) :
    ∃ (w : List (Gate 1)) (φ : ℝ),
      (∀ x ∈ w, x ∈ ({Gate.hadamard, Gate.phaseT} : Set (Gate 1))) ∧ w.length ≤ 7 ∧
      ((w.prod : Gate 1) : M1) = Complex.exp (Complex.I * (φ : ℂ)) • (g : M1) := by
  rcases hg with rfl | rfl | rfl | rfl
  · refine ⟨[Gate.hadamard], Real.pi / 2, by simp, by simp, ?_⟩
    rw [List.prod_singleton, hadamardSU2_eq_smul_hadamard, smul_smul, Complex.ofReal_div,
      Complex.ofReal_ofNat, mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
    simp
  · refine ⟨[Gate.hadamard], -(Real.pi / 2), by simp, by simp, ?_⟩
    rw [List.prod_singleton, Unitary.coe_star, hadamardSU2_eq_smul_hadamard, star_smul,
      Complex.star_def, map_neg, Complex.conj_I, neg_neg, ← Unitary.coe_star, star_hadamard,
      smul_smul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, mul_neg,
      mul_comm Complex.I, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  · refine ⟨[Gate.phaseT], Real.pi / 8, by simp, by simp, ?_⟩
    simpa only [List.prod_singleton, phaseTSU2, Complex.ofReal_div, Complex.ofReal_ofNat] using
      phaseT_eq_globalPhase_rotZ
  · refine ⟨List.replicate 7 Gate.phaseT, -(Real.pi / 8),
      fun x hx => by simp [(List.mem_replicate.mp hx).2], by simp, ?_⟩
    rw [← star_phaseT_eq_pow_seven, Unitary.coe_star, Unitary.coe_star,
      phaseT_eq_globalPhase_rotZ, star_smul, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    congr 2
    push_cast
    ring

private lemma exists_cliffordTGates_word_of_cliffordTSU2 {w : List (Gate 1)}
    (hw : ∀ g ∈ w, g ∈ cliffordTSU2) :
    ∃ (w' : List (Gate 1)) (φ : ℝ),
      (∀ g ∈ w', g ∈ ({Gate.hadamard, Gate.phaseT} : Set (Gate 1))) ∧
        w'.length ≤ 7 * w.length ∧
        ((w'.prod : Gate 1) : M1) =
          Complex.exp (Complex.I * (φ : ℂ)) • ((w.prod : Gate 1) : M1) := by
  induction w with
  | nil => exact ⟨[], 0, by simp, by simp, by simp⟩
  | cons g t ih =>
    obtain ⟨wg, φ₁, hwg, hwglen, hwgeq⟩ := exists_cliffordTGates_gen g (hw g List.mem_cons_self)
    obtain ⟨t', φ₂, ht', htlen, ht'eq⟩ := ih fun x hx => hw x (List.mem_cons_of_mem g hx)
    refine ⟨wg ++ t', φ₁ + φ₂, fun x hx => (List.mem_append.mp hx).elim (hwg x) (ht' x), ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      omega
    · rw [List.prod_append, List.prod_cons, Submonoid.coe_mul, Submonoid.coe_mul, hwgeq, ht'eq,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring

/-- **Existential degree-`4` single-qubit `U(2)` word-length bound over `{H, T}`** (an intermediate
step toward #3350, after [Dawson & Nielsen][DawsonNielsen2006] and
[Nielsen & Chuang][NielsenChuang2010]): a noncomputable `Prop`-valued existence bound for
single-qubit `U(2)` gates up to global phase (no classical synthesis algorithm/runtime bound, no
multi-qubit `SU(2^n)` synthesis, and relaxed degree-`4` `Nat.clog` exponent rather than
`Real.log 5 / Real.log (3 / 2)`). There exists a universal constant `C : ℕ` such that every
single-qubit gate `U : Gate 1` is approximated up to global phase within `ε > 0` by a word over
`{Gate.hadamard, Gate.phaseT}` of length at most `C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4`. -/
theorem solovayKitaev_cliffordT :
    ∃ C : ℕ, ∀ (U : Gate 1) (ε : ℝ), 0 < ε →
      ∃ (w : List (Gate 1)) (φ : ℝ),
        (∀ g ∈ w, g ∈ ({Gate.hadamard, Gate.phaseT} : Set (Gate 1))) ∧
        w.length ≤ C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 ∧
        ‖((w.prod : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := solovayKitaev_cliffordTSU2
  refine ⟨7 * C, fun U ε hε => ?_⟩
  obtain ⟨φ₀, V, hdetV, hUV⟩ := su2_factor_globalPhase U
  obtain ⟨w₀, hw₀G, hw₀err, hw₀len⟩ := hC V hdetV ε hε
  obtain ⟨w, φ₁, hwG, hwlen, hweq⟩ := exists_cliffordTGates_word_of_cliffordTSU2 hw₀G
  refine ⟨w, φ₁ - φ₀, hwG, (hwlen.trans (Nat.mul_le_mul_left 7 hw₀len)).trans_eq (by ring), ?_⟩
  have hphase_eq :
      Complex.exp (Complex.I * ((φ₁ - φ₀ : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ₀ : ℂ)) =
        Complex.exp (Complex.I * (φ₁ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hweq, hUV, smul_smul, hphase_eq, ← smul_sub, norm_smul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hw₀err

/-- **Existential degree-`4` single-qubit `{H, T}` compilation inside an `n`-qubit circuit** (an
intermediate step toward #3350, after [Dawson & Nielsen][DawsonNielsen2006]): a noncomputable
`Prop`-valued word-length bound lifting `solovayKitaev_cliffordT` onto a single wire `q : Fin n`
via `Cslib.Quantum.singleWireEmb` (no classical synthesis algorithm/runtime bound, no general
multi-qubit `SU(2^n)` synthesis, and relaxed degree-`4` `Nat.clog` exponent rather than
`Real.log 5 / Real.log (3 / 2)`). There exists a universal constant `C : ℕ` such that for every
register width `n`, wire `q : Fin n`, single-qubit gate `U : Gate 1`, and accuracy `ε > 0`, there
exist a circuit `C_n : Circuit n` over `{H, T}` of length at most
`C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4` and a global phase `φ : ℝ` approximating
`place (singleWireEmb q) U` within `ε` in `n`-qubit `ℓ²` operator norm. -/
theorem solovayKitaev_compile_singleQubit :
    ∃ C : ℕ, ∀ {n : ℕ} (q : Fin n) (U : Gate 1) (ε : ℝ), 0 < ε →
      ∃ (C_n : Circuit n) (φ : ℝ),
        C_n.IsOver {⟨1, Gate.hadamard⟩, ⟨1, Gate.phaseT⟩} ∧
        C_n.length ≤ C * (Nat.clog 2 ⌈1 / ε⌉₊ + 1) ^ 4 ∧
        ‖((Circuit.matrix C_n : Gate n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
          Complex.exp (Complex.I * (φ : ℂ)) •
            (place (singleWireEmb q) U :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := solovayKitaev_cliffordT
  refine ⟨C, fun {n} q U ε hε => ?_⟩
  obtain ⟨w, φ, hwG, hwlen, hwerr⟩ := hC U ε hε
  let mkPlaced : Gate 1 → PlacedGate n := fun g => ⟨1, g, singleWireEmb q⟩
  have hmat : ∀ l : List (Gate 1),
      Circuit.matrix (l.reverse.map mkPlaced) = place (singleWireEmb q) l.prod := fun l => by
    induction l with
    | nil => simp [map_one]
    | cons g t ih =>
      rw [List.reverse_cons, List.map_append, List.map_singleton, Circuit.matrix_append,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ih, List.prod_cons, map_mul]
      rfl
  refine ⟨w.reverse.map mkPlaced, φ, fun pg hpg => ?_, by simpa using hwlen, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpg
    rcases hwG g (List.mem_reverse.mp hg) with rfl | rfl <;> simp [mkPlaced]
  · rw [hmat w]
    exact (norm_place_sub_smul_le (singleWireEmb q) w.prod U
      (Complex.exp (Complex.I * (φ : ℂ)))).trans hwerr

end Cslib.Quantum.Synthesis
