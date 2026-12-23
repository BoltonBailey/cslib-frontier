/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Computability.Circuit.Quantum.Synthesis.EulerSU2
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
import CslibFrontier.Foundations.LinearAlgebra.PlaneRotation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core two-reflection real-rotation circuits over Hadamard and Toffoli gates

This module defines the ideal multi-controlled real rotation `Cslib.Quantum.Synthesis.ctrlRotY` and
the computable, round-indexed circuit generator `Cslib.Quantum.Synthesis.ctrlRealRotCodes` over the
native finite gate set `Cslib.Quantum.GateCode` (`{H, NOT, CNOT, Toffoli}`), following the
Grover-reflection plane-rotation route of [Shi][Shi2003], §4.2 (see also [Grover][Grover1996]).
Computable dyadic round-count selection and `ε`-accuracy corollaries live in
`CslibFrontier.Computability.Circuit.Quantum.Synthesis.RealRotation`.

## Construction

For target `q < base`, controls `ctrls` below `base` avoiding `q`, and precision
`k : ℕ`, the ancilla block `[base, base + realRotAncillas ctrls.length k)` holds `2 * k` Grover
ancillas `[base, base + 2 * k)` and `2 * k + ctrls.length + 2` zeroed scratch ancillas starting at
`s = base + 2 * k` for `Cslib.Quantum.GateCode.zeroTestCodes` and
`Cslib.Quantum.GateCode.phaseOracleCodes`.

1. **Grover rotation:** For `k ≥ 1` and `γ = Real.arcsin (1 / 2 ^ k)`,
   `Cslib.Quantum.hadamardCodes` maps `|0^{2k}⟩` to `sin γ |0^{2k}⟩ + cos γ |e⟩`. By
   `Cslib.LinearAlgebra.iterate_reflection_comp_reflection`, `r` rounds of `R_s R_0` send
   `|0^{2k}⟩` to `(-1) ^ r (cos (2 r γ) |0^{2k}⟩ - sin (2 r γ) |e⟩)`.
2. **State preparation `W`:** Run `r` Grover rounds, flip `q` iff the Grover block is nonzero, run
   the inverse of `rStar` `q`-controlled Grover rounds (controlling only the inner zero
   reflections), and apply `Z` on `q` when `rStar` is odd to cancel `(-1) ^ rStar`. This prepares
   `(-1) ^ r (cos (2 r γ) |0⟩ + sin (2 r γ) |1⟩)` with clean ancillas up to `|2 * rStar * γ - π/2|`.
3. **Two-reflection controlled rotation (`ctrlRealRotCodes`):** With `R` reflecting about
   `|0⟩|0^{2k}⟩` conditioned on all wires of `ctrls` reading `1`, `R ++ W.reverse ++ R ++ W` is the
   exact identity on inactive control branches (and at `r = 0`), and approximates
   `rotY (2 * (4 * r * γ))` with zero global phase on the active branch for any `ctrls : List ℕ`
   (covering single-qubit `[]`, 1-controlled `[c]`, and 2-controlled `[c₁, c₂]`).

## Scope

This module covers the explicit-round-count circuit family, its exact inactive and `r = 0`
identities, its `ℓ²` error bound, and its unary-parameter polynomial-time uniformity. It produces
`O((k + 1) * (r + rStar + 1) + |ctrls|)`-gate circuits with `4 * k + |ctrls| + 2` clean ancillas
(not ancilla-free `polylog(1 / ε)` synthesis).

## Main definitions

* `Cslib.Quantum.Synthesis.ctrlRotY`: ideal multi-controlled `rotY θ` linear map on `Qubits W`.
* `Cslib.Quantum.Synthesis.realRotAncillas`: exact clean ancilla count `4 * k + numCtrls + 2`.
* `Cslib.Quantum.Synthesis.ctrlRealRotCodes`: computable gate codes with explicit `(r, rStar)`.

## Main results

* `Cslib.Quantum.Synthesis.ctrlRotY_apply`, `Cslib.Quantum.Synthesis.ctrlRotY_nil`,
  `Cslib.Quantum.Synthesis.ctrlRotY_singleton`, `Cslib.Quantum.Synthesis.norm_ctrlRotY`: pointwise
  formula, single-qubit and `Gate.controlled` bridges, and norm preservation.
* `Cslib.Quantum.Synthesis.length_ctrlRealRotCodes_le`,
  `Cslib.Quantum.Synthesis.wellFormed_ctrlRealRotCodes`,
  `Cslib.Quantum.Synthesis.mem_qubits_ctrlRealRotCodes`: gate count
  `≤ 44 * (k + 1) * (r + rStar + 1) + 12 * ctrls.length`, well-formedness, and wire footprint.
* `Cslib.Quantum.Synthesis.eval_ctrlRealRotCodes_eq_self_of_inactive`,
  `Cslib.Quantum.Synthesis.eval_ctrlRealRotCodes_zero`,
  `Cslib.Quantum.Synthesis.norm_eval_ctrlRealRotCodes_sub_le`: exact inactive and `r = 0`
  identities, and explicit `ℓ²` error bound for all `k : ℕ`.
* `Cslib.Quantum.Synthesis.computableInPolyTime_ctrlRealRotCodes`: native multi-tape Turing machine
  polynomial-time uniformity certificate (registered with `@[fun_prop]`).

## References

* [Y. Shi, *Both Toffoli and Controlled-NOT need little help to do universal quantum
  computation*][Shi2003], §4.2 (arXiv:quant-ph/0205115v2)
* [L. K. Grover, *A fast quantum mechanical algorithm for database search*][Grover1996]
-/

namespace Cslib.Quantum.Synthesis

open Finset Matrix GateCode Turing.MultiTapeTM

public section

variable {W : ℕ}

/-! ### 1. Ideal multi-controlled `R_y` operator -/

/-- Ideal multi-controlled `R_y(θ)` action on `Qubits W`: applies `rotY θ` to qubit `q` on the
branch where every wire in `ctrls` reads `true`, and acts as the identity elsewhere. -/
@[expose] noncomputable def ctrlRotY (ctrls : List ℕ) (q : Fin W) (θ : ℝ) :
    Qubits W →ₗ[ℂ] Qubits W :=
  projOutcomes (fun y => ctrls.all (readBit y) = false) +
    (unitaryEquiv (place (wire1 q) (rotY θ))).toLinearMap.comp
      (projOutcomes (fun y => ctrls.all (readBit y) = true))

private theorem sum_eq_update_pair (q : Fin W) (y : Fin W → Bool) (f : (Fin W → Bool) → ℂ)
    (hf : ∀ x, (∃ j ≠ q, y j ≠ x j) → f x = 0) :
    ∑ x, f x = f (Function.update y q false) + f (Function.update y q true) := by
  have hne : Function.update y q false ≠ Function.update y q true := fun h => by
    simpa using congrFun h q
  rw [← Finset.sum_subset (s₁ := {Function.update y q false, Function.update y q true})
    (subset_univ _), Finset.sum_pair hne]
  intro x _ hx
  refine hf x (by_contra fun hall => hx ?_)
  push Not at hall
  have heq : x = Function.update y q (x q) := funext fun j => by
    by_cases hj : j = q
    · simp [hj]
    · rw [Function.update_of_ne hj, hall j hj]
  rw [heq]
  cases x q <;> simp

private theorem eval_place_rotY_apply (q : Fin W) (θ : ℝ) (ψ : Qubits W) (y : Fin W → Bool) :
    (unitaryEquiv (place (wire1 q) (rotY θ)) ψ).ofLp y =
      if y q then
        (Real.sin (θ / 2) : ℂ) * ψ.ofLp (Function.update y q false) +
          (Real.cos (θ / 2) : ℂ) * ψ.ofLp (Function.update y q true)
      else
        (Real.cos (θ / 2) : ℂ) * ψ.ofLp (Function.update y q false) -
          (Real.sin (θ / 2) : ℂ) * ψ.ofLp (Function.update y q true) := by
  rw [unitaryEquiv_apply, mulVec, dotProduct, sum_eq_update_pair q y]
  · have hag (b : Bool) : ∀ j, (¬∃ i, wire1 q i = j) → y j = Function.update y q b j :=
      fun j hj => (Function.update_of_ne (fun h : j = q => hj ⟨0, by simp [h]⟩) b y).symm
    rw [place_apply, place_apply, ite_eq_left (hag false), ite_eq_left (hag true)]
    simp only [rotY_apply, Function.comp_apply, wire1_apply, Function.update_self]
    by_cases hyq : y q = true
    · simp [hyq]
    · simp [Bool.eq_false_iff.mpr hyq, sub_eq_add_neg]
  · rintro x ⟨j, hjq, hne⟩
    rw [place_apply, ite_eq_right (fun h => hne (h j (by simp [Ne.symm hjq]))), zero_mul]

private theorem all_readBit_update_of_notMem {ctrls : List ℕ} {q : Fin W} (hq : q.val ∉ ctrls)
    (y : Fin W → Bool) (b : Bool) :
    ctrls.all (readBit (Function.update y q b)) = ctrls.all (readBit y) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun c hc => by
    rw [readBit_update, ite_eq_right (fun h : c = q.val => hq (h ▸ hc))]

/-- Pointwise amplitude formula for `ctrlRotY` when the target wire is not among the controls. -/
theorem ctrlRotY_apply {ctrls : List ℕ} {q : Fin W} (hq : q.val ∉ ctrls)
    (θ : ℝ) (ψ : Qubits W) (y : Fin W → Bool) :
    (ctrlRotY ctrls q θ ψ).ofLp y =
      if ctrls.all (readBit y) then
        if y q then
          (Real.sin (θ / 2) : ℂ) * ψ.ofLp (Function.update y q false) +
            (Real.cos (θ / 2) : ℂ) * ψ.ofLp (Function.update y q true)
        else
          (Real.cos (θ / 2) : ℂ) * ψ.ofLp (Function.update y q false) -
            (Real.sin (θ / 2) : ℂ) * ψ.ofLp (Function.update y q true)
      else ψ.ofLp y := by
  change (projOutcomes (fun z => ctrls.all (readBit z) = false) ψ).ofLp y +
    (unitaryEquiv (place (wire1 q) (rotY θ))
      (projOutcomes (fun z => ctrls.all (readBit z) = true) ψ)).ofLp y = _
  rw [eval_place_rotY_apply]
  simp only [projOutcomes_apply, all_readBit_update_of_notMem hq]
  cases ctrls.all (readBit y) <;> cases y q <;> simp

/-- With no controls, `ctrlRotY` is the placed single-qubit gate `rotY θ`. -/
@[simp] theorem ctrlRotY_nil (q : Fin W) (θ : ℝ) (ψ : Qubits W) :
    ctrlRotY [] q θ ψ = unitaryEquiv (place (wire1 q) (rotY θ)) ψ := by
  ext y
  rw [ctrlRotY_apply (by simp), eval_place_rotY_apply]
  simp

/-- With one control `c ≠ q`, `ctrlRotY` agrees with the placed two-qubit gate
`Gate.controlled (rotY θ)`. -/
theorem ctrlRotY_singleton {c q : Fin W} (hcq : c ≠ q) (θ : ℝ) (ψ : Qubits W) :
    ctrlRotY [c.val] q θ ψ = unitaryEquiv (place (wire2 c q hcq) (Gate.controlled (rotY θ))) ψ := by
  ext y
  rw [ctrlRotY_apply (by simp [Fin.val_ne_of_ne hcq.symm]), unitaryEquiv_apply, mulVec, dotProduct,
    sum_eq_update_pair q y]
  · have hag (b : Bool) : ∀ j, (¬∃ i, wire2 c q hcq i = j) → y j = Function.update y q b j :=
      fun j hj => (Function.update_of_ne (fun h : j = q => hj ⟨1, by rw [wire2_one, h]⟩) b y).symm
    rw [place_apply, place_apply, ite_eq_left (hag false), ite_eq_left (hag true)]
    have hw0 : wire2 c q hcq 0 = c := wire2_zero c q hcq
    have hw1 : wire2 c q hcq 1 = q := wire2_one c q hcq
    generalize wire2 c q hcq = w at hw0 hw1 ⊢
    simp only [List.all_cons, List.all_nil, Bool.and_true, readBit_fin, Gate.controlled_apply,
      Function.comp_apply, hw0, hw1, Function.update_of_ne hcq, Function.update_self, rotY_apply]
    cases hyc : y c <;> cases hyq : y q
    · have h0 : Function.update y q false = y := hyq ▸ Function.update_eq_self q y
      simp [h0]
    · have h1 : Function.update y q true = y := hyq ▸ Function.update_eq_self q y
      simp [h1]
    · simp [sub_eq_add_neg]
    · simp
  · rintro x ⟨j, hjq, hne⟩
    rw [place_apply]
    by_cases hjc : j = c
    · subst j
      by_cases hc : ∀ i, (¬∃ t, wire2 c q hcq t = i) → y i = x i
      · rw [ite_eq_left hc, Gate.controlled_apply, Function.comp_apply, Function.comp_apply,
          wire2_zero, ite_eq_right hne, zero_mul]
      · rw [ite_eq_right hc, zero_mul]
    · rw [ite_eq_right, zero_mul]
      intro hall
      refine hne (hall j ?_)
      rintro ⟨i, rfl⟩
      fin_cases i
      · exact hjc rfl
      · exact hjq rfl

/-- `ctrlRotY` preserves the `ℓ²` norm whenever the target wire is not among the controls. -/
theorem norm_ctrlRotY {ctrls : List ℕ} {q : Fin W} (hq : q.val ∉ ctrls)
    (θ : ℝ) (ψ : Qubits W) : ‖ctrlRotY ctrls q θ ψ‖ = ‖ψ‖ := by
  let p : (Fin W → Bool) → Prop := fun y => ctrls.all (readBit y) = true
  let u := projOutcomes (fun y => ¬p y) ψ
  let v := unitaryEquiv (place (wire1 q) (rotY θ)) (projOutcomes p ψ)
  have hfalse : projOutcomes (fun y => ctrls.all (readBit y) = false) ψ = u := by
    ext y
    simp only [u, p, projOutcomes_apply]
    cases ctrls.all (readBit y) <;> simp
  have hv_proj : projOutcomes p v = v := by
    ext y
    simp only [v, projOutcomes_apply, eval_place_rotY_apply, p, all_readBit_update_of_notMem hq]
    cases ctrls.all (readBit y) <;> cases y q <;> simp
  have horth : inner ℂ u v = 0 := by
    rw [← hv_proj]
    exact inner_projOutcomes_eq_zero (fun y => ¬p y) p (fun _ h => h.1 h.2) ψ v
  have hsq : ‖u + v‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero,
      (unitaryEquiv (place (wire1 q) (rotY θ))).norm_map, add_comm,
      norm_projOutcomes_sq_add_not p ψ]
  change ‖projOutcomes (fun y => ctrls.all (readBit y) = false) ψ + v‖ = ‖ψ‖
  rw [hfalse]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem ctrlRotY_pair_ket {ctrls : List ℕ} {q : Fin W} (hq : q.val ∉ ctrls)
    {x₀ : Fin W → Bool} (hx₀ : x₀ q = false) (α : ℝ) (c₀ c₁ : ℂ) :
    let x₁ := Function.update x₀ q true
    ctrlRotY ctrls q (2 * α) (c₀ • ket x₀ + c₁ • ket x₁) =
      if ctrls.all (readBit x₀) then
        (c₀ * (Real.cos α : ℂ) - c₁ * (Real.sin α : ℂ)) • ket x₀ +
          (c₀ * (Real.sin α : ℂ) + c₁ * (Real.cos α : ℂ)) • ket x₁
      else c₀ • ket x₀ + c₁ • ket x₁ := by
  intro x₁
  have hne : x₀ ≠ Function.update x₀ q true := fun h => by simpa [hx₀] using congrFun h q
  have hx0u : Function.update x₀ q false = x₀ := hx₀ ▸ Function.update_eq_self q x₀
  ext y
  rw [ctrlRotY_apply hq, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  by_cases h0 : y = x₀
  · subst h0
    cases ctrls.all (readBit y) <;> simp [x₁, hx₀, hx0u, hne, hne.symm, mul_comm]
  · by_cases h1 : y = x₁
    · subst h1
      rw [all_readBit_update_of_notMem hq x₀ true]
      cases ctrls.all (readBit x₀) <;> simp [x₁, hx0u, hne, hne.symm, mul_comm]
    · have hne_u (b d : Bool) : Function.update y q b ≠ Function.update x₀ q d := fun h => by
        have hyeq : y = Function.update x₀ q (y q) :=
          calc y = Function.update y q (y q) := (Function.update_eq_self q y).symm
            _ = Function.update (Function.update y q b) q (y q) := by rw [Function.update_idem]
            _ = Function.update x₀ q (y q) := by rw [h, Function.update_idem]
        cases hyq : y q
        · exact h0 (by rw [hyeq, hyq, hx0u])
        · exact h1 (by rw [hyeq, hyq])
      have hne0 (b : Bool) : Function.update y q b ≠ x₀ := hx0u ▸ hne_u b false
      cases ctrls.all (readBit y) <;> cases ctrls.all (readBit x₀) <;>
        cases y q <;> simp [x₁, h0, h1, hne0, hne_u]

/-! ### 2. Householder reflections and plane-rotation perturbation -/

private noncomputable def householder (w u : Qubits W) : Qubits W :=
  u - (2 * inner ℂ w u) • w

private theorem inner_ket_left (x : Fin W → Bool) (ψ : Qubits W) :
    inner ℂ (ket x) ψ = ψ.ofLp x := by
  simp [ket, EuclideanSpace.inner_single_left]

private theorem eq_of_ket_ne_zero {x y : Fin W → Bool} (h : (ket x).ofLp y ≠ 0) : y = x := by
  by_contra hne
  exact h (by simp [hne])

private theorem householder_self {w : Qubits W} (hw : ‖w‖ = 1) : householder w w = -w := by
  rw [householder, inner_self_eq_norm_sq_to_K, hw]
  norm_num
  module

private theorem householder_of_inner_eq_zero {w u : Qubits W} (h : inner ℂ w u = 0) :
    householder w u = u := by
  simp [householder, h]

private theorem householder_involutive {w : Qubits W} (hw : ‖w‖ = 1) (u : Qubits W) :
    householder w (householder w u) = u := by
  simp only [householder, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hw]
  norm_num
  module

private theorem householder_plane_left {a e : Qubits W} (ha : ‖a‖ = 1) (hae : inner ℂ a e = 0)
    (c₀ c₁ : ℂ) : householder a (c₀ • a + c₁ • e) = (-c₀) • a + c₁ • e := by
  simp only [householder, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, ha, hae,
    RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero]
  module

private theorem map_householder (U : Qubits W ≃ₗᵢ[ℂ] Qubits W) (w u : Qubits W) :
    U (householder w (U.symm u)) = householder (U w) u := by
  have hi : inner ℂ w (U.symm u) = inner ℂ (U w) u := by
    rw [← U.inner_map_map, U.apply_symm_apply]
  simp only [householder, map_sub, map_smul, U.apply_symm_apply, hi]

private theorem householder_neg_one_pow_smul (r : ℕ) (w u : Qubits W) :
    householder ((-1 : ℂ) ^ r • w) u = householder w u := by
  have hsq : starRingEnd ℂ ((-1 : ℂ) ^ r) * (-1 : ℂ) ^ r = 1 := by
    rw [map_pow, map_neg, map_one, ← mul_pow]
    norm_num
  simp only [householder, inner_smul_left, smul_smul]
  rw [show 2 * (starRingEnd ℂ ((-1 : ℂ) ^ r) * inner ℂ w u) * (-1 : ℂ) ^ r =
      2 * inner ℂ w u * (starRingEnd ℂ ((-1 : ℂ) ^ r) * (-1 : ℂ) ^ r) by ring, hsq, mul_one]

private theorem norm_householder_sub_le {w₁ w₂ : Qubits W} (h₁ : ‖w₁‖ = 1) (h₂ : ‖w₂‖ = 1)
    (u : Qubits W) : ‖householder w₁ u - householder w₂ u‖ ≤ 4 * ‖w₁ - w₂‖ * ‖u‖ := by
  have hdiff : householder w₁ u - householder w₂ u =
      (-2 : ℂ) • (inner ℂ (w₁ - w₂) u • w₁ + inner ℂ w₂ u • (w₁ - w₂)) := by
    simp only [householder, inner_sub_left]
    module
  rw [hdiff, norm_smul, show ‖(-2 : ℂ)‖ = 2 by norm_num]
  have ha : ‖inner ℂ (w₁ - w₂) u • w₁‖ ≤ ‖w₁ - w₂‖ * ‖u‖ := by
    rw [norm_smul, h₁, mul_one]
    exact norm_inner_le_norm _ _
  have hb : ‖inner ℂ w₂ u • (w₁ - w₂)‖ ≤ ‖w₁ - w₂‖ * ‖u‖ := by
    rw [norm_smul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans_eq
      (by rw [h₂, one_mul])
  linarith [norm_add_le (inner ℂ (w₁ - w₂) u • w₁) (inner ℂ w₂ u • (w₁ - w₂))]

private theorem norm_smul_add_smul_sq {a e : Qubits W} (ha : ‖a‖ = 1) (he : ‖e‖ = 1)
    (hae : inner ℂ a e = 0) (c₀ c₁ : ℂ) : ‖c₀ • a + c₁ • e‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 := by
  rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, hae, mul_zero, mul_zero, map_zero,
    mul_zero, add_zero, norm_smul, norm_smul, ha, he, mul_one, mul_one]

private theorem norm_rot_sub_le {a e : Qubits W} (ha : ‖a‖ = 1) (he : ‖e‖ = 1)
    (hae : inner ℂ a e = 0) (c₀ c₁ : ℂ) (β α : ℝ) :
    ‖((c₀ * (Real.cos β : ℂ) - c₁ * (Real.sin β : ℂ)) • a +
        (c₀ * (Real.sin β : ℂ) + c₁ * (Real.cos β : ℂ)) • e) -
      ((c₀ * (Real.cos α : ℂ) - c₁ * (Real.sin α : ℂ)) • a +
        (c₀ * (Real.sin α : ℂ) + c₁ * (Real.cos α : ℂ)) • e)‖ ≤
      |β - α| * ‖c₀ • a + c₁ • e‖ := by
  set dc : ℝ := Real.cos β - Real.cos α
  set ds : ℝ := Real.sin β - Real.sin α
  have hrew :
      ((c₀ * (Real.cos β : ℂ) - c₁ * (Real.sin β : ℂ)) • a +
        (c₀ * (Real.sin β : ℂ) + c₁ * (Real.cos β : ℂ)) • e) -
      ((c₀ * (Real.cos α : ℂ) - c₁ * (Real.sin α : ℂ)) • a +
        (c₀ * (Real.sin α : ℂ) + c₁ * (Real.cos α : ℂ)) • e) =
      (c₀ * (dc : ℂ) - c₁ * (ds : ℂ)) • a + (c₀ * (ds : ℂ) + c₁ * (dc : ℂ)) • e := by
    simp only [dc, ds, Complex.ofReal_sub]
    module
  have htrig : dc ^ 2 + ds ^ 2 ≤ (β - α) ^ 2 := by
    have hc := Real.cos_two_mul' ((β - α) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at hc
    have hsq : Real.sin ((β - α) / 2) ^ 2 ≤ ((β - α) / 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
    simp only [dc, ds]
    nlinarith [Real.cos_sq_add_sin_sq β, Real.cos_sq_add_sin_sq α,
      Real.cos_sq_add_sin_sq ((β - α) / 2), Real.cos_sub β α]
  have halg : ‖c₀ * (dc : ℂ) - c₁ * (ds : ℂ)‖ ^ 2 + ‖c₀ * (ds : ℂ) + c₁ * (dc : ℂ)‖ ^ 2 =
      (dc ^ 2 + ds ^ 2) * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [hrew, norm_smul_add_smul_sq ha he hae, halg, mul_pow, sq_abs,
    norm_smul_add_smul_sq ha he hae]
  exact mul_le_mul_of_nonneg_right htrig (by positivity)

private theorem householder_comp_plane {a e : Qubits W} (ha : ‖a‖ = 1) (he : ‖e‖ = 1)
    (hae : inner ℂ a e = 0) (φ : ℝ) (c₀ c₁ : ℂ) :
    householder ((Real.cos φ : ℂ) • a + (Real.sin φ : ℂ) • e)
        (householder a (c₀ • a + c₁ • e)) =
      (c₀ * (Real.cos (2 * φ) : ℂ) - c₁ * (Real.sin (2 * φ) : ℂ)) • a +
        (c₀ * (Real.sin (2 * φ) : ℂ) + c₁ * (Real.cos (2 * φ) : ℂ)) • e := by
  have hea : inner ℂ e a = 0 := by rw [← inner_conj_symm, hae, map_zero]
  have hcos2 : (Real.cos (2 * φ) : ℂ) = 2 * (Real.cos φ : ℂ) ^ 2 - 1 := by
    exact_mod_cast Real.cos_two_mul φ
  have hcos2' : 1 - 2 * (Real.sin φ : ℂ) ^ 2 = (Real.cos (2 * φ) : ℂ) := by
    exact_mod_cast (by linarith [Real.cos_two_mul φ, Real.cos_sq_add_sin_sq φ] :
      1 - 2 * Real.sin φ ^ 2 = Real.cos (2 * φ))
  have hsin2 : (Real.sin (2 * φ) : ℂ) = 2 * (Real.sin φ : ℂ) * (Real.cos φ : ℂ) := by
    exact_mod_cast Real.sin_two_mul φ
  rw [householder_plane_left ha hae, householder]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_self_eq_norm_sq_to_K, ha, he, hae, hea, Complex.conj_ofReal, RCLike.ofReal_one,
    one_pow, mul_one, mul_zero, add_zero, zero_add]
  have hca : -c₀ - 2 * ((Real.cos φ : ℂ) * -c₀ + (Real.sin φ : ℂ) * c₁) * (Real.cos φ : ℂ) =
      c₀ * (Real.cos (2 * φ) : ℂ) - c₁ * (Real.sin (2 * φ) : ℂ) := by
    rw [hcos2, hsin2]
    ring
  have hce : c₁ - 2 * ((Real.cos φ : ℂ) * -c₀ + (Real.sin φ : ℂ) * c₁) * (Real.sin φ : ℂ) =
      c₀ * (Real.sin (2 * φ) : ℂ) + c₁ * (Real.cos (2 * φ) : ℂ) := by
    rw [← hcos2', hsin2]
    ring
  rw [← hca, ← hce]
  module

/-! ### 3. Gate-code construction, well-formedness, wire footprint, and gate counts -/

/-- Exact number of contiguous clean ancilla qubits used by `ctrlRealRotCodes` with `numCtrls`
controls and precision parameter `k`: `2 * k` Grover ancillas followed by `2 * k + numCtrls + 2`
scratch ancillas. -/
@[expose] def realRotAncillas (numCtrls k : ℕ) : ℕ := 4 * k + numCtrls + 2

private def groverWires (base k : ℕ) : List ℕ := (List.range (2 * k)).map (base + ·)

private def ctrlReflectZeroCodes (pos zeros : List ℕ) (s : ℕ) : List GateCode :=
  phaseOracleCodes (flipCodes pos ++ zeroTestCodes (pos ++ zeros) s) s

private def groverStepCodes (pos : List ℕ) (base k : ℕ) : List GateCode :=
  let r0 := ctrlReflectZeroCodes pos (groverWires base k) (base + 2 * k)
  let h := hadamardCodes base (2 * k)
  r0 ++ (h.reverse ++ r0 ++ h)

private def groverCodes (pos : List ℕ) (base k r : ℕ) : List GateCode :=
  (List.replicate r (groverStepCodes pos base k)).flatten

private def flipIfNonzeroCodes (q base k : ℕ) : List GateCode :=
  let s := base + 2 * k
  let zt := zeroTestCodes (groverWires base k) s
  zt ++ [⟨false, q, [s]⟩] ++ zt.reverse ++ [⟨false, q, []⟩]

private def statePrepCodes (q base k r rStar : ℕ) : List GateCode :=
  groverCodes [] base k r ++ flipIfNonzeroCodes q base k ++
    (groverCodes [q] base k rStar).reverse ++ (if rStar % 2 == 1 then zCodes q else [])

/-- Computable `{H, NOT, CNOT, Toffoli}` gate-code circuit approximating a `ctrls`-controlled real
rotation `rotY (2 * (4 * r * arcsin (1 / 2 ^ k)))` on qubit `q`, using `realRotAncillas
ctrls.length k` clean ancillas starting at `base` and `rStar` uncomputation Grover rounds. -/
def ctrlRealRotCodes (ctrls : List ℕ) (q base k r rStar : ℕ) : List GateCode :=
  let rAll := ctrlReflectZeroCodes ctrls (q :: groverWires base k) (base + 2 * k)
  let prep := statePrepCodes q base k r rStar
  rAll ++ prep.reverse ++ rAll ++ prep

private theorem mem_groverWires {base k u : ℕ} :
    u ∈ groverWires base k ↔ base ≤ u ∧ u < base + 2 * k := by
  simp only [groverWires, List.mem_map, List.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ => by omega, fun ⟨h1, h2⟩ => ⟨u - base, by omega, by omega⟩⟩

private theorem nodup_groverWires (base k : ℕ) : (groverWires base k).Nodup :=
  List.nodup_range.map fun _ _ h => Nat.add_left_cancel h

private theorem length_groverWires (base k : ℕ) : (groverWires base k).length = 2 * k := by
  simp [groverWires]

private theorem lt_scratch_append_grover {pos : List ℕ} {base k : ℕ} (hpos : ∀ c ∈ pos, c < base) :
    ∀ c ∈ pos ++ groverWires base k, c < base + 2 * k := fun c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · exact lt_of_lt_of_le (hpos c hc) (Nat.le_add_right _ _)
  · exact (mem_groverWires.mp hc).2

private theorem not_mem_groverWires_of_lt {base k c : ℕ} (hc : c < base) :
    c ∉ groverWires base k := fun h => by
  have := (mem_groverWires.mp h).1
  omega

private theorem nodup_cons_groverWires {q base : ℕ} (k : ℕ) (hq : q < base) :
    (q :: groverWires base k).Nodup :=
  List.nodup_cons.mpr ⟨not_mem_groverWires_of_lt hq, nodup_groverWires base k⟩

private theorem not_mem_cons_groverWires {ctrls : List ℕ} {q base k : ℕ} (hq_mem : q ∉ ctrls)
    (hctrls : ∀ c ∈ ctrls, c < base) : ∀ c ∈ ctrls, c ∉ q :: groverWires base k :=
  fun c hc h => (List.mem_cons.mp h).elim (fun h => hq_mem (h ▸ hc))
    (not_mem_groverWires_of_lt (hctrls c hc))

private theorem length_zeroTestCodes (cs : List ℕ) (s : ℕ) :
    (zeroTestCodes cs s).length = 2 * cs.length + 1 := by
  have hand : ∀ (l : List ℕ) (w : ℕ), (andCodes l w).length = l.length + 1 := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons _ l ih =>
      intro w
      simp [andCodes, ih]
  simp only [zeroTestCodes, List.length_append, length_flipCodes, hand]
  omega

private theorem length_ctrlReflectZeroCodes (pos zeros : List ℕ) (s : ℕ) :
    (ctrlReflectZeroCodes pos zeros s).length = 6 * pos.length + 4 * zeros.length + 5 := by
  simp only [ctrlReflectZeroCodes, phaseOracleCodes, zCodes, List.length_append,
    List.length_reverse, length_flipCodes, length_zeroTestCodes, List.length_cons, List.length_nil]
  omega

/-- Explicit gate-count bound for `ctrlRealRotCodes`. -/
theorem length_ctrlRealRotCodes_le (ctrls : List ℕ) (q base k r rStar : ℕ) :
    (ctrlRealRotCodes ctrls q base k r rStar).length ≤
      44 * (k + 1) * (r + rStar + 1) + 12 * ctrls.length := by
  have hgr (pos : List ℕ) (n : ℕ) :
      (groverCodes pos base k n).length = n * (20 * k + 12 * pos.length + 10) := by
    have hs : (groverStepCodes pos base k).length = 20 * k + 12 * pos.length + 10 := by
      simp only [groverStepCodes, hadamardCodes, List.length_append, List.length_reverse,
        length_ctrlReflectZeroCodes, length_groverWires, List.length_map, List.length_range]
      omega
    simp [groverCodes, List.length_flatten, List.map_replicate, List.sum_replicate, hs]
  have hsign : (if rStar % 2 == 1 then zCodes q else []).length ≤ 3 := by
    split_ifs <;> simp [zCodes]
  have hprep : (statePrepCodes q base k r rStar).length ≤
      r * (20 * k + 10) + rStar * (20 * k + 22) + 8 * k + 7 := by
    simp only [statePrepCodes, flipIfNonzeroCodes, List.length_append, List.length_reverse, hgr,
      length_zeroTestCodes, length_groverWires, List.length_nil, List.length_singleton, mul_zero,
      mul_one, add_zero]
    nlinarith
  have hrAll : (ctrlReflectZeroCodes ctrls (q :: groverWires base k) (base + 2 * k)).length =
      6 * ctrls.length + 8 * k + 9 := by
    simp only [length_ctrlReflectZeroCodes, List.length_cons, length_groverWires]
    omega
  have htot : (ctrlRealRotCodes ctrls q base k r rStar).length =
      2 * (ctrlReflectZeroCodes ctrls (q :: groverWires base k) (base + 2 * k)).length +
        2 * (statePrepCodes q base k r rStar).length := by
    simp only [ctrlRealRotCodes, List.length_append, List.length_reverse]
    omega
  nlinarith

private theorem isClassical_ctrlReflectInner {pos zeros : List ℕ} {s : ℕ}
    (hlt : ∀ c ∈ pos ++ zeros, c < s) (hs : s + (pos.length + zeros.length) < W) :
    IsClassical W (flipCodes pos ++ zeroTestCodes (pos ++ zeros) s) :=
  IsClassical.append.mpr
    ⟨isClassical_flipCodes fun c hc => lt_trans (hlt c (List.mem_append_left _ hc)) (by omega),
      isClassical_zeroTestCodes hlt (by simpa [List.length_append] using hs)⟩

private theorem wellFormed_ctrlReflectZeroCodes {pos zeros : List ℕ} {s : ℕ}
    (hlt : ∀ c ∈ pos ++ zeros, c < s) (hs : s + (pos.length + zeros.length) < W) :
    ∀ g ∈ ctrlReflectZeroCodes pos zeros s, g.WellFormed W := by
  have hcl := isClassical_ctrlReflectInner hlt hs
  intro g hg
  simp only [ctrlReflectZeroCodes, phaseOracleCodes, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact (hcl g (List.mem_append.mpr hg)).2
  · exact wellFormed_zCodes (by omega) g hg
  · exact (hcl g (List.mem_append.mpr hg)).2

private theorem wellFormed_groverCodes {pos : List ℕ} {base k : ℕ} (r : ℕ)
    (hpos : ∀ c ∈ pos, c < base) (hW : base + 4 * k + pos.length < W) :
    ∀ g ∈ groverCodes pos base k r, g.WellFormed W := by
  have hs : base + 2 * k + (pos.length + (groverWires base k).length) < W := by
    rw [length_groverWires]
    omega
  have hr0 := wellFormed_ctrlReflectZeroCodes (lt_scratch_append_grover (k := k) hpos) hs
  have hh := wellFormed_hadamardCodes (W := W) (o := base) (p := 2 * k) (by omega)
  intro g hg
  obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp hg
  obtain rfl := List.eq_of_mem_replicate hl
  simp only [groverStepCodes, List.mem_append, List.mem_reverse] at hgl
  rcases hgl with hgl | (hgl | hgl) | hgl
  · exact hr0 g hgl
  · exact hh g hgl
  · exact hr0 g hgl
  · exact hh g hgl

private theorem isClassical_flipIfNonzeroCodes {q base k : ℕ}
    (hq : q < base) (hW : base + 4 * k < W) : IsClassical W (flipIfNonzeroCodes q base k) := by
  have hs : base + 2 * k + (groverWires base k).length < W := by
    rw [length_groverWires]
    omega
  have hzt := isClassical_zeroTestCodes (fun _ hc => (mem_groverWires.mp hc).2) hs
  refine IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hzt, ?_⟩,
    hzt.reverse⟩, ?_⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, wellFormed_cnot (by omega) (by omega) (by omega)⟩
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp, by simp, by simpa using (by omega : q < W)⟩

private theorem wellFormed_statePrepCodes {q base k : ℕ} (r rStar : ℕ)
    (hq : q < base) (hW : base + 4 * k + 1 < W) :
    ∀ g ∈ statePrepCodes q base k r rStar, g.WellFormed W := by
  intro g hg
  simp only [statePrepCodes, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact wellFormed_groverCodes (pos := []) r (by simp)
      (by simpa using (by omega : base + 4 * k < W)) g hg
  · exact (isClassical_flipIfNonzeroCodes hq (by omega) g hg).2
  · exact wellFormed_groverCodes (pos := [q]) rStar (by simpa using hq) hW g hg
  · split_ifs at hg
    · exact wellFormed_zCodes (by omega) g hg
    · cases hg

/-- Every gate emitted by `ctrlRealRotCodes` is a well-formed `{H, NOT, CNOT, Toffoli}` code on
`W` qubits whenever `q` and `ctrls` lie below `base` and the ancilla block fits in `W`. -/
theorem wellFormed_ctrlRealRotCodes {ctrls : List ℕ} {q base k : ℕ} (r rStar : ℕ)
    (hq : q < base) (hctrls : ∀ c ∈ ctrls, c < base)
    (hW : base + realRotAncillas ctrls.length k ≤ W) :
    ∀ g ∈ ctrlRealRotCodes ctrls q base k r rStar, g.WellFormed W := by
  simp only [realRotAncillas] at hW
  have hs : base + 2 * k + (ctrls.length + (q :: groverWires base k).length) < W := by
    simp only [List.length_cons, length_groverWires]
    omega
  have hlt : ∀ c ∈ ctrls ++ q :: groverWires base k, c < base + 2 * k := by
    simpa [List.append_assoc] using lt_scratch_append_grover (pos := ctrls ++ [q]) (k := k)
      (fun c hc => (List.mem_append.mp hc).elim (hctrls c) (fun h => List.mem_singleton.mp h ▸ hq))
  have hrAll := wellFormed_ctrlReflectZeroCodes hlt hs
  have hprep := wellFormed_statePrepCodes (W := W) (k := k) r rStar hq (by omega)
  intro g hg
  simp only [ctrlRealRotCodes, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact hrAll g hg
  · exact hprep g hg
  · exact hrAll g hg
  · exact hprep g hg

private theorem mem_qubits_zeroTestCodes {cs : List ℕ} {s : ℕ} {g : GateCode}
    (hg : g ∈ zeroTestCodes cs s) {u : ℕ} (hu : u ∈ g.qubits) :
    u ∈ cs ∨ (s ≤ u ∧ u ≤ s + cs.length) := by
  rcases List.mem_append.mp hg with h1 | h1
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h1
    exact Or.inl (List.mem_singleton.mp hu ▸ hc)
  · clear hg
    induction cs generalizing s with
    | nil =>
      obtain rfl := List.mem_singleton.mp h1
      have := List.mem_singleton.mp hu
      exact Or.inr (by simp [this])
    | cons c l ih =>
      rcases List.mem_append.mp h1 with hg | hg
      · rcases ih hg with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · simp only [List.length_cons]
          exact Or.inr (by omega)
      · obtain rfl := List.mem_singleton.mp hg
        simp only [qubits, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact Or.inr (by simp)
        · exact Or.inl List.mem_cons_self
        · exact Or.inr (by simp)

private theorem mem_qubits_zCodes {t : ℕ} {g : GateCode} (hg : g ∈ zCodes t) {u : ℕ}
    (hu : u ∈ g.qubits) : u = t := by
  simp only [zCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> exact List.mem_singleton.mp hu

private theorem mem_qubits_ctrlReflectZeroCodes {pos zeros : List ℕ} {s : ℕ} {g : GateCode}
    (hg : g ∈ ctrlReflectZeroCodes pos zeros s) {u : ℕ} (hu : u ∈ g.qubits) :
    u ∈ pos ∨ u ∈ zeros ∨ (s ≤ u ∧ u ≤ s + pos.length + zeros.length) := by
  have hinner (h : g ∈ flipCodes pos ∨ g ∈ zeroTestCodes (pos ++ zeros) s) :
      u ∈ pos ∨ u ∈ zeros ∨ (s ≤ u ∧ u ≤ s + pos.length + zeros.length) := by
    rcases h with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact Or.inl (List.mem_singleton.mp hu ▸ hc)
    · rcases mem_qubits_zeroTestCodes h hu with h | h
      · exact (List.mem_append.mp h).elim Or.inl (Or.inr ∘ Or.inl)
      · rw [List.length_append] at h
        exact Or.inr (Or.inr (by omega))
  simp only [ctrlReflectZeroCodes, phaseOracleCodes, List.mem_append, List.mem_reverse] at hg
  rcases hg with (hg | hg) | hg
  · exact hinner hg
  · have := mem_qubits_zCodes hg hu
    exact Or.inr (Or.inr (by omega))
  · exact hinner hg

private theorem mem_qubits_hadamardCodes {base p : ℕ} {g : GateCode}
    (hg : g ∈ hadamardCodes base p) {u : ℕ} (hu : u ∈ g.qubits) : base ≤ u ∧ u < base + p := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have := List.mem_range.mp hj
  have hu' : u = base + j := List.mem_singleton.mp hu
  omega

/-- Every wire touched by `ctrlRealRotCodes` is a control wire, the target wire `q`, or a wire in
the ancilla block `[base, base + realRotAncillas ctrls.length k)`. -/
theorem mem_qubits_ctrlRealRotCodes {ctrls : List ℕ} {q base k r rStar : ℕ} {g : GateCode}
    (hg : g ∈ ctrlRealRotCodes ctrls q base k r rStar) {u : ℕ} (hu : u ∈ g.qubits) :
    u ∈ ctrls ∨ u = q ∨ (base ≤ u ∧ u < base + realRotAncillas ctrls.length k) := by
  simp only [realRotAncillas]
  have hgr (pos : List ℕ) (n : ℕ) (h : g ∈ groverCodes pos base k n) :
      u ∈ pos ∨ (base ≤ u ∧ u ≤ base + 4 * k + pos.length) := by
    obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp h
    obtain rfl := List.eq_of_mem_replicate hl
    have hr0 (h' : g ∈ ctrlReflectZeroCodes pos (groverWires base k) (base + 2 * k)) :
        u ∈ pos ∨ (base ≤ u ∧ u ≤ base + 4 * k + pos.length) := by
      rcases mem_qubits_ctrlReflectZeroCodes h' hu with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨(mem_groverWires.mp h1).1, (mem_groverWires.mp h1).2.le.trans (by omega)⟩
      · rw [length_groverWires] at h1
        exact Or.inr (by omega)
    have hh (h' : g ∈ hadamardCodes base (2 * k)) : base ≤ u ∧ u ≤ base + 4 * k + pos.length :=
      ⟨(mem_qubits_hadamardCodes h' hu).1, (mem_qubits_hadamardCodes h' hu).2.le.trans (by omega)⟩
    simp only [groverStepCodes, List.mem_append, List.mem_reverse] at hgl
    rcases hgl with h' | (h' | h') | h'
    exacts [hr0 h', Or.inr (hh h'), hr0 h', Or.inr (hh h')]
  have hrAll (h : g ∈ ctrlReflectZeroCodes ctrls (q :: groverWires base k) (base + 2 * k)) :
      u ∈ ctrls ∨ u = q ∨ (base ≤ u ∧ u < base + (4 * k + ctrls.length + 2)) := by
    rcases mem_qubits_ctrlReflectZeroCodes h hu with h1 | h1 | h1
    · exact Or.inl h1
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨(mem_groverWires.mp h1).1,
          (mem_groverWires.mp h1).2.trans_le (by omega)⟩)
    · simp only [List.length_cons, length_groverWires] at h1
      exact Or.inr (Or.inr (by omega))
  have hprep (h : g ∈ statePrepCodes q base k r rStar) :
      u = q ∨ (base ≤ u ∧ u < base + (4 * k + ctrls.length + 2)) := by
    simp only [statePrepCodes, List.mem_append, List.mem_reverse] at h
    rcases h with ((h | h) | h) | h
    · rcases hgr [] r h with h1 | h1
      · cases h1
      · simp only [List.length_nil] at h1
        exact Or.inr (by omega)
    · have hzt (h' : g ∈ zeroTestCodes (groverWires base k) (base + 2 * k)) :
          base ≤ u ∧ u < base + (4 * k + ctrls.length + 2) := by
        rcases mem_qubits_zeroTestCodes h' hu with h1 | h1
        · exact ⟨(mem_groverWires.mp h1).1, (mem_groverWires.mp h1).2.trans_le (by omega)⟩
        · rw [length_groverWires] at h1
          omega
      simp only [flipIfNonzeroCodes, List.mem_append, List.mem_reverse, List.mem_singleton] at h
      rcases h with ((h | rfl) | h) | rfl
      · exact Or.inr (hzt h)
      · simp only [qubits, List.mem_cons, List.not_mem_nil, or_false] at hu
        omega
      · exact Or.inr (hzt h)
      · exact Or.inl (List.mem_singleton.mp hu)
    · rcases hgr [q] rStar h with h1 | h1
      · exact Or.inl (List.mem_singleton.mp h1)
      · simp only [List.length_singleton] at h1
        exact Or.inr (by omega)
    · split_ifs at h
      · exact Or.inl (mem_qubits_zCodes h hu)
      · cases h
  simp only [ctrlRealRotCodes, List.mem_append, List.mem_reverse] at hg
  rcases hg with ((h | h) | h) | h
  exacts [hrAll h, Or.inr (hprep h), hrAll h, Or.inr (hprep h)]

/-! ### 4. Support preservation and primitive gate-code semantics -/

private abbrev SupportedOn (p : (Fin W → Bool) → Prop) (ψ : Qubits W) : Prop :=
  ∀ y, ψ.ofLp y ≠ 0 → p y

private theorem supportedOn_ket {p : (Fin W → Bool) → Prop} {x : Fin W → Bool} (hx : p x) :
    SupportedOn p (ket x) := fun _ hy => eq_of_ket_ne_zero hy ▸ hx

private theorem supportedOn_projOutcomes (p : (Fin W → Bool) → Prop) [DecidablePred p]
    (ψ : Qubits W) : SupportedOn p (projOutcomes p ψ) := fun y hy => by
  simp only [projOutcomes_apply] at hy
  exact by_contra fun h => hy (ite_eq_right h)

private theorem supportedOn_add_smul {p : (Fin W → Bool) → Prop} {u v : Qubits W}
    (hu : SupportedOn p u) (hv : SupportedOn p v) (a b : ℂ) :
    SupportedOn p (a • u + b • v) := fun y hy => by
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy
  by_cases h : u.ofLp y = 0
  · rw [h, mul_zero, zero_add] at hy
    exact hv y (right_ne_zero_of_mul hy)
  · exact hu y h

private theorem eval_ofCodes_reverse_eq_symm {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed W) (ψ : Qubits W) :
    Circuit.eval (Circuit.ofCodes W gs.reverse) ψ =
      (Circuit.eval (Circuit.ofCodes W gs)).symm ψ := by
  apply (Circuit.eval (Circuit.ofCodes W gs)).injective
  rw [Circuit.eval_ofCodes_of_reverse hgs, LinearIsometryEquiv.apply_symm_apply]

private theorem supportedOn_reverse (p : (Fin W → Bool) → Prop) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed W)
    (hpres : ∀ ψ, SupportedOn p ψ → SupportedOn p (Circuit.eval (Circuit.ofCodes W gs) ψ))
    {ψ : Qubits W} (hψ : SupportedOn p ψ) :
    SupportedOn p (Circuit.eval (Circuit.ofCodes W gs.reverse) ψ) := by
  classical
  let U := Circuit.eval (Circuit.ofCodes W gs)
  let S : Submodule ℂ (Qubits W) := LinearMap.ker (projOutcomes (fun y => ¬p y))
  have hmem (φ : Qubits W) : φ ∈ S ↔ SupportedOn p φ := by
    simp only [S, LinearMap.mem_ker, PiLp.ext_iff, projOutcomes_apply, WithLp.ofLp_zero,
      Pi.zero_apply, ite_eq_right_iff, SupportedOn]
    exact ⟨fun h y hy => not_not.mp fun hp => hy (h y hp),
      fun h y hp => by_contra fun hy => hp (h y hy)⟩
  have hle : S.map U.toLinearEquiv.toLinearMap ≤ S := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact (hmem _).mpr (hpres φ ((hmem φ).mp hφ))
  have heq := Submodule.eq_of_le_of_finrank_eq hle (U.toLinearEquiv.finrank_map_eq S)
  obtain ⟨φ, hφ, hUφ⟩ : ψ ∈ S.map U.toLinearEquiv.toLinearMap := heq.symm ▸ (hmem ψ).mpr hψ
  rw [eval_ofCodes_reverse_eq_symm hgs, ← hUφ]
  change SupportedOn p (U.symm (U φ))
  rw [U.symm_apply_apply]
  exact (hmem φ).mp hφ

private theorem eval_ofCodes_replicate_flatten (gs : List GateCode) (r : ℕ) (ψ : Qubits W) :
    Circuit.eval (Circuit.ofCodes W (List.replicate r gs).flatten) ψ =
      (Circuit.eval (Circuit.ofCodes W gs))^[r] ψ := by
  induction r generalizing ψ with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, List.flatten_cons, Circuit.ofCodes_append, Circuit.eval_append,
      ih, Function.iterate_succ_apply]

private theorem supportedOn_hadamardCodes {base m : ℕ} (p : (Fin W → Bool) → Prop)
    (hp : ∀ y x : Fin W → Bool,
      (∀ j : Fin W, ¬(base ≤ j.val ∧ j.val < base + m) → y j = x j) → (p y ↔ p x))
    {ψ : Qubits W} (hψ : SupportedOn p ψ) :
    SupportedOn p (Circuit.eval (Circuit.ofCodes W (hadamardCodes base m)) ψ) := by
  classical
  have hproj : projOutcomes p ψ = ψ := PiLp.ext fun y => by
    simp only [projOutcomes_apply]
    split_ifs with hy
    · rfl
    · exact (not_not.mp fun h0 => hy (hψ y h0)).symm
  have hcomm := Circuit.eval_projOutcomes (C := Circuit.ofCodes W (hadamardCodes base m)) p
    (fun y x hne => hp y x fun j hj => not_not.mp fun hyx =>
      hne (Circuit.matrix_eq_zero_of_ne (Circuit.wires_ne_of_ofCodes fun _ _ _ hg hmem =>
        hj (mem_qubits_hadamardCodes hg hmem)) hyx)) ψ
  rw [hproj] at hcomm
  rw [hcomm]
  exact supportedOn_projOutcomes p _

private theorem supportedOn_hadamard_agreeOff {base k : ℕ} (x : Fin W → Bool) {ψ : Qubits W}
    (hψ : SupportedOn (fun y => ∀ j : Fin W, j.val ∉ groverWires base k → y j = x j) ψ) :
    SupportedOn (fun y => ∀ j : Fin W, j.val ∉ groverWires base k → y j = x j)
      (Circuit.eval (Circuit.ofCodes W (hadamardCodes base (2 * k))) ψ) :=
  supportedOn_hadamardCodes (fun y => ∀ j : Fin W, j.val ∉ groverWires base k → y j = x j)
    (fun _ _ h => forall_congr' fun j => imp_congr_right fun hj => by
      rw [h j (mt mem_groverWires.mpr hj)]) hψ

private theorem all_readBit_eq_of_agree {pos zeros : List ℕ} {y x : Fin W → Bool}
    (hposW : ∀ c ∈ pos, c < W) (hdisj : ∀ c ∈ pos, c ∉ zeros)
    (hag : ∀ j : Fin W, j.val ∉ zeros → y j = x j) :
    pos.all (readBit y) = pos.all (readBit x) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun c hc => ?_
  rw [readBit_of_lt y (hposW c hc), hag ⟨c, hposW c hc⟩ (hdisj c hc),
    ← readBit_of_lt x (hposW c hc)]

private theorem readBit_classicalRun_flipCodes_parity {S : List ℕ} (hvalid : ∀ j ∈ S, j < W)
    (x : Fin W → Bool) (c : ℕ) :
    readBit (classicalRun (flipCodes S) x) c = (readBit x c ^^ decide (S.count c % 2 = 1)) := by
  induction S generalizing x with
  | nil => simp [flipCodes]
  | cons a S ih =>
    rw [show flipCodes (a :: S) = ⟨false, a, []⟩ :: flipCodes S from rfl, classicalRun_cons,
      ih (fun j hj => hvalid j (List.mem_cons_of_mem a hj)), readBit_classicalStep,
      List.count_cons]
    by_cases hca : c = a
    · subst hca
      rcases Nat.mod_two_eq_zero_or_one (S.count c) with h | h <;>
        simp [hvalid c List.mem_cons_self, Nat.add_mod, h]
    · simp [hca, Ne.symm hca]

private theorem all_mem_or_readBit_eq {pos zeros : List ℕ} (x : Fin W → Bool)
    (hdisj : ∀ c ∈ pos, c ∉ zeros) :
    pos.all (fun c => decide (c ∈ zeros) || readBit x c) = pos.all (readBit x) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun c hc => by simp [hdisj c hc]

private theorem eval_ctrlReflectZeroCodes_apply {pos zeros : List ℕ} {s : ℕ}
    (hnd : zeros.Nodup) (hlt : ∀ c ∈ pos ++ zeros, c < s)
    (hs : s + (pos.length + zeros.length) < W) (ψ : Qubits W) (y : Fin W → Bool)
    (hy : ∀ i, s ≤ i → i ≤ s + (pos.length + zeros.length) → readBit y i = false) :
    (Circuit.eval (Circuit.ofCodes W (ctrlReflectZeroCodes pos zeros s)) ψ).ofLp y =
      (if pos.all (fun c => readBit y c ^^ decide (c ∈ zeros)) &&
          zeros.all (fun c => !readBit y c) then -1 else 1) * ψ.ofLp y := by
  have hltW : ∀ c ∈ pos ++ zeros, c < W := fun c hc => lt_trans (hlt c hc) (by omega)
  have hflip : ∀ c, readBit (classicalRun (flipCodes (pos ++ zeros))
      (classicalRun (flipCodes pos) y)) c = (readBit y c ^^ decide (c ∈ zeros)) := fun c => by
    rw [readBit_classicalRun_flipCodes_parity hltW, readBit_classicalRun_flipCodes_parity
      (fun c hc => hltW c (List.mem_append_left _ hc)), List.count_append, Bool.xor_assoc]
    congr 1
    by_cases hc : c ∈ zeros
    · rw [List.count_eq_one_of_mem hnd hc]
      rcases Nat.mod_two_eq_zero_or_one (pos.count c) with h | h <;> simp [Nat.add_mod, h, hc]
    · rw [List.count_eq_zero_of_not_mem hc]
      simp [hc]
  rw [ctrlReflectZeroCodes, Circuit.eval_ofCodes_phaseOracleCodes
    (isClassical_ctrlReflectInner hlt hs) (by omega), classicalRun_append, zeroTestCodes,
    classicalRun_append, readBit_classicalRun_andCodes hlt
      (by simpa [List.length_append] using hs) _ fun i h1 h2 => by
        rw [List.length_append] at h2
        rw [hflip, hy i h1 h2, Bool.false_xor, decide_eq_false_iff_not]
        exact fun hi => absurd (hlt i (List.mem_append_right _ hi)) (by omega)]
  have hz : zeros.all (fun c => readBit y c ^^ decide (c ∈ zeros)) =
      zeros.all (fun c => !readBit y c) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun c hc => by simp [hc]
  rw [show readBit (classicalRun (flipCodes (pos ++ zeros)) (classicalRun (flipCodes pos) y)) =
      fun c => readBit y c ^^ decide (c ∈ zeros) from funext hflip, List.all_append, hz]

private theorem supportedOn_ctrlReflectZeroCodes {p : (Fin W → Bool) → Prop}
    {pos zeros : List ℕ} {s : ℕ} (hlt : ∀ c ∈ pos ++ zeros, c < s)
    (hs : s + (pos.length + zeros.length) < W) {ψ : Qubits W} (hψ : SupportedOn p ψ) :
    SupportedOn p (Circuit.eval (Circuit.ofCodes W (ctrlReflectZeroCodes pos zeros s)) ψ) :=
  fun y hy => by
    rw [ctrlReflectZeroCodes,
      Circuit.eval_ofCodes_phaseOracleCodes (isClassical_ctrlReflectInner hlt hs) (by omega)] at hy
    exact hψ y (right_ne_zero_of_mul hy)

private theorem eval_ctrlReflectZeroCodes_on_fiber {pos zeros : List ℕ} {s : ℕ}
    (hnd : zeros.Nodup) (hlt : ∀ c ∈ pos ++ zeros, c < s)
    (hs : s + (pos.length + zeros.length) < W) {x : Fin W → Bool}
    (hzeros : ∀ z ∈ zeros, readBit x z = false)
    (hscr : ∀ i, s ≤ i → i ≤ s + (pos.length + zeros.length) → readBit x i = false)
    {ψ : Qubits W} (hψ : SupportedOn (fun y => ∀ j : Fin W, j.val ∉ zeros → y j = x j) ψ) :
    Circuit.eval (Circuit.ofCodes W (ctrlReflectZeroCodes pos zeros s)) ψ =
      if pos.all (fun c => decide (c ∈ zeros) || readBit x c) then householder (ket x) ψ
      else ψ := by
  ext y
  by_cases hy0 : ψ.ofLp y = 0
  · rw [ctrlReflectZeroCodes,
      Circuit.eval_ofCodes_phaseOracleCodes (isClassical_ctrlReflectInner hlt hs) (by omega),
      hy0, mul_zero]
    split_ifs
    · by_cases hyx : y = x
      · subst hyx
        simp [householder, inner_ket_left, hy0]
      · simp [householder, hy0, hyx]
    · exact hy0.symm
  · have hag := hψ y hy0
    have hy_scr : ∀ i, s ≤ i → i ≤ s + (pos.length + zeros.length) → readBit y i = false :=
      fun i h1 h2 => by
        have hnz : i ∉ zeros := fun hz => absurd (hlt i (List.mem_append_right _ hz)) (by omega)
        rw [readBit_of_lt y (by omega), hag ⟨i, by omega⟩ hnz, ← readBit_of_lt x (by omega)]
        exact hscr i h1 h2
    have hz_iff : zeros.all (fun c => !readBit y c) = true ↔ y = x := by
      rw [List.all_eq_true]
      refine ⟨fun hz => funext fun j => ?_, fun h c hc => by simp [h, hzeros c hc]⟩
      by_cases hj : j.val ∈ zeros
      · have hyj : y j = false := by simpa using hz j.val hj
        have hxj : x j = false := by simpa using hzeros j.val hj
        exact hyj.trans hxj.symm
      · exact hag j hj
    rw [eval_ctrlReflectZeroCodes_apply hnd hlt hs ψ y hy_scr]
    by_cases hyx : y = x
    · have hp : pos.all (fun c => readBit y c ^^ decide (c ∈ zeros)) =
          pos.all (fun c => decide (c ∈ zeros) || readBit x c) := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun c _ => ?_
        by_cases hc : c ∈ zeros <;> simp [hc, hyx, hzeros c]
      rw [hz_iff.mpr hyx, Bool.and_true, hp]
      split_ifs
      · simp only [householder, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, inner_ket_left, ket_apply, hyx, ↓reduceIte]
        ring
      · simp
    · rw [show zeros.all (fun c => !readBit y c) = false from
        Bool.eq_false_iff.mpr (mt hz_iff.mp hyx), Bool.and_false]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      split_ifs
      · simp [householder, ket_apply, hyx]
      · rfl

private theorem classicalRun_flipIfNonzeroCodes {q base k : ℕ} (hq : q < base)
    (hW : base + 4 * k < W) (x : Fin W → Bool)
    (hx : ∀ i, base + 2 * k ≤ i → i ≤ base + 4 * k → readBit x i = false) :
    classicalRun (flipIfNonzeroCodes q base k) x =
      Function.update x ⟨q, by omega⟩
        (x ⟨q, by omega⟩ ^^ !(groverWires base k).all (fun c => !readBit x c)) := by
  set s := base + 2 * k
  set zt := zeroTestCodes (groverWires base k) s
  have hqW : q < W := by omega
  have hs : s + (groverWires base k).length < W := by
    rw [length_groverWires]
    omega
  have hzt_cl : IsClassical W zt :=
    isClassical_zeroTestCodes (fun _ hc => (mem_groverWires.mp hc).2) hs
  have havoid : ∀ g ∈ zt, g.target ≠ q ∧ q ∉ g.controls := fun g hg => by
    have hnm : q ∉ g.qubits := fun hq' => (mem_qubits_zeroTestCodes hg hq').elim
      (fun h => absurd (mem_groverWires.mp h).1 (by omega)) (fun h => by omega)
    simp only [qubits, List.mem_cons, not_or] at hnm
    exact ⟨Ne.symm hnm.1, hnm.2⟩
  have hbit : readBit (classicalRun zt x) s = (groverWires base k).all (fun c => !readBit x c) :=
    readBit_classicalRun_zeroTestCodes (nodup_groverWires base k)
      (fun _ hc => (mem_groverWires.mp hc).2) hs x (fun i h1 h2 => hx i h1 (by
        simp only [length_groverWires] at h2
        omega))
  have hq_same : classicalRun zt x ⟨q, hqW⟩ = x ⟨q, hqW⟩ := by
    rw [← readBit_of_lt (classicalRun zt x) hqW, ← readBit_of_lt x hqW]
    exact readBit_classicalRun_of_forall_ne (fun g hg => (havoid g hg).1) x
  simp only [flipIfNonzeroCodes, classicalRun_append, classicalRun_cons, classicalRun_nil]
  change classicalStep ⟨false, q, []⟩
    (classicalRun zt.reverse (classicalStep ⟨false, q, [s]⟩ (classicalRun zt x))) = _
  rw [show classicalStep ⟨false, q, [s]⟩ (classicalRun zt x) =
      Function.update (classicalRun zt x) ⟨q, hqW⟩
        (x ⟨q, hqW⟩ ^^ (groverWires base k).all (fun c => !readBit x c)) by
      simp [classicalStep, hqW, hbit, hq_same],
    classicalRun_update_of_avoid (fun g hg => havoid g (List.mem_reverse.mp hg)),
    classicalRun_reverse_self hzt_cl]
  simp only [classicalStep, hqW, ↓reduceDIte, Function.update_self, List.all_nil,
    Function.update_idem]
  congr 1
  cases x ⟨q, hqW⟩ <;> cases (groverWires base k).all (fun c => !readBit x c) <;> rfl

private theorem eval_flipIfNonzeroCodes_ket_zero {q base k : ℕ} (hq : q < base)
    (hW : base + 4 * k < W) {x : Fin W → Bool}
    (hx : ∀ i, base ≤ i → i ≤ base + 4 * k → readBit x i = false) :
    Circuit.eval (Circuit.ofCodes W (flipIfNonzeroCodes q base k)) (ket x) = ket x := by
  rw [Circuit.eval_ofCodes_ket (isClassical_flipIfNonzeroCodes hq hW),
    classicalRun_flipIfNonzeroCodes hq hW x (fun i h1 h2 => hx i (by omega) h2)]
  have hall : (groverWires base k).all (fun c => !readBit x c) = true :=
    List.all_eq_true.mpr fun c hc => by
      have := mem_groverWires.mp hc
      simp [hx c this.1 (by omega)]
  simp [hall, Function.update_eq_self]

private def fiberKey (q base k : ℕ) (y : Fin W → Bool) : Fin W → Bool :=
  fun j => if j.val = q ∨ (base ≤ j.val ∧ j.val < base + 2 * k) then false else y j

private theorem fiberKey_update_q (q base k : ℕ) (hqW : q < W) (y : Fin W → Bool) (b : Bool) :
    fiberKey q base k (Function.update y ⟨q, hqW⟩ b) = fiberKey q base k y := funext fun j => by
  simp only [fiberKey]
  split_ifs with hj
  · rfl
  · exact Function.update_of_ne
      (fun h : j = ⟨q, hqW⟩ => (not_or.mp hj).1 (congrArg Fin.val h)) b y

private theorem fiberKey_eq_iff {q base k : ℕ} {y x₀ : Fin W → Bool}
    (hx₀ : fiberKey q base k x₀ = x₀) :
    fiberKey q base k y = x₀ ↔ ∀ j : Fin W, j.val ∉ q :: groverWires base k → y j = x₀ j := by
  refine ⟨fun h j hj => ?_, fun h => funext fun j => ?_⟩
  · simp only [List.mem_cons, mem_groverWires, not_or] at hj
    simpa [fiberKey, hj.1, hj.2] using congrFun h j
  · by_cases hj : j.val = q ∨ (base ≤ j.val ∧ j.val < base + 2 * k)
    · simpa [fiberKey, hj] using congrFun hx₀ j
    · simp only [fiberKey, hj, ↓reduceIte]
      exact h j (by simp [List.mem_cons, mem_groverWires, not_or.mp hj])

private theorem readBit_eq_of_fiberKey {q base k : ℕ} {y x₀ : Fin W → Bool}
    (hfk : fiberKey q base k y = x₀) {i : ℕ} (hiW : i < W) (hiq : i ≠ q)
    (hig : ¬(base ≤ i ∧ i < base + 2 * k)) : readBit x₀ i = readBit y i := by
  have h := congrFun hfk ⟨i, hiW⟩
  simp only [fiberKey, hiq, hig, or_self, ↓reduceIte] at h
  rw [readBit_of_lt x₀ hiW, readBit_of_lt y hiW, h]

private theorem readBit_zero_of_fiberKey_self {q base k L : ℕ} {x₀ : Fin W → Bool}
    (hq : q < base) (hW : base + realRotAncillas L k ≤ W) (hx₀ : fiberKey q base k x₀ = x₀)
    (hscr : ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas L k → readBit x₀ i = false) :
    x₀ ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩ = false ∧
      ∀ i, base ≤ i → i ≤ base + 4 * k + 1 → readBit x₀ i = false := by
  simp only [realRotAncillas] at hW hscr
  refine ⟨by simpa [fiberKey] using (congrFun hx₀ ⟨q, by omega⟩).symm, fun i h1 h2 => ?_⟩
  by_cases hg : i < base + 2 * k
  · rw [readBit_of_lt x₀ (by omega)]
    simpa [fiberKey, h1, hg] using (congrFun hx₀ ⟨i, by omega⟩).symm
  · exact hscr i (by omega) (by omega)

private theorem supportedOn_groverCodes {pos : List ℕ} {base k : ℕ} (r : ℕ)
    (p : (Fin W → Bool) → Prop) (hpos : ∀ c ∈ pos, c < base) (hW : base + 4 * k + pos.length < W)
    (hp : ∀ y x : Fin W → Bool,
      (∀ j : Fin W, ¬(base ≤ j.val ∧ j.val < base + 2 * k) → y j = x j) → (p y ↔ p x))
    {ψ : Qubits W} (hψ : SupportedOn p ψ) :
    SupportedOn p (Circuit.eval (Circuit.ofCodes W (groverCodes pos base k r)) ψ) := by
  have hlt := lt_scratch_append_grover (k := k) hpos
  have hs : base + 2 * k + (pos.length + (groverWires base k).length) < W := by
    rw [length_groverWires]
    omega
  have hstep : ∀ φ, SupportedOn p φ →
      SupportedOn p (Circuit.eval (Circuit.ofCodes W (groverStepCodes pos base k)) φ) :=
    fun φ hφ => by
    simp only [groverStepCodes, Circuit.ofCodes_append, Circuit.eval_append]
    exact supportedOn_hadamardCodes p hp (supportedOn_ctrlReflectZeroCodes hlt hs
      (supportedOn_reverse p (wellFormed_hadamardCodes (by omega))
        (fun _ => supportedOn_hadamardCodes p hp) (supportedOn_ctrlReflectZeroCodes hlt hs hφ)))
  rw [groverCodes, eval_ofCodes_replicate_flatten]
  induction r generalizing ψ with
  | zero => exact hψ
  | succ r ih => simpa only [Function.iterate_succ_apply] using ih (hstep ψ hψ)

private theorem supportedOn_fiber_statePrepCodes {q base k : ℕ} (r rStar : ℕ)
    (hq : q < base) (hW : base + 4 * k + 1 < W) {x₀ : Fin W → Bool}
    (hscr : ∀ i, base + 2 * k ≤ i → i ≤ base + 4 * k → readBit x₀ i = false)
    {ψ : Qubits W} (hψ : SupportedOn (fun y => fiberKey q base k y = x₀) ψ) :
    SupportedOn (fun y => fiberKey q base k y = x₀)
      (Circuit.eval (Circuit.ofCodes W (statePrepCodes q base k r rStar)) ψ) := by
  let p : (Fin W → Bool) → Prop := fun y => fiberKey q base k y = x₀
  have hp : ∀ y x : Fin W → Bool,
      (∀ j : Fin W, ¬(base ≤ j.val ∧ j.val < base + 2 * k) → y j = x j) → (p y ↔ p x) :=
    fun y x h => by
      have hfk : fiberKey q base k y = fiberKey q base k x := funext fun j => by
        simp only [fiberKey]
        split_ifs with hj
        · rfl
        · exact h j (not_or.mp hj).2
      simp only [p, hfk]
  have h1 := supportedOn_groverCodes (pos := []) r p (by simp)
    (by simpa using (by omega : base + 4 * k < W)) hp hψ
  have h2 : SupportedOn p (Circuit.eval (Circuit.ofCodes W (flipIfNonzeroCodes q base k))
      (Circuit.eval (Circuit.ofCodes W (groverCodes [] base k r)) ψ)) := by
    intro y hy
    set φ := Circuit.eval (Circuit.ofCodes W (groverCodes [] base k r)) ψ
    rw [← sum_smul_ket φ, map_sum, WithLp.ofLp_sum, Finset.sum_apply] at hy
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx
    have hpx : fiberKey q base k x = x₀ := h1 x (left_ne_zero_of_mul hx)
    have hx_scr : ∀ i, base + 2 * k ≤ i → i ≤ base + 4 * k → readBit x i = false :=
      fun i ha hb => (readBit_eq_of_fiberKey hpx (by omega) (by omega) (by omega)).symm.trans
        (hscr i ha hb)
    have hket := right_ne_zero_of_mul hx
    rw [Circuit.eval_ofCodes_ket (isClassical_flipIfNonzeroCodes hq (by omega)),
      classicalRun_flipIfNonzeroCodes hq (by omega) x hx_scr] at hket
    change fiberKey q base k y = x₀
    rw [eq_of_ket_ne_zero hket, fiberKey_update_q, hpx]
  have h3 := supportedOn_reverse p
    (wellFormed_groverCodes (pos := [q]) rStar (by simpa using hq) hW)
    (fun _ => supportedOn_groverCodes (pos := [q]) rStar p (by simpa using hq) hW hp) h2
  simp only [statePrepCodes, Circuit.ofCodes_append, Circuit.eval_append]
  split_ifs
  · intro y hy
    rw [Circuit.eval_ofCodes_zCodes (by omega)] at hy
    exact h3 y (right_ne_zero_of_mul hy)
  · simpa using h3

/-! ### 5. Grover iteration, state preparation, and two-reflection error bound -/

private noncomputable def groverAngle (k : ℕ) : ℝ := Real.arcsin (1 / (2 : ℝ) ^ k)

private noncomputable def groverPerp (base k : ℕ) (x : Fin W → Bool) : Qubits W :=
  (((Real.cos (groverAngle k))⁻¹ : ℝ) : ℂ) •
    (Circuit.eval (Circuit.ofCodes W (hadamardCodes base (2 * k))) (ket x) -
      (Real.sin (groverAngle k) : ℂ) • ket x)

private theorem hadamard_ket_sub_sin {base k : ℕ} (hW : base + 2 * k ≤ W) {x : Fin W → Bool}
    (hx : ∀ i, base ≤ i → i < base + 2 * k → readBit x i = false) :
    Circuit.eval (Circuit.ofCodes W (hadamardCodes base (2 * k))) (ket x) -
      (Real.sin (groverAngle k) : ℂ) • ket x =
    ∑ z ∈ univ.erase (fun _ : Fin (2 * k) => false),
      (Real.sin (groverAngle k) : ℂ) • ket (glue (blockEmb base hW) z x) := by
  have hx' : ∀ i : Fin (2 * k), x (blockEmb base hW i) = false := fun i => by
    rw [← readBit_fin x (blockEmb base hW i), blockEmb_apply_val]
    exact hx _ (by omega) (by omega)
  have hsin : Real.sin (groverAngle k) = 1 / (2 : ℝ) ^ k :=
    Real.sin_arcsin (by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity])
      (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * k) = (Real.sin (groverAngle k) : ℂ) := by
    rw [hsin, pow_mul, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num),
      ← Complex.ofReal_pow, inv_pow, one_div]
  have hg0 : glue (blockEmb base hW) (fun _ => false) x = x := by
    simpa [Function.comp_def, hx'] using glue_self (blockEmb base hW) x
  rw [eval_hadamardCodes_ket hW x hx', hpow,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => false)), hg0, add_sub_cancel_left]

private theorem hadamard_ket_eq_grover {base k : ℕ} (hk : 1 ≤ k) (hW : base + 2 * k ≤ W)
    {x : Fin W → Bool} (hx : ∀ i, base ≤ i → i < base + 2 * k → readBit x i = false) :
    (Real.sin (groverAngle k) : ℂ) • ket x +
        (Real.cos (groverAngle k) : ℂ) • groverPerp base k x =
        Circuit.eval (Circuit.ofCodes W (hadamardCodes base (2 * k))) (ket x) ∧
      inner ℂ (ket x) (groverPerp base k x) = 0 ∧ ‖groverPerp base k x‖ = 1 ∧
      SupportedOn (fun y => ∀ j : Fin W, j.val ∉ groverWires base k → y j = x j)
        (groverPerp base k x) := by
  have hcos : 0 < Real.cos (groverAngle k) := by
    rw [groverAngle, Real.cos_arcsin]
    have hhalf : 1 / (2 : ℝ) ^ k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    exact Real.sqrt_pos.mpr (by nlinarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity])
  have hcosC : (Real.cos (groverAngle k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
  have hdecomp : (Real.sin (groverAngle k) : ℂ) • ket x +
      (Real.cos (groverAngle k) : ℂ) • groverPerp base k x =
      Circuit.eval (Circuit.ofCodes W (hadamardCodes base (2 * k))) (ket x) := by
    rw [groverPerp, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hcosC, one_smul, add_sub_cancel]
  have horth : inner ℂ (ket x) (groverPerp base k x) = 0 := by
    rw [inner_ket_left, groverPerp, hadamard_ket_sub_sin hW hx, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_zero, mul_zero]
    intro z hz
    have hne : x ≠ glue (blockEmb base hW) z x := fun h =>
      Finset.ne_of_mem_erase hz (funext fun i => by
        have hi := (congrFun h (blockEmb base hW i)).symm
        rw [glue_apply_emb, ← readBit_fin x (blockEmb base hW i), blockEmb_apply_val] at hi
        exact hi.trans (hx _ (by omega) (by omega)))
    simp [hne]
  have hnorm : ‖groverPerp base k x‖ = 1 := by
    have hsv : ‖Circuit.eval (Circuit.ofCodes W (hadamardCodes base (2 * k))) (ket x)‖ ^ 2 = 1 := by
      simp
    rw [← hdecomp, @norm_add_sq ℂ, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero,
      map_zero, mul_zero, add_zero, norm_smul, norm_smul, norm_ket, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      mul_pow, sq_abs] at hsv
    have he2 : ‖groverPerp base k x‖ ^ 2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (groverAngle k), sq_pos_of_pos hcos]
    nlinarith [norm_nonneg (groverPerp base k x)]
  have hsupp : SupportedOn (fun y => ∀ j : Fin W, j.val ∉ groverWires base k → y j = x j)
      (groverPerp base k x) := by
    have hkx : SupportedOn (fun y => ∀ j : Fin W, j.val ∉ groverWires base k → y j = x j)
        (ket x) := supportedOn_ket fun _ _ => rfl
    have hdiff := supportedOn_add_smul (supportedOn_hadamard_agreeOff x hkx) hkx
      1 (-(Real.sin (groverAngle k) : ℂ))
    intro y hy
    rw [groverPerp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hy
    exact hdiff y (by simpa [sub_eq_add_neg, neg_smul] using right_ne_zero_of_mul hy)
  exact ⟨hdecomp, horth, hnorm, hsupp⟩

private theorem eval_groverCodes_eq_self {pos : List ℕ} {base k : ℕ} (r : ℕ)
    (hpos : ∀ c ∈ pos, c < base) (hW : base + 4 * k + pos.length < W)
    {x : Fin W → Bool} (hinact : pos.all (readBit x) = false)
    (hx0 : ∀ i, base ≤ i → i ≤ base + 4 * k + pos.length → readBit x i = false) :
    Circuit.eval (Circuit.ofCodes W (groverCodes pos base k r)) (ket x) = ket x := by
  let p : (Fin W → Bool) → Prop := fun y => ∀ j : Fin W, j.val ∉ groverWires base k → y j = x j
  have hs : base + 2 * k + (pos.length + (groverWires base k).length) < W := by
    rw [length_groverWires]
    omega
  have hr0_id : ∀ φ, SupportedOn p φ →
      Circuit.eval (Circuit.ofCodes W
        (ctrlReflectZeroCodes pos (groverWires base k) (base + 2 * k))) φ = φ := fun φ hφ => by
    rw [eval_ctrlReflectZeroCodes_on_fiber (nodup_groverWires base k)
      (lt_scratch_append_grover hpos) hs
      (fun z hz => hx0 z (mem_groverWires.mp hz).1
        (le_trans (mem_groverWires.mp hz).2.le (by omega)))
      (fun i h1 h2 => hx0 i (by omega) (by
        rw [length_groverWires] at h2
        omega)) hφ, all_mem_or_readBit_eq x fun c hc => not_mem_groverWires_of_lt (hpos c hc),
      hinact]
    simp
  have hkx : SupportedOn p (ket x) := supportedOn_ket fun _ _ => rfl
  have hHwf := wellFormed_hadamardCodes (W := W) (o := base) (p := 2 * k) (by omega)
  have hHinv := supportedOn_reverse p hHwf (fun _ => supportedOn_hadamard_agreeOff x) hkx
  have hstep : Circuit.eval (Circuit.ofCodes W (groverStepCodes pos base k)) (ket x) = ket x := by
    simp only [groverStepCodes, Circuit.ofCodes_append, Circuit.eval_append]
    rw [hr0_id _ hkx, hr0_id _ hHinv, Circuit.eval_ofCodes_of_reverse hHwf]
  rw [groverCodes, eval_ofCodes_replicate_flatten]
  exact Function.IsFixedPt.iterate hstep r

private theorem eval_groverCodes_ket {pos : List ℕ} {base k : ℕ} (r : ℕ)
    (hk : 1 ≤ k) (hpos : ∀ c ∈ pos, c < base)
    (hW : base + 4 * k + pos.length < W) {x : Fin W → Bool} (hact : pos.all (readBit x) = true)
    (hx0 : ∀ i, base ≤ i → i ≤ base + 4 * k + pos.length → readBit x i = false) :
    Circuit.eval (Circuit.ofCodes W (groverCodes pos base k r)) (ket x) =
      (-1 : ℂ) ^ r • ((Real.cos (2 * (r : ℝ) * groverAngle k) : ℂ) • ket x -
        (Real.sin (2 * (r : ℝ) * groverAngle k) : ℂ) • groverPerp base k x) := by
  let p : (Fin W → Bool) → Prop := fun y => ∀ j : Fin W, j.val ∉ groverWires base k → y j = x j
  let r0 := ctrlReflectZeroCodes pos (groverWires base k) (base + 2 * k)
  let h := hadamardCodes base (2 * k)
  let Ra := Circuit.eval (Circuit.ofCodes W r0)
  let H := Circuit.eval (Circuit.ofCodes W h)
  let Rb := Circuit.eval (Circuit.ofCodes W (h.reverse ++ r0 ++ h))
  obtain ⟨hdecomp, horth, he_norm, he_supp⟩ :=
    hadamard_ket_eq_grover hk (by omega) (fun i h1 h2 => hx0 i h1 (by omega))
  have hs : base + 2 * k + (pos.length + (groverWires base k).length) < W := by
    rw [length_groverWires]
    omega
  have hRa : ∀ φ, SupportedOn p φ → Ra φ = householder (ket x) φ := fun φ hφ => by
    have := eval_ctrlReflectZeroCodes_on_fiber (nodup_groverWires base k)
      (lt_scratch_append_grover hpos) hs
      (fun z hz => hx0 z (mem_groverWires.mp hz).1
        (le_trans (mem_groverWires.mp hz).2.le (by omega)))
      (fun i h1 h2 => hx0 i (by omega) (by
        rw [length_groverWires] at h2
        omega)) hφ
    rw [all_mem_or_readBit_eq x fun c hc => not_mem_groverWires_of_lt (hpos c hc)] at this
    simpa [Ra, r0, hact] using this
  have hHwf := wellFormed_hadamardCodes (W := W) (o := base) (p := 2 * k) (by omega)
  have hRb : ∀ φ, SupportedOn p φ → Rb φ = householder (H (ket x)) φ := fun φ hφ => by
    have hinv := supportedOn_reverse p hHwf (fun _ => supportedOn_hadamard_agreeOff x) hφ
    simp only [Rb, Circuit.ofCodes_append, Circuit.eval_append]
    rw [hRa _ hinv, eval_ofCodes_reverse_eq_symm hHwf, map_householder]
  have hkx : SupportedOn p (ket x) := supportedOn_ket fun _ _ => rfl
  set γ := groverAngle k
  set e := groverPerp base k x
  have hiter := Cslib.LinearAlgebra.iterate_reflection_comp_reflection
    Ra.toLinearMap Rb.toLinearMap (a := ket x) (e := e) (γ := γ)
    (by
      change Ra (ket x) = -ket x
      rw [hRa _ hkx, householder_self (norm_ket x)])
    (by
      change Ra e = e
      rw [hRa _ he_supp, householder_of_inner_eq_zero horth])
    (by
      change Rb ((Real.sin γ : ℂ) • ket x + (Real.cos γ : ℂ) • e) =
        -((Real.sin γ : ℂ) • ket x + (Real.cos γ : ℂ) • e)
      rw [hRb _ (supportedOn_add_smul hkx he_supp _ _), hdecomp, householder_self (by simp [H])])
    (by
      change Rb ((Real.cos γ : ℂ) • ket x - (Real.sin γ : ℂ) • e) =
        (Real.cos γ : ℂ) • ket x - (Real.sin γ : ℂ) • e
      have hu : SupportedOn p ((Real.cos γ : ℂ) • ket x - (Real.sin γ : ℂ) • e) := by
        simpa [sub_eq_add_neg, neg_smul] using
          supportedOn_add_smul hkx he_supp (Real.cos γ) (-(Real.sin γ : ℂ))
      have hea : inner ℂ e (ket x) = 0 := by rw [← inner_conj_symm, horth, map_zero]
      rw [hRb _ hu, ← hdecomp, householder_of_inner_eq_zero]
      simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_self_eq_norm_sq_to_K, norm_ket, he_norm, horth, hea, Complex.conj_ofReal,
        RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero]
      ring) r 0
  have hstep_eq : (Circuit.eval (Circuit.ofCodes W (groverStepCodes pos base k)) :
      Qubits W → Qubits W) = fun v => Rb.toLinearMap (Ra.toLinearMap v) := funext fun v => by
    change Circuit.eval (Circuit.ofCodes W (r0 ++ (h.reverse ++ r0 ++ h))) v = Rb (Ra v)
    rw [Circuit.ofCodes_append, Circuit.eval_append]
  rw [groverCodes, eval_ofCodes_replicate_flatten, hstep_eq]
  simpa [sub_eq_add_neg, Real.cos_neg, Real.sin_neg] using hiter

private theorem eval_flipIfNonzeroCodes_groverPerp {q base k : ℕ} (hq : q < base)
    (hW : base + 4 * k < W) {x₀ : Fin W → Bool} (hxq : x₀ ⟨q, by omega⟩ = false)
    (hx0 : ∀ i, base ≤ i → i ≤ base + 4 * k → readBit x₀ i = false) :
    Circuit.eval (Circuit.ofCodes W (flipIfNonzeroCodes q base k)) (groverPerp base k x₀) =
      groverPerp base k (Function.update x₀ ⟨q, by omega⟩ true) := by
  have hqW : q < W := by omega
  have hblk : base + 2 * k ≤ W := by omega
  have hq_not : ∀ i : Fin (2 * k), blockEmb base hblk i ≠ ⟨q, hqW⟩ := fun i =>
    Fin.ne_of_val_ne (by
      simp only [blockEmb_apply_val]
      omega)
  have hx₁0 : ∀ i, base ≤ i → i < base + 2 * k →
      readBit (Function.update x₀ ⟨q, hqW⟩ true) i = false := fun i h1 h2 => by
    rw [readBit_update, ite_eq_right (show i ≠ q by omega)]
    exact hx0 i h1 (by omega)
  simp only [groverPerp, hadamard_ket_sub_sin hblk (fun i h1 h2 => hx0 i h1 (by omega)),
    hadamard_ket_sub_sin hblk hx₁0, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Circuit.eval_ofCodes_ket (isClassical_flipIfNonzeroCodes hq hW),
    classicalRun_flipIfNonzeroCodes hq hW]
  · have hnz : (groverWires base k).all
        (fun c => !readBit (glue (blockEmb base hblk) z x₀) c) = false := by
      rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]
      intro hall
      refine Finset.ne_of_mem_erase hz (funext fun i => ?_)
      have hi := hall (i.val + base) (mem_groverWires.mpr (by omega))
      rw [readBit_of_lt _ (by omega)] at hi
      change !glue (blockEmb base hblk) z x₀ (blockEmb base hblk i) = true at hi
      simpa using hi
    rw [hnz, glue_of_not _ _ _ hq_not, hxq, Bool.not_false, Bool.false_xor,
      glue_update_of_not _ _ _ hq_not]
  · intro i h1 h2
    have hne : ∀ j : Fin (2 * k), blockEmb base hblk j ≠ ⟨i, by omega⟩ := fun j =>
      Fin.ne_of_val_ne (by
        simp only [blockEmb_apply_val]
        omega)
    rw [readBit_of_lt _ (by omega), glue_of_not _ _ _ hne, ← readBit_of_lt x₀ (by omega)]
    exact hx0 i (by omega) h2

private theorem eval_signFix_ket {q : ℕ} (hqW : q < W) (rStar : ℕ) (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofCodes W (if rStar % 2 == 1 then zCodes q else [])) (ket x) =
      (if x ⟨q, hqW⟩ then (-1 : ℂ) ^ rStar else 1) • ket x := by
  rcases Nat.mod_two_eq_zero_or_one rStar with h0 | h1
  · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
    simp [h0, pow_mul]
  · have hpow : (-1 : ℂ) ^ rStar = -1 := by
      rw [← Nat.div_add_mod rStar 2, h1, pow_add, pow_mul]
      norm_num
    ext y
    simp only [h1, beq_self_eq_true, ↓reduceIte, Circuit.eval_ofCodes_zCodes hqW,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, hpow]
    by_cases hy : y = x
    · subst hy
      simp [readBit_of_lt y hqW]
    · simp [hy]

private theorem eval_statePrep_tail_a0 {q base k : ℕ} (rStar : ℕ) (hq : q < base)
    (hW : base + 4 * k + 1 < W) {x₀ : Fin W → Bool} (hxq : x₀ ⟨q, by omega⟩ = false)
    (hx0 : ∀ i, base ≤ i → i ≤ base + 4 * k + 1 → readBit x₀ i = false) :
    Circuit.eval (Circuit.ofCodes W ((groverCodes [q] base k rStar).reverse ++
      (if rStar % 2 == 1 then zCodes q else []))) (ket x₀) = ket x₀ := by
  have hwf := wellFormed_groverCodes (W := W) (pos := [q]) rStar (by simpa using hq) hW
  have hfix := eval_groverCodes_eq_self (W := W) (pos := [q]) rStar
    (by simpa using hq) hW (by simp [readBit_of_lt x₀ (by omega : q < W), hxq]) hx0
  rw [Circuit.ofCodes_append, Circuit.eval_append, eval_ofCodes_reverse_eq_symm hwf,
    (Circuit.eval _).symm_apply_eq.mpr hfix.symm, eval_signFix_ket (by omega), hxq]
  simp

private theorem norm_eval_statePrepCodes_sub_le {q base k : ℕ} (r rStar : ℕ)
    (hk : 1 ≤ k) (hq : q < base) (hW : base + 4 * k + 1 < W) {x₀ : Fin W → Bool}
    (hxq : x₀ ⟨q, by omega⟩ = false)
    (hx0 : ∀ i, base ≤ i → i ≤ base + 4 * k + 1 → readBit x₀ i = false) :
    ‖Circuit.eval (Circuit.ofCodes W (statePrepCodes q base k r rStar)) (ket x₀) -
      (-1 : ℂ) ^ r • ((Real.cos (2 * (r : ℝ) * groverAngle k) : ℂ) • ket x₀ +
        (Real.sin (2 * (r : ℝ) * groverAngle k) : ℂ) •
          ket (Function.update x₀ ⟨q, by omega⟩ true))‖ ≤
      |2 * (rStar : ℝ) * groverAngle k - Real.pi / 2| := by
  have hqW : q < W := by omega
  have hW0 : base + 4 * k < W := by omega
  set x₁ := Function.update x₀ ⟨q, hqW⟩ true
  set tail := (groverCodes [q] base k rStar).reverse ++ (if rStar % 2 == 1 then zCodes q else [])
  have hgr := eval_groverCodes_ket (W := W) (pos := []) r hk (by simp)
    (by simpa using hW0) rfl (fun i h1 h2 => hx0 i h1 (by
      simp only [List.length_nil, add_zero] at h2
      omega))
  have hflip0 := eval_flipIfNonzeroCodes_ket_zero hq hW0 (fun i h1 h2 => hx0 i h1 (by omega))
  have hflipe := eval_flipIfNonzeroCodes_groverPerp hq hW0 hxq (fun i h1 h2 => hx0 i h1 (by omega))
  have htail0 := eval_statePrep_tail_a0 rStar hq hW hxq hx0
  have hprep_eq : Circuit.eval (Circuit.ofCodes W (statePrepCodes q base k r rStar)) (ket x₀) =
      (-1 : ℂ) ^ r • ((Real.cos (2 * (r : ℝ) * groverAngle k) : ℂ) • ket x₀ +
        (Real.sin (2 * (r : ℝ) * groverAngle k) : ℂ) •
          Circuit.eval (Circuit.ofCodes W tail) (-groverPerp base k x₁)) := by
    rw [show statePrepCodes q base k r rStar =
        groverCodes [] base k r ++ flipIfNonzeroCodes q base k ++ tail by
      simp [statePrepCodes, tail, List.append_assoc],
      Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
      hgr]
    simp only [sub_eq_add_neg, map_smul, map_add, map_neg, smul_neg, hflip0, hflipe]
    rw [show Circuit.eval (Circuit.ofCodes W tail) (ket x₀) = ket x₀ from htail0]
  have hx₁0 : ∀ i, base ≤ i → i ≤ base + 4 * k + 1 → readBit x₁ i = false := fun i h1 h2 => by
    rw [readBit_update, ite_eq_right (show i ≠ q by omega)]
    exact hx0 i h1 h2
  have hsign_a1 : Circuit.eval (Circuit.ofCodes W (if rStar % 2 == 1 then zCodes q else []))
      ((-1 : ℂ) ^ rStar • ket x₁) = ket x₁ := by
    rw [map_smul, eval_signFix_ket hqW, show x₁ ⟨q, hqW⟩ = true by simp [x₁], ite_eq_left rfl,
      smul_smul, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul]
  have hwf := wellFormed_groverCodes (W := W) (pos := [q]) rStar (by simpa using hq) hW
  have hgs := eval_groverCodes_ket (W := W) (pos := [q]) rStar hk
    (by simpa using hq) hW (by simp [x₁, readBit_of_lt _ hqW]) hx₁0
  obtain ⟨_, horth₁, he₁_norm, _⟩ :=
    hadamard_ket_eq_grover hk (by omega) (fun i h1 h2 => hx₁0 i h1 (by omega))
  have htail_err : ‖Circuit.eval (Circuit.ofCodes W tail) (-groverPerp base k x₁) - ket x₁‖ ≤
      |2 * (rStar : ℝ) * groverAngle k - Real.pi / 2| := by
    rw [show tail = (groverCodes [q] base k rStar).reverse ++
        (if rStar % 2 == 1 then zCodes q else []) from rfl,
      Circuit.ofCodes_append, Circuit.eval_append, ← hsign_a1, ← map_sub, Circuit.norm_eval,
      ← Circuit.norm_eval (Circuit.ofCodes W (groverCodes [q] base k rStar)), map_sub,
      Circuit.eval_ofCodes_of_reverse hwf, map_smul, hgs, smul_smul, ← mul_pow,
      show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_smul, norm_sub_rev]
    simpa [sub_eq_add_neg, smul_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] using
      norm_rot_sub_le (a := ket x₁) (e := -groverPerp base k x₁) (norm_ket x₁)
        (by rw [norm_neg, he₁_norm]) (by rw [inner_neg_right, horth₁, neg_zero])
        1 0 (2 * (rStar : ℝ) * groverAngle k) (Real.pi / 2)
  rw [hprep_eq, ← smul_sub, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (Real.abs_sin_le_one _) htail_err (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private theorem eval_ctrlRealRotCodes_fiber {ctrls : List ℕ} {q base k : ℕ} (r rStar : ℕ)
    (hq : q < base) (hctrls : ∀ c ∈ ctrls, c < base)
    (hW : base + realRotAncillas ctrls.length k ≤ W) {x₀ : Fin W → Bool}
    (hx₀ : fiberKey q base k x₀ = x₀)
    (hscr : ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k →
      readBit x₀ i = false)
    {u : Qubits W} (hu : SupportedOn (fun y => fiberKey q base k y = x₀) u) :
    SupportedOn (fun y => fiberKey q base k y = x₀)
        (Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) u) ∧
      Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) u =
        if ctrls.all (fun c => decide (c ∈ q :: groverWires base k) || readBit x₀ c) then
          householder (Circuit.eval (Circuit.ofCodes W (statePrepCodes q base k r rStar)) (ket x₀))
            (householder (ket x₀) u)
        else u := by
  obtain ⟨hxq, hx0⟩ := readBit_zero_of_fiberKey_self hq hW hx₀ hscr
  simp only [realRotAncillas] at hW hscr
  let p : (Fin W → Bool) → Prop := fun y => fiberKey q base k y = x₀
  let rAll := ctrlReflectZeroCodes ctrls (q :: groverWires base k) (base + 2 * k)
  let prep := statePrepCodes q base k r rStar
  have hpos_lt : ∀ c ∈ ctrls ++ [q], c < base := fun c hc =>
    (List.mem_append.mp hc).elim (hctrls c) (fun h => List.mem_singleton.mp h ▸ hq)
  have hlt : ∀ c ∈ ctrls ++ q :: groverWires base k, c < base + 2 * k := by
    simpa [List.append_assoc] using lt_scratch_append_grover (k := k) hpos_lt
  have hs : base + 2 * k + (ctrls.length + (q :: groverWires base k).length) < W := by
    simp only [List.length_cons, length_groverWires]
    omega
  have hprep_wf := wellFormed_statePrepCodes (W := W) (k := k) r rStar hq (by omega)
  have hprep_s : ∀ φ, SupportedOn p φ → SupportedOn p (Circuit.eval (Circuit.ofCodes W prep) φ) :=
    fun _ => supportedOn_fiber_statePrepCodes r rStar hq (by omega)
      (fun i h1 h2 => hscr i h1 (by omega))
  have hprep_rs : ∀ φ, SupportedOn p φ →
      SupportedOn p (Circuit.eval (Circuit.ofCodes W prep.reverse) φ) :=
    fun _ => supportedOn_reverse p hprep_wf hprep_s
  have hrAll_s : ∀ φ, SupportedOn p φ → SupportedOn p (Circuit.eval (Circuit.ofCodes W rAll) φ) :=
    fun _ => supportedOn_ctrlReflectZeroCodes hlt hs
  have hzeros : ∀ z ∈ q :: groverWires base k, readBit x₀ z = false := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [readBit_of_lt x₀ (by omega), hxq]
    · exact hx0 z (mem_groverWires.mp hz).1 (le_trans (mem_groverWires.mp hz).2.le (by omega))
  have hr_eq : ∀ φ, SupportedOn p φ → Circuit.eval (Circuit.ofCodes W rAll) φ =
      if ctrls.all (fun c => decide (c ∈ q :: groverWires base k) || readBit x₀ c) then
        householder (ket x₀) φ else φ := fun φ hφ =>
    eval_ctrlReflectZeroCodes_on_fiber (nodup_cons_groverWires k hq) hlt hs hzeros
      (fun i h1 h2 => hscr i h1 (by
        simp only [List.length_cons, length_groverWires] at h2
        omega)) (fun y hy => (fiberKey_eq_iff hx₀).mp (hφ y hy))
  simp only [ctrlRealRotCodes, Circuit.ofCodes_append, Circuit.eval_append]
  refine ⟨hprep_s _ (hrAll_s _ (hprep_rs _ (hrAll_s _ hu))), ?_⟩
  have h1 := hr_eq u hu
  have h2 := hr_eq _ (hprep_rs _ (hrAll_s _ hu))
  cases hact : ctrls.all (fun c => decide (c ∈ q :: groverWires base k) || readBit x₀ c)
  · simp only [hact, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
    rw [h2, h1, Circuit.eval_ofCodes_of_reverse hprep_wf]
  · simp only [hact, ↓reduceIte] at h1 h2 ⊢
    rw [h2, h1, eval_ofCodes_reverse_eq_symm hprep_wf, map_householder]

private theorem sum_fiberProj (q base k : ℕ) (ψ : Qubits W) :
    ∑ x₀ : Fin W → Bool, projOutcomes (fun y => fiberKey q base k y = x₀) ψ = ψ := by
  ext y
  simp [WithLp.ofLp_sum, Finset.sum_apply, projOutcomes_apply]

private theorem norm_sum_fiber_sq (q base k : ℕ) (d : (Fin W → Bool) → Qubits W)
    (hd : ∀ x₀, SupportedOn (fun y => fiberKey q base k y = x₀) (d x₀)) :
    ‖∑ x₀ : Fin W → Bool, d x₀‖ ^ 2 = ∑ x₀ : Fin W → Bool, ‖d x₀‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hz : ∀ x₀, x₀ ≠ fiberKey q base k y → (d x₀).ofLp y = 0 :=
    fun x₀ hx₀ => by_contra fun h => hx₀ (hd x₀ y h).symm
  rw [Finset.sum_eq_single (fiberKey q base k y) (fun x₀ _ h => hz x₀ h) (by simp),
    Finset.sum_eq_single (fiberKey q base k y) (fun x₀ _ h => by simp [hz x₀ h]) (by simp)]

private theorem fiberProj_ne_zero_spec {q base k : ℕ} {ψ : Qubits W} {x₀ : Fin W → Bool}
    (hne : projOutcomes (fun y => fiberKey q base k y = x₀) ψ ≠ 0) :
    fiberKey q base k x₀ = x₀ ∧ ∃ y, ψ.ofLp y ≠ 0 ∧ fiberKey q base k y = x₀ := by
  have hex : ∃ y, (projOutcomes (fun y => fiberKey q base k y = x₀) ψ).ofLp y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  obtain ⟨y, hy⟩ := hex
  have hfk : fiberKey q base k y = x₀ := supportedOn_projOutcomes _ ψ y hy
  simp only [projOutcomes_apply, hfk, ↓reduceIte] at hy
  refine ⟨?_, y, hy, hfk⟩
  rw [← hfk]
  funext j
  simp only [fiberKey]
  split_ifs <;> rfl

/-- **Exact identity on inactive control branches**: when every basis state in the support of `ψ`
has at least one control wire in `ctrls` reading `false` and all scratch ancillas
`[base + 2 * k, base + realRotAncillas ctrls.length k)` reading `false`, `ctrlRealRotCodes` leaves
`ψ` unchanged (even without requiring the Grover ancillas to be zero). -/
theorem eval_ctrlRealRotCodes_eq_self_of_inactive {ctrls : List ℕ} {q base k : ℕ}
    (r rStar : ℕ) (hq_mem : q ∉ ctrls) (hq : q < base)
    (hctrls : ∀ c ∈ ctrls, c < base) (hW : base + realRotAncillas ctrls.length k ≤ W)
    {ψ : Qubits W}
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → ctrls.all (readBit y) = false ∧
      ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k → readBit y i = false) :
    Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) ψ = ψ := by
  conv_lhs => rw [← sum_fiberProj q base k ψ, map_sum]
  conv_rhs => rw [← sum_fiberProj q base k ψ]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  by_cases hu0 : projOutcomes (fun y => fiberKey q base k y = x₀) ψ = 0
  · simp [hu0]
  obtain ⟨hx₀, y, hy, hfk⟩ := fiberProj_ne_zero_spec hu0
  obtain ⟨hinact, hscr_y⟩ := hψ y hy
  have hscr : ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k →
      readBit x₀ i = false := fun i h1 h2 =>
    (readBit_eq_of_fiberKey hfk (by omega) (by omega) (by omega)).trans (hscr_y i h1 h2)
  have hdisj := not_mem_cons_groverWires (k := k) hq_mem hctrls
  have hact : ctrls.all (readBit x₀) = false := by
    rw [← all_readBit_eq_of_agree (zeros := q :: groverWires base k)
      (fun c hc => lt_of_lt_of_le (hctrls c hc) ((Nat.le_add_right _ _).trans hW)) hdisj
      ((fiberKey_eq_iff hx₀).mp hfk), hinact]
  rw [(eval_ctrlRealRotCodes_fiber r rStar hq hctrls hW hx₀ hscr
    (supportedOn_projOutcomes _ ψ)).2, all_mem_or_readBit_eq x₀ hdisj, hact]
  simp

/-- **Exact identity at zero rotation rounds (`r = 0`)**: whenever the scratch ancillas
`[base + 2 * k, base + realRotAncillas ctrls.length k)` are zero on the support of `ψ`,
`ctrlRealRotCodes ctrls q base k 0 rStar` leaves `ψ` unchanged for every `rStar` and `k` (for
arbitrary `ctrls`, which may repeat wires or contain `q`). -/
theorem eval_ctrlRealRotCodes_zero {ctrls : List ℕ} {q base k : ℕ}
    (rStar : ℕ) (hq : q < base)
    (hctrls : ∀ c ∈ ctrls, c < base) (hW : base + realRotAncillas ctrls.length k ≤ W)
    {ψ : Qubits W}
    (hψ : ∀ y, ψ.ofLp y ≠ 0 →
      ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k → readBit y i = false) :
    Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k 0 rStar)) ψ = ψ := by
  conv_lhs => rw [← sum_fiberProj q base k ψ, map_sum]
  conv_rhs => rw [← sum_fiberProj q base k ψ]
  refine Finset.sum_congr rfl fun x₀ _ => ?_
  by_cases hu0 : projOutcomes (fun y => fiberKey q base k y = x₀) ψ = 0
  · simp [hu0]
  obtain ⟨hx₀, y, hy, hfk⟩ := fiberProj_ne_zero_spec hu0
  have hscr : ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k →
      readBit x₀ i = false := fun i h1 h2 =>
    (readBit_eq_of_fiberKey hfk (by omega) (by omega) (by omega)).trans (hψ y hy i h1 h2)
  rw [(eval_ctrlRealRotCodes_fiber 0 rStar hq hctrls hW hx₀ hscr
    (supportedOn_projOutcomes _ ψ)).2]
  split_ifs
  · obtain ⟨hxq, hx0⟩ := readBit_zero_of_fiberKey_self hq hW hx₀ hscr
    have hW' : base + 4 * k + 1 < W := by
      simp only [realRotAncillas] at hW
      omega
    have hw0 : Circuit.eval (Circuit.ofCodes W (statePrepCodes q base k 0 rStar)) (ket x₀) =
        ket x₀ := by
      rw [statePrepCodes, show groverCodes [] base k 0 = [] by simp [groverCodes], List.nil_append,
        List.append_assoc, Circuit.ofCodes_append, Circuit.eval_append,
        eval_flipIfNonzeroCodes_ket_zero hq (by omega) (fun i h1 h2 => hx0 i h1 (by omega)),
        eval_statePrep_tail_a0 rStar hq hW' hxq hx0]
    rw [hw0, householder_involutive (norm_ket x₀)]
  · rfl

private theorem fiberProj_eq_pair {q base k L : ℕ} (hq : q < base)
    (hW : base + realRotAncillas L k ≤ W) {ψ : Qubits W}
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → ∀ i, base ≤ i → i < base + realRotAncillas L k →
      readBit y i = false) {x₀ : Fin W → Bool} (hx₀ : fiberKey q base k x₀ = x₀) :
    let qf : Fin W := ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩
    projOutcomes (fun y => fiberKey q base k y = x₀) ψ =
      ψ.ofLp x₀ • ket x₀ +
        ψ.ofLp (Function.update x₀ qf true) • ket (Function.update x₀ qf true) := by
  intro qf
  have hxq : x₀ qf = false := by simpa [fiberKey, qf] using (congrFun hx₀ qf).symm
  have hne : x₀ ≠ Function.update x₀ qf true := fun h => by simpa [hxq] using congrFun h qf
  ext z
  simp only [projOutcomes_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  by_cases h1 : z = x₀
  · subst h1
    simp [hx₀, hne]
  · by_cases h2 : z = Function.update x₀ qf true
    · subst h2
      have hfk : fiberKey q base k (Function.update x₀ qf true) = x₀ := by
        rw [fiberKey_update_q, hx₀]
      simp [hfk, hne.symm]
    · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, ite_eq_right_iff]
      intro hzf
      by_contra hz0
      have hzeq : z = Function.update x₀ qf (z qf) := funext fun j => by
        by_cases hjq : j = qf
        · simp [hjq]
        · rw [Function.update_of_ne hjq]
          by_cases hjg : base ≤ j.val ∧ j.val < base + 2 * k
          · have hzj : z j = false := by
              simpa using hψ z hz0 j.val hjg.1 (by
                simp only [realRotAncillas]
                omega)
            have hxj : x₀ j = false := by simpa [fiberKey, hjg] using (congrFun hx₀ j).symm
            exact hzj.trans hxj.symm
          · exact (fiberKey_eq_iff hx₀).mp hzf j
              (by simp [mem_groverWires, show j.val ≠ q from Fin.val_ne_of_ne hjq, hjg])
      cases hzq : z qf
      · exact h1 (by rw [hzeq, hzq, ← hxq, Function.update_eq_self])
      · exact h2 (by rw [hzeq, hzq])

private theorem norm_eval_ctrlRealRotCodes_fiber_le {ctrls : List ℕ} {q base k : ℕ}
    (r rStar : ℕ) (α : ℝ) (hk : 1 ≤ k) (hq_mem : q ∉ ctrls) (hq : q < base)
    (hctrls : ∀ c ∈ ctrls, c < base) (hW : base + realRotAncillas ctrls.length k ≤ W)
    {x₀ : Fin W → Bool} (hx₀ : fiberKey q base k x₀ = x₀)
    (hscr : ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k →
      readBit x₀ i = false) (c₀ c₁ : ℂ) :
    let qf : Fin W := ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩
    let u := c₀ • ket x₀ + c₁ • ket (Function.update x₀ qf true)
    SupportedOn (fun y => fiberKey q base k y = x₀)
        (Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) u -
          ctrlRotY ctrls qf (2 * α) u) ∧
      ‖Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) u -
          ctrlRotY ctrls qf (2 * α) u‖ ≤
        (4 * |2 * (rStar : ℝ) * groverAngle k - Real.pi / 2| +
          |4 * (r : ℝ) * groverAngle k - α|) * ‖u‖ := by
  intro qf u
  set x₁ := Function.update x₀ qf true
  obtain ⟨hxq, hx0⟩ := readBit_zero_of_fiberKey_self hq hW hx₀ hscr
  have hx₁_fk : fiberKey q base k x₁ = x₀ := (fiberKey_update_q q base k qf.isLt x₀ true).trans hx₀
  let p : (Fin W → Bool) → Prop := fun y => fiberKey q base k y = x₀
  have hpair_s (a b : ℂ) : SupportedOn p (a • ket x₀ + b • ket x₁) :=
    supportedOn_add_smul (supportedOn_ket (p := p) hx₀) (supportedOn_ket (p := p) hx₁_fk) a b
  obtain ⟨hU_s, hU_eq⟩ := eval_ctrlRealRotCodes_fiber r rStar hq hctrls hW hx₀ hscr
    (u := u) (hpair_s c₀ c₁)
  rw [all_mem_or_readBit_eq x₀ (not_mem_cons_groverWires hq_mem hctrls)] at hU_eq
  simp only [realRotAncillas] at hW
  have hV_eq := ctrlRotY_pair_ket (q := qf) hq_mem hxq α c₀ c₁
  have hV_s : SupportedOn p (ctrlRotY ctrls qf (2 * α) u) := by
    change SupportedOn _ (ctrlRotY ctrls qf (2 * α) (c₀ • ket x₀ + c₁ • ket x₁))
    rw [hV_eq]
    split_ifs <;> exact hpair_s _ _
  refine ⟨by simpa [sub_eq_add_neg, neg_smul] using supportedOn_add_smul hU_s hV_s 1 (-1), ?_⟩
  rw [hU_eq]
  change ‖_ - ctrlRotY ctrls qf (2 * α) (c₀ • ket x₀ + c₁ • ket x₁)‖ ≤ _
  rw [hV_eq]
  cases hact : ctrls.all (readBit x₀)
  · simp only [Bool.false_eq_true, ↓reduceIte, u, sub_self, norm_zero]
    positivity
  · set φ := 2 * (r : ℝ) * groverAngle k
    set v := (Real.cos φ : ℂ) • ket x₀ + (Real.sin φ : ℂ) • ket x₁
    set w := Circuit.eval (Circuit.ofCodes W (statePrepCodes q base k r rStar)) (ket x₀)
    have horth : inner ℂ (ket x₀) (ket x₁) = 0 := by
      rw [inner_ket_left, ket_apply,
        ite_eq_right (fun h => by simpa [x₁, qf, hxq] using congrFun h qf)]
    have hv_norm : ‖(-1 : ℂ) ^ r • v‖ = 1 := by
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hsq := norm_smul_add_smul_sq (norm_ket x₀) (norm_ket x₁) horth
        (Real.cos φ) (Real.sin φ)
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq] at hsq
      nlinarith [norm_nonneg v]
    have hu1_norm : ‖householder (ket x₀) u‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [show u = c₀ • ket x₀ + c₁ • ket x₁ from rfl,
          householder_plane_left (norm_ket x₀) horth,
          norm_smul_add_smul_sq (norm_ket x₀) (norm_ket x₁) horth, norm_neg,
          norm_smul_add_smul_sq (norm_ket x₀) (norm_ket x₁) horth])
    have hw_err := norm_eval_statePrepCodes_sub_le r rStar hk hq (by omega) hxq hx0
    have h1 : ‖householder w (householder (ket x₀) u) -
        householder v (householder (ket x₀) u)‖ ≤
        4 * |2 * (rStar : ℝ) * groverAngle k - Real.pi / 2| * ‖u‖ := by
      rw [← householder_neg_one_pow_smul r v]
      refine (norm_householder_sub_le (by simp [w]) hv_norm _).trans ?_
      rw [hu1_norm]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
    have h2 : ‖householder v (householder (ket x₀) u) -
        ((c₀ * (Real.cos α : ℂ) - c₁ * (Real.sin α : ℂ)) • ket x₀ +
          (c₀ * (Real.sin α : ℂ) + c₁ * (Real.cos α : ℂ)) • ket x₁)‖ ≤
        |4 * (r : ℝ) * groverAngle k - α| * ‖u‖ := by
      rw [show u = c₀ • ket x₀ + c₁ • ket x₁ from rfl,
        householder_comp_plane (norm_ket x₀) (norm_ket x₁) horth φ c₀ c₁,
        show 2 * φ = 4 * (r : ℝ) * groverAngle k by ring]
      exact norm_rot_sub_le (norm_ket x₀) (norm_ket x₁) horth c₀ c₁ _ α
    simp only [↓reduceIte]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (householder v (householder (ket x₀) u)) _).trans
      (by linarith)

/-- **Explicit `ℓ²` error bound for `ctrlRealRotCodes`**: on any `W`-qubit state `ψ` whose ancilla
block `[base, base + realRotAncillas ctrls.length k)` is zero, `ctrlRealRotCodes` approximates
`ctrlRotY ctrls q (2 * α)` with zero global phase (leaving spectator qubits intact and returning
the ancillas to zero up to the stated error). Holds for all `k : ℕ`, including `k = 0`. -/
theorem norm_eval_ctrlRealRotCodes_sub_le {ctrls : List ℕ} {q base k : ℕ}
    (r rStar : ℕ) (α : ℝ) (hq_mem : q ∉ ctrls) (hq : q < base)
    (hctrls : ∀ c ∈ ctrls, c < base) (hW : base + realRotAncillas ctrls.length k ≤ W)
    (ψ : Qubits W)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 →
      ∀ i, base ≤ i → i < base + realRotAncillas ctrls.length k → readBit y i = false) :
    ‖Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) ψ -
        ctrlRotY ctrls ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩ (2 * α) ψ‖ ≤
      (4 * |2 * (rStar : ℝ) * Real.arcsin (1 / (2 : ℝ) ^ k) - Real.pi / 2| +
        |4 * (r : ℝ) * Real.arcsin (1 / (2 : ℝ) ^ k) - α|) * ‖ψ‖ := by
  let qf : Fin W := ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h2 : ‖Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base 0 r rStar)) ψ -
        ctrlRotY ctrls qf (2 * α) ψ‖ ≤ 2 * ‖ψ‖ :=
      (norm_sub_le _ _).trans_eq (by rw [Circuit.norm_eval, norm_ctrlRotY hq_mem, two_mul])
    have hodd : (1 : ℝ) ≤ |2 * (rStar : ℝ) - 1| := by
      rcases Nat.eq_zero_or_pos rStar with rfl | hr
      · norm_num
      · have : (1 : ℝ) ≤ (rStar : ℝ) := Nat.one_le_cast.mpr hr
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hcoef : (2 : ℝ) ≤ 4 * |2 * (rStar : ℝ) * Real.arcsin (1 / (2 : ℝ) ^ 0) - Real.pi / 2| := by
      rw [pow_zero, div_one, Real.arcsin_one,
        show 2 * (rStar : ℝ) * (Real.pi / 2) - Real.pi / 2 =
          (2 * (rStar : ℝ) - 1) * (Real.pi / 2) by ring,
        abs_mul, abs_of_pos (show (0 : ℝ) < Real.pi / 2 by linarith [Real.pi_pos])]
      nlinarith [Real.pi_gt_three]
    exact h2.trans (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg (4 * (r : ℝ) * Real.arcsin (1 / (2 : ℝ) ^ 0) - α)])
      (norm_nonneg ψ))
  · set err := 4 * |2 * (rStar : ℝ) * groverAngle k - Real.pi / 2| +
      |4 * (r : ℝ) * groverAngle k - α|
    let fp (x₀ : Fin W → Bool) := projOutcomes (fun y => fiberKey q base k y = x₀) ψ
    let d (x₀ : Fin W → Bool) :=
      Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) (fp x₀) -
        ctrlRotY ctrls qf (2 * α) (fp x₀)
    have hsum_d : Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) ψ -
        ctrlRotY ctrls qf (2 * α) ψ = ∑ x₀, d x₀ := by
      conv_lhs => rw [← sum_fiberProj q base k ψ]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    have hspec (x₀ : Fin W → Bool) :
        SupportedOn (fun y => fiberKey q base k y = x₀) (d x₀) ∧ ‖d x₀‖ ≤ err * ‖fp x₀‖ := by
      by_cases h0 : fp x₀ = 0
      · simp [d, h0, SupportedOn]
      obtain ⟨hx₀, y, hy, hfk⟩ := fiberProj_ne_zero_spec h0
      have hscr : ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k →
          readBit x₀ i = false := fun i h1 h2 =>
        (readBit_eq_of_fiberKey hfk (by omega) (by omega) (by omega)).trans
          (hψ y hy i (by omega) h2)
      have hfp := fiberProj_eq_pair hq hW hψ hx₀
      simpa only [d, fp, hfp] using norm_eval_ctrlRealRotCodes_fiber_le r rStar α hk hq_mem hq
        hctrls hW hx₀ hscr (ψ.ofLp x₀) (ψ.ofLp (Function.update x₀ qf true))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖_‖ ^ 2 ≤ (err * ‖ψ‖) ^ 2
    rw [hsum_d, norm_sum_fiber_sq q base k d (fun x₀ => (hspec x₀).1), mul_pow]
    conv_rhs => rw [← sum_fiberProj q base k ψ,
      norm_sum_fiber_sq q base k fp (fun _ => supportedOn_projOutcomes _ ψ), Finset.mul_sum]
    exact Finset.sum_le_sum fun x₀ _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hspec x₀).2 2

/-! ### 6. Polynomial-time uniformity -/

@[local fun_prop]
private theorem computableInPolyTime_groverWires {γ : Type} {enc : γ ↪ List Bool}
    {base k : γ → ℕ} (hbase : ComputableInPolyTime base enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun a => groverWires (base a) (k a)) enc (encList encUnary) := by
  polytime [groverWires]

@[local fun_prop]
private theorem computableInPolyTime_ctrlReflectZeroCodes {γ : Type} {enc : γ ↪ List Bool}
    {pos zeros : γ → List ℕ} {s : γ → ℕ}
    (hpos : ComputableInPolyTime pos enc (encList encUnary))
    (hzeros : ComputableInPolyTime zeros enc (encList encUnary))
    (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun a => ctrlReflectZeroCodes (pos a) (zeros a) (s a))
      enc (encList encGateCode) := by
  polytime [ctrlReflectZeroCodes, phaseOracleCodes, flipCodes, zCodes]

@[local fun_prop]
private theorem computableInPolyTime_groverCodes {γ : Type} {enc : γ ↪ List Bool}
    {pos : γ → List ℕ} {base k r : γ → ℕ}
    (hpos : ComputableInPolyTime pos enc (encList encUnary))
    (hbase : ComputableInPolyTime base enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => groverCodes (pos a) (base a) (k a) (r a))
      enc (encList encGateCode) := by
  have hh := computableInPolyTime_hadamardCodes hbase (p := fun a => 2 * k a) (by polytime)
  have hstep : ComputableInPolyTime (fun a => groverStepCodes (pos a) (base a) (k a))
      enc (encList encGateCode) := by polytime [groverStepCodes]
  exact (ComputableInPolyTime.flatten encGateCode).comp
    (ComputableInPolyTime.replicate hr hstep)

/-- `ctrlRealRotCodes` is computable in polynomial time from its control list, wire indices,
precision parameter `k`, and round counts `r, rStar` in unary. -/
@[fun_prop]
theorem computableInPolyTime_ctrlRealRotCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrls : γ → List ℕ} {q base k r rStar : γ → ℕ}
    (hctrls : ComputableInPolyTime ctrls enc (encList encUnary))
    (hq : ComputableInPolyTime q enc encUnary) (hbase : ComputableInPolyTime base enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hrStar : ComputableInPolyTime rStar enc encUnary) :
    ComputableInPolyTime (fun a => ctrlRealRotCodes (ctrls a) (q a) (base a) (k a) (r a) (rStar a))
      enc (encList encGateCode) := by
  have hflip : ComputableInPolyTime (fun a => flipIfNonzeroCodes (q a) (base a) (k a))
      enc (encList encGateCode) := by polytime [flipIfNonzeroCodes]
  have hsign : ComputableInPolyTime (fun a => if rStar a % 2 == 1 then zCodes (q a) else [])
      enc (encList encGateCode) :=
    (ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_mod' hrStar (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 1)).ite' (by polytime [zCodes]) (ComputableInPolyTime.const [])
  have hprep : ComputableInPolyTime (fun a => statePrepCodes (q a) (base a) (k a) (r a) (rStar a))
      enc (encList encGateCode) := by polytime [statePrepCodes]
  polytime [ctrlRealRotCodes]

end

/-! ### 7. Checked inline witness -/

section Witnesses

/-- Boundary witness for `ctrlRealRotCodes` at `k = 0, r = 0, rStar = 1` on `3` qubits:
well-formedness, gate-count bound, wire footprint, and exact identity on `|1 0 0⟩`. -/
private example :
    let gs := ctrlRealRotCodes [] 0 1 0 0 1
    let ψ : Qubits 3 := ket (inputState 3 [true])
    (∀ g ∈ gs, g.WellFormed 3) ∧ gs.length ≤ 88 ∧
      (∀ g ∈ gs, ∀ u ∈ g.qubits, u < 3) ∧
      Circuit.eval (Circuit.ofCodes 3 gs) ψ = ψ := by
  refine ⟨wellFormed_ctrlRealRotCodes 0 1 (by omega) (by simp) (by decide),
    (length_ctrlRealRotCodes_le [] 0 1 0 0 1).trans (by norm_num),
    fun g hg u hu => ?_,
    eval_ctrlRealRotCodes_zero 1 (by omega) (by simp) (by decide)
      (fun _ hy _ h1 _ => eq_of_ket_ne_zero hy ▸ readBit_inputState_of_le (by simpa using h1))⟩
  rcases mem_qubits_ctrlRealRotCodes hg hu with h0 | rfl | ⟨_, h2⟩
  · cases h0
  · omega
  · simpa [realRotAncillas] using h2

end Witnesses

end Cslib.Quantum.Synthesis
