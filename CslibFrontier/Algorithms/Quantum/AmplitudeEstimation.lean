/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Algebra.Order.Round
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Register
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.NumberTheory.FiniteField.Enumeration
import CslibFrontier.Foundations.Quantum.Bipartite
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum amplitude amplification and estimation

This module formalizes Brassard–Høyer–Mosca–Tapp's general quantum amplitude amplification
iterate, its quadratic speedup for a known success probability, phase estimation via the quantum
Fourier transform, and the `Est_Amp` amplitude estimation algorithm
[BrassardHoyerMoscaTapp2002] (locators follow `arXiv:quant-ph/0005055v1`, 15 May 2000).

**Amplitude amplification (§2).** Given a unitary matrix `A : Matrix.unitaryGroup ι ℂ`, a Boolean
predicate `χ : ι → Bool`, and an initial basis state `|x₀⟩`, set `|Ψ⟩ = A |x₀⟩ = |Ψ₁⟩ + |Ψ₀⟩`,
where `|Ψ₁⟩` (`Cslib.Quantum.goodComponent`) and `|Ψ₀⟩` (`Cslib.Quantum.badComponent`) are its
projections onto the good (`χ x = true`) and bad (`χ x = false`) basis subspaces, and let
`a = ‖Ψ₁‖²` (`Cslib.Quantum.ampSuccessProb`) be the initial success probability. The amplification
iterate is the unitary matrix `Q = -A S_{x₀} A⁻¹ S_χ` (`Cslib.Quantum.ampAmpIterate`, eq. (1),
p. 5), built from the diagonal phase-flip unitary `Cslib.Quantum.phaseFlip`.

* `Cslib.Quantum.unitaryEquiv_ampAmpIterate_goodComponent` and
  `Cslib.Quantum.unitaryEquiv_ampAmpIterate_badComponent` (Lemma 1, pp. 5–6): `Q` preserves the
  subspace spanned by `|Ψ₁⟩` and `|Ψ₀⟩`, with `Q |Ψ₁⟩ = (1 - 2a) |Ψ₁⟩ - 2a |Ψ₀⟩` and
  `Q |Ψ₀⟩ = 2(1 - a) |Ψ₁⟩ + (1 - 2a) |Ψ₀⟩`.
* `Cslib.Quantum.unitaryEquiv_ampAmpIterate_pow` and
  `Cslib.Quantum.measureProb_ampAmpIterate_pow` (eq. (8), p. 7): with `θ_a = arcsin √a ∈ [0, π/2]`,
  `Q^j A |x₀⟩ = (sin((2j + 1) θ_a) / √a) |Ψ₁⟩ + (cos((2j + 1) θ_a) / √(1 - a)) |Ψ₀⟩` and measuring
  produces a good state with probability `sin²((2j + 1) θ_a)`, for all `a ∈ [0, 1]` and `j : ℕ`.
* `Cslib.Quantum.amplitudeAmplification_quadratic_speedup` (Theorem 2, p. 7): when `a > 0` and
  `m = ⌊π / (4 θ_a)⌋`, measuring `Q^m A |x₀⟩` yields a good state with probability at least
  `max (1 - a) a`, with `m ≤ π / (4 √a)`.

**Phase and amplitude estimation (§4).** For `M ≥ 1` (`[NeZero M]`), define the Fourier phase
state `|S_M(ω)⟩ = M^{-1/2} ∑_{y ∈ ZMod M} e^{2πi ω y} |y⟩` (`Cslib.Quantum.fourierPhaseState`,
Definition 8, p. 16) and the controlled-power unitary `Λ_M(U) : |j, y⟩ ↦ |j⟩ ⊗ U^j |y⟩`
(`Cslib.Quantum.ctrlPow`, eq. (14), p. 15). Measuring circular distance to `ℤ` via
`Cslib.distMul (ω₁ - ω₀) 1` (Definition 9, p. 16):

* `Cslib.Quantum.abs_sin_sq_sub_le` (Lemma 7, p. 15): if `|θ' - θ| ≤ ε`, then
  `|sin² θ' - sin² θ| ≤ 2 ε √(sin² θ (1 - sin² θ)) + ε²`.
* `Cslib.Quantum.norm_inner_fourierPhaseState_sq` (Lemma 10, p. 16): exact squared overlap
  `|⟨S_M(ω₀) | S_M(ω₁)⟩|² = 1` when `Δ = 0` and `sin²(M Δ π) / (M² sin²(Δ π))` otherwise.
* `Cslib.Quantum.phaseEstOutcome_apply`, `Cslib.Quantum.phaseEstimation_le_inv_sq`,
  `Cslib.Quantum.eight_div_pi_sq_le_phaseEstimation`, and
  `Cslib.Quantum.one_sub_inv_lt_phaseEstimation` (Theorem 11, pp. 17–18): measuring
  `F_M⁻¹ |S_M(ω)⟩` (with `F_M = Cslib.Quantum.qft M`) achieves `distMul (x / M - ω) 1 ≤ 1 / M`
  with probability at least `8 / π²` for every `M ≥ 1` (weakening the `M > 2` hypothesis in
  the paper) and `distMul (x / M - ω) 1 ≤ k / M` with probability strictly greater than
  `1 - 1 / (2(k - 1))` for every `k ≥ 2`.
* `Cslib.Quantum.ampEstState`, `Cslib.Quantum.ampEstOutcome`, `Cslib.Quantum.ampEstValue`
  (`Est_Amp(A, χ, M)`, p. 18): applies `(F_M⁻¹ ⊗ I) Λ_M(Q) (F_M ⊗ I)` to `|0⟩ ⊗ A |x₀⟩`,
  measures the first register to get `y : ZMod M`, and outputs `ã = sin²(π y / M) ∈ [0, 1]`.
* `Cslib.Quantum.amplitudeEstimation`, `Cslib.Quantum.amplitudeEstimation_of_two_le`,
  `Cslib.Quantum.ampEstOutcome_eq_one_of_zero`, and
  `Cslib.Quantum.ampEstOutcome_eq_one_of_one` (Theorem 12, pp. 19–20): proves the error bound
  `|ã - a| ≤ 2π k √(a(1 - a)) / M + k² π² / M²` with probability at least `8 / π²` for `k = 1`
  and strictly greater than `1 - 1 / (2(k - 1))` for `k ≥ 2`, plus exact recovery `ã = 0` when
  `a = 0` and `ã = 1` when `a = 1` and `M` is even.

**Source mapping and scope.** All operators (`A`, `S_χ`, `Q`, `F_M`, `Λ_M(Q)`) are modeled as
`noncomputable` unitary matrices in `Matrix.unitaryGroup` acting on finite-dimensional
`EuclideanSpace ℂ`, matching `CslibFrontier.Algorithms.Quantum.PeriodFinding`; no gate-level
circuit decomposition, uniformity, or query-machine oracle count is claimed (so the "uses exactly
`M` evaluations of `f`" sentence in Theorem 12 is not formalized as a query-model theorem, though
`ctrlPow` directly applies `Q^{j.val}` for `0 ≤ j.val < M`). The paper's initial state `|0⟩` is
parameterized by an arbitrary basis element `x₀ : ι` without requiring `Zero ι`. Lemma 7,
Lemma 10, and Theorem 11 are proved without restricting angles to `[0, 2π]` or phases to `[0, 1)`,
and Theorem 11 (`k = 1`) and Theorem 12 hold for all `M ≥ 1` (`[NeZero M]`). Unknown-`a`
unbounded-loop `QSearch` (Theorem 3), exact derandomization (Theorem 4), and approximate/exact
counting (Theorems 13–18) are not formalized here; for unknown-count Grover search in the query
model see `CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch`.

## Main definitions

* `Cslib.Quantum.phaseFlip`: diagonal phase-flip unitary `S_χ` negating basis states with
  `χ x = true`.
* `Cslib.Quantum.goodComponent`, `Cslib.Quantum.badComponent`: orthogonal projections `|Ψ₁⟩`,
  `|Ψ₀⟩` onto the good and bad basis subspaces.
* `Cslib.Quantum.ampSuccessProb`: initial success probability `a = ‖Ψ₁‖²` of measuring `A |x₀⟩`.
* `Cslib.Quantum.ampAmpIterate`: the amplification iterate `Q = -A S_{x₀} A⁻¹ S_χ`.
* `Cslib.Quantum.ctrlPow`: controlled-power unitary `Λ_M(U)` on `ZMod M × ι`.
* `Cslib.Quantum.fourierPhaseState`: Fourier phase state `|S_M(ω)⟩` on `ZMod M`.
* `Cslib.Quantum.phaseEstOutcome`: measurement distribution of `F_M⁻¹ |S_M(ω)⟩`.
* `Cslib.Quantum.ampEstState`, `Cslib.Quantum.ampEstOutcome`, `Cslib.Quantum.ampEstValue`:
  final quantum state, first-register measurement `PMF`, and estimate `sin²(π y / M)` of
  `Est_Amp`.

## Main results

* `Cslib.Quantum.unitaryEquiv_ampAmpIterate_goodComponent`,
  `Cslib.Quantum.unitaryEquiv_ampAmpIterate_badComponent`: invariant-plane action (Lemma 1).
* `Cslib.Quantum.unitaryEquiv_ampAmpIterate_pow`,
  `Cslib.Quantum.measureProb_ampAmpIterate_pow`: closed-form `j`-step rotation and success
  probability `sin²((2j + 1) θ_a)` (eq. (8)).
* `Cslib.Quantum.amplitudeAmplification_quadratic_speedup`: success probability at least
  `max (1 - a) a` after `⌊π / (4 θ_a)⌋ ≤ π / (4 √a)` iterations (Theorem 2).
* `Cslib.Quantum.abs_sin_sq_sub_le`: `sin²` perturbation bound (Lemma 7).
* `Cslib.Quantum.norm_inner_fourierPhaseState_sq`: squared overlap `|⟨S_M(ω₀) | S_M(ω₁)⟩|²`
  (Lemma 10).
* `Cslib.Quantum.eight_div_pi_sq_le_phaseEstimation`,
  `Cslib.Quantum.one_sub_inv_lt_phaseEstimation`: phase estimation accuracy bounds (Theorem 11).
* `Cslib.Quantum.amplitudeEstimation`, `Cslib.Quantum.amplitudeEstimation_of_two_le`,
  `Cslib.Quantum.ampEstOutcome_eq_one_of_zero`, `Cslib.Quantum.ampEstOutcome_eq_one_of_one`:
  accuracy and certainty guarantees for `Est_Amp` (Theorem 12).

## References

* [G. Brassard, P. Høyer, M. Mosca, and A. Tapp, *Quantum Amplitude Amplification and
  Estimation*][BrassardHoyerMoscaTapp2002]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Real
open scoped Real

/-! ### Phase flip, subspace decomposition, and the amplification iterate -/

section Amplification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal **phase-flip unitary** `S_χ` negating basis states `|x⟩` with `χ x = true` and
fixing basis states with `χ x = false` ([BrassardHoyerMoscaTapp2002], §2, eq. (1), p. 5). -/
noncomputable def phaseFlip (χ : ι → Bool) : unitaryGroup ι ℂ :=
  ⟨Matrix.diagonal fun x => if χ x then (-1 : ℂ) else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    have h : (fun x => (if χ x then (-1 : ℂ) else 1) * star (if χ x then (-1 : ℂ) else 1)) =
        fun _ => (1 : ℂ) := by
      funext x
      cases χ x <;> simp
    simpa only [Pi.star_apply] using congrArg Matrix.diagonal h |>.trans diagonal_one⟩

@[simp] theorem phaseFlip_apply (χ : ι → Bool) (x y : ι) :
    (phaseFlip χ : Matrix ι ι ℂ) x y =
      if x = y then (if χ x then (-1 : ℂ) else 1) else 0 := by
  rfl

@[simp] theorem unitaryEquiv_phaseFlip_apply (χ : ι → Bool) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (unitaryEquiv (phaseFlip χ) ψ).ofLp x = if χ x then -ψ.ofLp x else ψ.ofLp x := by
  rw [unitaryEquiv_apply]
  change (Matrix.diagonal (fun y => if χ y then (-1 : ℂ) else 1) *ᵥ ψ.ofLp) x = _
  rw [mulVec_diagonal]
  cases χ x <;> simp

/-- Orthogonal projection `|Ψ₁⟩` of `ψ` onto the good subspace `{x | χ x = true}`
([BrassardHoyerMoscaTapp2002], §2, p. 5). -/
noncomputable def goodComponent (χ : ι → Bool) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x => if χ x then ψ.ofLp x else 0

/-- Orthogonal projection `|Ψ₀⟩` of `ψ` onto the bad subspace `{x | χ x = false}`
([BrassardHoyerMoscaTapp2002], §2, p. 5). -/
noncomputable def badComponent (χ : ι → Bool) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x => if χ x then 0 else ψ.ofLp x

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem goodComponent_apply (χ : ι → Bool) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (goodComponent χ ψ).ofLp x = if χ x then ψ.ofLp x else 0 := by
  rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem badComponent_apply (χ : ι → Bool) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (badComponent χ ψ).ofLp x = if χ x then 0 else ψ.ofLp x := by
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem goodComponent_add_badComponent (χ : ι → Bool) (ψ : EuclideanSpace ℂ ι) :
    goodComponent χ ψ + badComponent χ ψ = ψ := by
  ext x
  cases hx : χ x <;> simp [hx]

/-- The initial success probability `a = ⟨Ψ₁|Ψ₁⟩` of measuring a good state from `A |x₀⟩`
([BrassardHoyerMoscaTapp2002], §2, p. 5). -/
noncomputable def ampSuccessProb (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) : ℝ :=
  measureProb (unitaryEquiv A (ket x₀)) (univ.filter fun x => χ x = true)

theorem ampSuccessProb_eq_norm_sq (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) :
    ampSuccessProb A χ x₀ = ‖goodComponent χ (unitaryEquiv A (ket x₀))‖ ^ 2 := by
  rw [ampSuccessProb, measureProb, EuclideanSpace.norm_sq_eq, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  cases hx : χ x <;> simp [hx]

theorem norm_badComponent_sq (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) :
    ‖badComponent χ (unitaryEquiv A (ket x₀))‖ ^ 2 = 1 - ampSuccessProb A χ x₀ := by
  have hcompl := measureProb_compl (unitaryEquiv A (ket x₀)) (univ.filter fun x => χ x = true)
  rw [LinearIsometryEquiv.norm_map, norm_ket, one_pow] at hcompl
  rw [ampSuccessProb, ← hcompl, measureProb, EuclideanSpace.norm_sq_eq,
    show (univ.filter fun x : ι => χ x = true)ᶜ = univ.filter fun x : ι => ¬χ x = true by
      ext x
      simp,
    sum_filter]
  refine sum_congr rfl fun x _ => ?_
  cases hx : χ x <;> simp [hx]

theorem ampSuccessProb_mem_Icc (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) :
    0 ≤ ampSuccessProb A χ x₀ ∧ ampSuccessProb A χ x₀ ≤ 1 := by
  refine ⟨measureProb_nonneg _ _, ?_⟩
  linarith [norm_badComponent_sq A χ x₀, sq_nonneg ‖badComponent χ (unitaryEquiv A (ket x₀))‖]

/-- The **amplitude amplification iterate** `Q(A, χ) = -A S_{x₀} A⁻¹ S_χ` for an arbitrary
unitary `A`, predicate `χ`, and initial basis state `|x₀⟩`
([BrassardHoyerMoscaTapp2002], §2, eq. (1), p. 5). -/
noncomputable def ampAmpIterate (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) :
    unitaryGroup ι ℂ :=
  let U := A * phaseFlip (fun x => decide (x = x₀)) * star A * phaseFlip χ
  ⟨-(U : Matrix ι ι ℂ), by
    rw [mem_unitaryGroup_iff, star_neg, neg_mul_neg]
    exact mem_unitaryGroup_iff.mp U.property⟩

theorem coe_ampAmpIterate (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) :
    (ampAmpIterate A χ x₀ : Matrix ι ι ℂ) =
      -((A : Matrix ι ι ℂ) * (phaseFlip (fun x => decide (x = x₀)) : Matrix ι ι ℂ) *
        star (A : Matrix ι ι ℂ) * (phaseFlip χ : Matrix ι ι ℂ)) := by
  rfl

private theorem unitaryEquiv_reflect_state (A : unitaryGroup ι ℂ) (x₀ : ι)
    (φ : EuclideanSpace ℂ ι) :
    -unitaryEquiv (A * phaseFlip (fun x => decide (x = x₀)) * star A) φ =
      (2 * inner ℂ (unitaryEquiv A (ket x₀)) φ) • unitaryEquiv A (ket x₀) - φ := by
  have hS0 (v : EuclideanSpace ℂ ι) :
      unitaryEquiv (phaseFlip (fun x => decide (x = x₀))) v =
        v - (2 * inner ℂ (ket x₀) v) • ket x₀ := by
    ext x
    simp only [unitaryEquiv_phaseFlip_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ket_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Pi.star_apply, apply_ite, star_one, star_zero, mul_one, mul_zero, sum_ite_eq',
      mem_univ]
    by_cases hx : x = x₀
    · subst hx
      simp
      ring
    · simp [hx]
  have hAdjoint : unitaryEquiv (star A) φ = (unitaryEquiv A).symm φ := by
    apply (unitaryEquiv A).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← unitaryEquiv_mul]
    have hmul : A * star A = 1 := Subtype.ext (mem_unitaryGroup_iff.mp A.property)
    rw [hmul, unitaryEquiv_one]
  rw [unitaryEquiv_mul, unitaryEquiv_mul, hAdjoint, hS0, map_sub, _root_.map_smul,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.inner_map_eq_flip, neg_sub]

omit [DecidableEq ι] in
private theorem inner_good_bad (χ : ι → Bool) (ψ : EuclideanSpace ℂ ι) :
    inner ℂ (goodComponent χ ψ) (badComponent χ ψ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine sum_eq_zero fun x _ => ?_
  cases hx : χ x <;> simp [hx]

private theorem unitaryEquiv_ampAmpIterate_eq (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (φ : EuclideanSpace ℂ ι) :
    unitaryEquiv (ampAmpIterate A χ x₀) φ =
      -unitaryEquiv (A * phaseFlip (fun x => decide (x = x₀)) * star A)
        (unitaryEquiv (phaseFlip χ) φ) := by
  ext x
  rw [unitaryEquiv_apply, coe_ampAmpIterate, neg_mulVec, Pi.neg_apply, WithLp.ofLp_neg,
    Pi.neg_apply, unitaryEquiv_apply, unitaryEquiv_apply, mulVec_mulVec]
  rfl

/-- **Invariant-plane action on `|Ψ₁⟩`** ([BrassardHoyerMoscaTapp2002], §2, Lemma 1, pp. 5–6):
`Q |Ψ₁⟩ = (1 - 2a) |Ψ₁⟩ - 2a |Ψ₀⟩`. -/
theorem unitaryEquiv_ampAmpIterate_goodComponent (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) :
    let ψ := unitaryEquiv A (ket x₀)
    let a := ampSuccessProb A χ x₀
    unitaryEquiv (ampAmpIterate A χ x₀) (goodComponent χ ψ) =
      ((1 - 2 * a : ℝ) : ℂ) • goodComponent χ ψ - ((2 * a : ℝ) : ℂ) • badComponent χ ψ := by
  dsimp only
  set ψ := unitaryEquiv A (ket x₀)
  set g := goodComponent χ ψ
  set b := badComponent χ ψ
  have hflip : unitaryEquiv (phaseFlip χ) g = -g := by
    ext x
    cases hx : χ x <;> simp [g, hx]
  have hinner : inner ℂ ψ g = (ampSuccessProb A χ x₀ : ℂ) := by
    conv_lhs => rw [← goodComponent_add_badComponent χ ψ]
    change inner ℂ (g + b) g = _
    rw [inner_add_left, inner_self_eq_norm_sq_to_K, inner_eq_zero_symm.mp (inner_good_bad χ ψ),
      add_zero, ampSuccessProb_eq_norm_sq]
    simp [g, ψ]
  rw [unitaryEquiv_ampAmpIterate_eq, hflip, unitaryEquiv_reflect_state, inner_neg_right,
    hinner, sub_neg_eq_add]
  conv_lhs =>
    rw [show unitaryEquiv A (ket x₀) = g + b from (goodComponent_add_badComponent χ ψ).symm]
  ext x
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

/-- **Invariant-plane action on `|Ψ₀⟩`** ([BrassardHoyerMoscaTapp2002], §2, Lemma 1, pp. 5–6):
`Q |Ψ₀⟩ = 2(1 - a) |Ψ₁⟩ + (1 - 2a) |Ψ₀⟩`. -/
theorem unitaryEquiv_ampAmpIterate_badComponent (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) :
    let ψ := unitaryEquiv A (ket x₀)
    let a := ampSuccessProb A χ x₀
    unitaryEquiv (ampAmpIterate A χ x₀) (badComponent χ ψ) =
      ((2 * (1 - a) : ℝ) : ℂ) • goodComponent χ ψ + ((1 - 2 * a : ℝ) : ℂ) • badComponent χ ψ := by
  dsimp only
  set ψ := unitaryEquiv A (ket x₀)
  set g := goodComponent χ ψ
  set b := badComponent χ ψ
  have hflip : unitaryEquiv (phaseFlip χ) b = b := by
    ext x
    cases hx : χ x <;> simp [b, hx]
  have hinner : inner ℂ ψ b = ((1 - ampSuccessProb A χ x₀ : ℝ) : ℂ) := by
    conv_lhs => rw [← goodComponent_add_badComponent χ ψ]
    change inner ℂ (g + b) b = _
    rw [inner_add_left, inner_good_bad, zero_add, inner_self_eq_norm_sq_to_K, ← map_pow]
    exact congrArg Complex.ofReal (norm_badComponent_sq A χ x₀)
  rw [unitaryEquiv_ampAmpIterate_eq, hflip, unitaryEquiv_reflect_state, hinner]
  conv_lhs =>
    rw [show unitaryEquiv A (ket x₀) = g + b from (goodComponent_add_badComponent χ ψ).symm]
  ext x
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

private theorem sin_arcsin_sqrt {a : ℝ} (ha1 : a ≤ 1) :
    Real.sin (Real.arcsin (Real.sqrt a)) = Real.sqrt a :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr ha1)

private theorem cos_arcsin_sqrt {a : ℝ} (ha0 : 0 ≤ a) :
    Real.cos (Real.arcsin (Real.sqrt a)) = Real.sqrt (1 - a) := by
  rw [Real.cos_arcsin, Real.sq_sqrt ha0]

private theorem cos_sin_two_mul_arcsin_sqrt {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - 2 * a = Real.cos (2 * Real.arcsin (Real.sqrt a)) ∧
      2 * Real.sqrt a * Real.sqrt (1 - a) = Real.sin (2 * Real.arcsin (Real.sqrt a)) := by
  have hsin := sin_arcsin_sqrt ha1
  have hcos := cos_arcsin_sqrt ha0
  refine ⟨?_, by rw [Real.sin_two_mul, hsin, hcos]⟩
  rw [Real.cos_two_mul', hsin, hcos, Real.sq_sqrt ha0, Real.sq_sqrt (sub_nonneg.mpr ha1)]
  ring

private theorem ampAmpIterate_eq_of_zero (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (ha : ampSuccessProb A χ x₀ = 0) :
    goodComponent χ (unitaryEquiv A (ket x₀)) = 0 ∧
      unitaryEquiv (ampAmpIterate A χ x₀) (unitaryEquiv A (ket x₀)) =
        (1 : ℂ) • unitaryEquiv A (ket x₀) := by
  have hgood : goodComponent χ (unitaryEquiv A (ket x₀)) = 0 := by
    have h := ampSuccessProb_eq_norm_sq A χ x₀
    rw [ha] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  have hψ : unitaryEquiv A (ket x₀) = badComponent χ (unitaryEquiv A (ket x₀)) := by
    conv_lhs => rw [← goodComponent_add_badComponent χ (unitaryEquiv A (ket x₀)), hgood, zero_add]
  refine ⟨hgood, ?_⟩
  conv_lhs => rw [hψ]
  rw [unitaryEquiv_ampAmpIterate_badComponent]
  simp only [ha, sub_zero, mul_one, mul_zero, Complex.ofReal_ofNat, Complex.ofReal_one, hgood,
    smul_zero, zero_add, ← hψ]

private theorem ampAmpIterate_eq_of_one (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (ha : ampSuccessProb A χ x₀ = 1) :
    badComponent χ (unitaryEquiv A (ket x₀)) = 0 ∧
      unitaryEquiv (ampAmpIterate A χ x₀) (unitaryEquiv A (ket x₀)) =
        (-1 : ℂ) • unitaryEquiv A (ket x₀) := by
  have hbad : badComponent χ (unitaryEquiv A (ket x₀)) = 0 := by
    have h := norm_badComponent_sq A χ x₀
    rw [ha, sub_self] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have hψ : unitaryEquiv A (ket x₀) = goodComponent χ (unitaryEquiv A (ket x₀)) := by
    conv_lhs => rw [← goodComponent_add_badComponent χ (unitaryEquiv A (ket x₀)), hbad, add_zero]
  refine ⟨hbad, ?_⟩
  conv_lhs => rw [hψ]
  rw [unitaryEquiv_ampAmpIterate_goodComponent]
  simp only [ha, mul_one, hbad, smul_zero, sub_zero, ← hψ]
  norm_num

/-- The normalized eigenvectors `|Ψ_±⟩` of `Q` for `0 < a < 1`, indexed by `s ∈ {1, -1}`
([BrassardHoyerMoscaTapp2002], §2, eq. (3), p. 6). -/
private noncomputable def ampEigenvec (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) (s : ℝ) :
    EuclideanSpace ℂ ι :=
  let ψ := unitaryEquiv A (ket x₀)
  let a := ampSuccessProb A χ x₀
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    ((((Real.sqrt a)⁻¹ : ℝ) : ℂ) • goodComponent χ ψ +
      ((s : ℂ) * Complex.I * (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ)) • badComponent χ ψ)

private theorem inner_ampEigenvec (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (ha0 : 0 < ampSuccessProb A χ x₀) (ha1 : ampSuccessProb A χ x₀ < 1) (s₁ s₂ : ℝ) :
    inner ℂ (ampEigenvec A χ x₀ s₁) (ampEigenvec A χ x₀ s₂) = ((1 + s₁ * s₂ : ℝ) / 2 : ℂ) := by
  set a := ampSuccessProb A χ x₀
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hg : inner ℂ (goodComponent χ (unitaryEquiv A (ket x₀)))
      (goodComponent χ (unitaryEquiv A (ket x₀))) = (a : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← map_pow]
    exact congrArg Complex.ofReal (ampSuccessProb_eq_norm_sq A χ x₀).symm
  have hb : inner ℂ (badComponent χ (unitaryEquiv A (ket x₀)))
      (badComponent χ (unitaryEquiv A (ket x₀))) = ((1 - a : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← map_pow]
    exact congrArg Complex.ofReal (norm_badComponent_sq A χ x₀)
  have hgb : inner ℂ (goodComponent χ (unitaryEquiv A (ket x₀)))
      (badComponent χ (unitaryEquiv A (ket x₀))) = 0 := inner_good_bad χ _
  have hbg : inner ℂ (badComponent χ (unitaryEquiv A (ket x₀)))
      (goodComponent χ (unitaryEquiv A (ket x₀))) = 0 := inner_eq_zero_symm.mp hgb
  unfold ampEigenvec
  dsimp only
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    hg, hb, hgb, hbg, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, zero_add]
  have hinv (r : ℝ) (hr : 0 < r) :
      (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hr.le, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hr.ne', Complex.ofReal_one]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have ht1 : (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt a)⁻¹ : ℝ) : ℂ) * (a : ℂ)) = 1 := by
    rw [← mul_assoc]
    exact hinv a ha0
  have ht2 : (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ)) = 1 := by
    rw [← mul_assoc]
    exact hinv (1 - a) h1a
  have ht0 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
  rw [show ampSuccessProb A χ x₀ = a from rfl, ht1]
  have hmid : (s₁ : ℂ) * -Complex.I * (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) *
      ((s₂ : ℂ) * Complex.I * (((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ)) =
      (s₁ : ℂ) * (s₂ : ℂ) := by
    calc _ = ((s₁ : ℂ) * (s₂ : ℂ)) * (-Complex.I ^ 2) *
          ((((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (1 - a))⁻¹ : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ))) := by ring
      _ = (s₁ : ℂ) * (s₂ : ℂ) := by rw [ht2, Complex.I_sq]; ring
  rw [hmid, ← mul_assoc, ht0]
  push_cast
  ring

private theorem unitaryEquiv_ampEigenvec (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (ha0 : 0 < ampSuccessProb A χ x₀) (ha1 : ampSuccessProb A χ x₀ < 1) {s : ℝ} (hs : s ^ 2 = 1) :
    unitaryEquiv (ampAmpIterate A χ x₀) (ampEigenvec A χ x₀ s) =
      Complex.exp (2 * Real.pi * Complex.I *
          (s * Real.arcsin (Real.sqrt (ampSuccessProb A χ x₀)) / Real.pi)) •
        ampEigenvec A χ x₀ s := by
  set a := ampSuccessProb A χ x₀
  set θ := Real.arcsin (Real.sqrt a)
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  obtain ⟨hre, him⟩ := cos_sin_two_mul_arcsin_sqrt ha0.le ha1.le
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (s * θ / Real.pi)) =
      ((1 - 2 * a : ℝ) : ℂ) +
        (s : ℂ) * Complex.I * ((2 * Real.sqrt a * Real.sqrt (1 - a) : ℝ)) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show 2 * Real.pi * Complex.I * (s * θ / Real.pi) = ((s * (2 * θ) : ℝ) : ℂ) * Complex.I by
      push_cast
      field_simp [hpi], Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
      simp only [one_mul, neg_one_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_one,
        Complex.ofReal_neg, hre, him] <;> ring
  have hsa : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha0).ne'
  have hs1a : (Real.sqrt (1 - a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1a).ne'
  have ha_c : (a : ℂ) = (Real.sqrt a : ℂ) ^ 2 := by exact_mod_cast (Real.sq_sqrt ha0.le).symm
  have h1a_c : (1 - (a : ℂ)) = (Real.sqrt (1 - a) : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt h1a.le).symm
  have hc1 : ((1 - 2 * a : ℝ) : ℂ) * (Real.sqrt a : ℂ)⁻¹ +
      (s : ℂ) * Complex.I * (Real.sqrt (1 - a) : ℂ)⁻¹ * ((2 * (1 - a) : ℝ) : ℂ) =
      (((1 - 2 * a : ℝ) : ℂ) + (s : ℂ) * Complex.I *
        ((2 * Real.sqrt a * Real.sqrt (1 - a) : ℝ) : ℂ)) * (Real.sqrt a : ℂ)⁻¹ := by
    field_simp [hsa, hs1a]
    push_cast
    rw [h1a_c]
    ring
  have hc2 : -((Real.sqrt a : ℂ)⁻¹ * ((2 * a : ℝ) : ℂ)) +
      (s : ℂ) * Complex.I * (Real.sqrt (1 - a) : ℂ)⁻¹ * ((1 - 2 * a : ℝ) : ℂ) =
      (((1 - 2 * a : ℝ) : ℂ) + (s : ℂ) * Complex.I *
        ((2 * Real.sqrt a * Real.sqrt (1 - a) : ℝ) : ℂ)) *
        ((s : ℂ) * Complex.I * (Real.sqrt (1 - a) : ℂ)⁻¹) := by
    field_simp [hsa, hs1a]
    push_cast
    rw [ha_c]
    have hsc : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    linear_combination -2 * (Real.sqrt a : ℂ) ^ 2 * (Real.sqrt (1 - a) : ℂ) *
      (by rw [hsc, Complex.I_sq]; ring : (s : ℂ) ^ 2 * Complex.I ^ 2 + 1 = 0)
  simp only [ampEigenvec, _root_.map_smul, map_add,
    unitaryEquiv_ampAmpIterate_goodComponent, unitaryEquiv_ampAmpIterate_badComponent, hexp]
  ext x
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul, Complex.ofReal_inv]
  linear_combination ((Real.sqrt 2 : ℂ)⁻¹ *
      (goodComponent χ (unitaryEquiv A (ket x₀))).ofLp x) * hc1 +
    ((Real.sqrt 2 : ℂ)⁻¹ * (badComponent χ (unitaryEquiv A (ket x₀))).ofLp x) * hc2

private theorem state_eq_ampEigenvec (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (ha0 : 0 < ampSuccessProb A χ x₀) (ha1 : ampSuccessProb A χ x₀ < 1) :
    let θ := Real.arcsin (Real.sqrt (ampSuccessProb A χ x₀))
    unitaryEquiv A (ket x₀) =
      (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        (Complex.exp ((θ : ℂ) * Complex.I) • ampEigenvec A χ x₀ 1 -
          Complex.exp (-(θ : ℂ) * Complex.I) • ampEigenvec A χ x₀ (-1)) := by
  dsimp only
  set a := ampSuccessProb A χ x₀
  set θ := Real.arcsin (Real.sqrt a)
  have hsin : Real.sin θ = Real.sqrt a := sin_arcsin_sqrt ha1.le
  have hcos : Real.cos θ = Real.sqrt (1 - a) := cos_arcsin_sqrt ha0.le
  have hsa : (Real.sqrt a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha0).ne'
  have hs1a : (Real.sqrt (1 - a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr ha1)).ne'
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have he1 : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.sqrt (1 - a) : ℂ) + (Real.sqrt a : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I, hsin, hcos]
  have he2 : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.sqrt (1 - a) : ℂ) - (Real.sqrt a : ℂ) * Complex.I := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast
      ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hsin, hcos]
    push_cast
    ring
  conv_lhs => rw [← goodComponent_add_badComponent χ (unitaryEquiv A (ket x₀))]
  ext x
  simp only [ampEigenvec, he1, he2, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one,
    Complex.ofReal_neg, Complex.ofReal_inv]
  change _ + _ =
    (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹) *
      (((Real.sqrt (1 - a) : ℂ) + (Real.sqrt a : ℂ) * Complex.I) *
          ((Real.sqrt 2 : ℂ)⁻¹ *
            ((Real.sqrt a : ℂ)⁻¹ * (goodComponent χ (unitaryEquiv A (ket x₀))).ofLp x +
              1 * Complex.I * (Real.sqrt (1 - a) : ℂ)⁻¹ *
                (badComponent χ (unitaryEquiv A (ket x₀))).ofLp x)) -
        ((Real.sqrt (1 - a) : ℂ) - (Real.sqrt a : ℂ) * Complex.I) *
          ((Real.sqrt 2 : ℂ)⁻¹ *
            ((Real.sqrt a : ℂ)⁻¹ * (goodComponent χ (unitaryEquiv A (ket x₀))).ofLp x +
              -1 * Complex.I * (Real.sqrt (1 - a) : ℂ)⁻¹ *
                (badComponent χ (unitaryEquiv A (ket x₀))).ofLp x)))
  field_simp [hsa, hs1a, h2ne]
  rw [h2sq]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem unitaryEquiv_pow_of_eigenvector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : unitaryGroup κ ℂ} {φ : EuclideanSpace ℂ κ} {c : ℂ}
    (hφ : unitaryEquiv U φ = c • φ) (j : ℕ) :
    unitaryEquiv (U ^ j) φ = c ^ j • φ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', unitaryEquiv_mul, ih, _root_.map_smul, hφ, smul_smul, pow_succ', mul_comm]

private theorem unitaryEquiv_ampAmpIterate_pow_Ioo (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (ha0 : 0 < ampSuccessProb A χ x₀) (ha1 : ampSuccessProb A χ x₀ < 1) (j : ℕ) :
    let ψ := unitaryEquiv A (ket x₀)
    let a := ampSuccessProb A χ x₀
    let θ := Real.arcsin (Real.sqrt a)
    unitaryEquiv (ampAmpIterate A χ x₀ ^ j * A) (ket x₀) =
      ((Real.sin ((2 * j + 1) * θ) / Real.sqrt a : ℝ) : ℂ) • goodComponent χ ψ +
        ((Real.cos ((2 * j + 1) * θ) / Real.sqrt (1 - a) : ℝ) : ℂ) • badComponent χ ψ := by
  dsimp only
  set a := ampSuccessProb A χ x₀
  set θ := Real.arcsin (Real.sqrt a)
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hsin : Real.sin θ = Real.sqrt a := sin_arcsin_sqrt ha1.le
  have hcos : Real.cos θ = Real.sqrt (1 - a) := cos_arcsin_sqrt ha0.le
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hs1a : Real.sqrt (1 - a) ≠ 0 := (Real.sqrt_pos.mpr h1a).ne'
  induction j with
  | zero =>
    rw [pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, one_mul, hsin, hcos,
      div_self hsa, div_self hs1a, Complex.ofReal_one, one_smul, one_smul,
      goodComponent_add_badComponent]
  | succ j ih =>
    rw [pow_succ', mul_assoc, unitaryEquiv_mul, ih, map_add, _root_.map_smul, _root_.map_smul,
      unitaryEquiv_ampAmpIterate_goodComponent, unitaryEquiv_ampAmpIterate_badComponent]
    obtain ⟨hre, him⟩ := cos_sin_two_mul_arcsin_sqrt ha0.le ha1.le
    have harg : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * j + 1) * θ + 2 * θ := by
      push_cast
      ring
    have c1 : Real.sin ((2 * j + 1) * θ) / Real.sqrt a * (1 - 2 * a) +
        Real.cos ((2 * j + 1) * θ) / Real.sqrt (1 - a) * (2 * (1 - a)) =
        Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) / Real.sqrt a := by
      rw [harg, Real.sin_add, ← hre, ← him]
      field_simp [hsa, hs1a]
      linear_combination (2 * Real.cos ((2 * j + 1) * θ) * Real.sqrt a) *
        (Real.sq_sqrt h1a.le).symm
    have c2 : -(Real.sin ((2 * j + 1) * θ) / Real.sqrt a * (2 * a)) +
        Real.cos ((2 * j + 1) * θ) / Real.sqrt (1 - a) * (1 - 2 * a) =
        Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) / Real.sqrt (1 - a) := by
      rw [harg, Real.cos_add, ← hre, ← him]
      field_simp [hsa, hs1a]
      linear_combination (-2 * Real.sin ((2 * j + 1) * θ) * Real.sqrt (1 - a)) *
        (Real.sq_sqrt ha0.le).symm
    rw [← c1, ← c2]
    ext x
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- **Closed-form `j`-step rotation** ([BrassardHoyerMoscaTapp2002], §2, eq. (8), p. 7): after `j`
applications of `Q` to `A |x₀⟩`, the state is
`(sin((2j + 1) θ_a) / √a) |Ψ₁⟩ + (cos((2j + 1) θ_a) / √(1 - a)) |Ψ₀⟩`, where
`θ_a = arcsin √a`. Holds for all `a ∈ [0, 1]`, including the degenerate cases `a = 0` and
`a = 1`. -/
theorem unitaryEquiv_ampAmpIterate_pow (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) (j : ℕ) :
    let ψ := unitaryEquiv A (ket x₀)
    let a := ampSuccessProb A χ x₀
    let θ := Real.arcsin (Real.sqrt a)
    unitaryEquiv (ampAmpIterate A χ x₀ ^ j * A) (ket x₀) =
      ((Real.sin ((2 * j + 1) * θ) / Real.sqrt a : ℝ) : ℂ) • goodComponent χ ψ +
        ((Real.cos ((2 * j + 1) * θ) / Real.sqrt (1 - a) : ℝ) : ℂ) • badComponent χ ψ := by
  dsimp only
  obtain ⟨ha0, ha1⟩ := ampSuccessProb_mem_Icc A χ x₀
  rcases ha0.eq_or_lt with h0 | ha_pos
  · obtain ⟨hgood, heig⟩ := ampAmpIterate_eq_of_zero A χ x₀ h0.symm
    have hψ : badComponent χ (unitaryEquiv A (ket x₀)) = unitaryEquiv A (ket x₀) := by
      have := goodComponent_add_badComponent χ (unitaryEquiv A (ket x₀))
      rwa [hgood, zero_add] at this
    rw [unitaryEquiv_mul, unitaryEquiv_pow_of_eigenvector heig, one_pow, hgood, hψ, smul_zero,
      zero_add, ← h0]
    simp
  rcases ha1.eq_or_lt with h1 | ha_lt
  · obtain ⟨hbad, heig⟩ := ampAmpIterate_eq_of_one A χ x₀ h1
    have hψ : goodComponent χ (unitaryEquiv A (ket x₀)) = unitaryEquiv A (ket x₀) := by
      have := goodComponent_add_badComponent χ (unitaryEquiv A (ket x₀))
      rwa [hbad, add_zero] at this
    have hsinj : Real.sin ((2 * j + 1) * (Real.pi / 2)) = (-1 : ℝ) ^ j := by
      rw [show (2 * (j : ℝ) + 1) * (Real.pi / 2) = j * Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    rw [unitaryEquiv_mul, unitaryEquiv_pow_of_eigenvector heig, hbad, hψ, smul_zero, add_zero, h1,
      Real.sqrt_one, Real.arcsin_one, hsinj, div_one]
    simp
  · exact unitaryEquiv_ampAmpIterate_pow_Ioo A χ x₀ ha_pos ha_lt j

/-- **Success probability after `j` iterations** ([BrassardHoyerMoscaTapp2002], §2, p. 7):
measuring `Q^j A |x₀⟩` yields a good state with probability `sin²((2j + 1) θ_a)`. -/
theorem measureProb_ampAmpIterate_pow (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) (j : ℕ) :
    measureProb (unitaryEquiv (ampAmpIterate A χ x₀ ^ j * A) (ket x₀))
        (univ.filter fun x => χ x = true) =
      Real.sin ((2 * j + 1) * Real.arcsin (Real.sqrt (ampSuccessProb A χ x₀))) ^ 2 := by
  set a := ampSuccessProb A χ x₀
  set θ := Real.arcsin (Real.sqrt a)
  rw [unitaryEquiv_ampAmpIterate_pow, measureProb]
  have hterm : ∀ x ∈ univ.filter (fun x : ι => χ x = true),
      ‖(((Real.sin ((2 * j + 1) * θ) / Real.sqrt a : ℝ) : ℂ) •
          goodComponent χ (unitaryEquiv A (ket x₀)) +
        ((Real.cos ((2 * j + 1) * θ) / Real.sqrt (1 - a) : ℝ) : ℂ) •
          badComponent χ (unitaryEquiv A (ket x₀))).ofLp x‖ ^ 2 =
        (Real.sin ((2 * j + 1) * θ) / Real.sqrt a) ^ 2 *
          ‖(unitaryEquiv A (ket x₀)).ofLp x‖ ^ 2 := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      goodComponent_apply, badComponent_apply, hx, ite_true, mul_zero, add_zero, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [sum_congr rfl hterm, ← mul_sum, ← measureProb]
  change (Real.sin ((2 * j + 1) * θ) / Real.sqrt a) ^ 2 * a = _
  obtain ⟨ha0, _⟩ := ampSuccessProb_mem_Icc A χ x₀
  rcases ha0.eq_or_lt with h0 | hpos
  · have ha : a = 0 := h0.symm
    have hθ : θ = 0 := by simp [θ, ha]
    simp [ha, hθ]
  · rw [div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']

/-- **Quadratic speedup with known `a`** ([BrassardHoyerMoscaTapp2002], §2, Theorem 2, p. 7): if
`a > 0` and `m = ⌊π / (4 θ_a)⌋` where `θ_a = arcsin √a`, then measuring `Q^m A |x₀⟩` yields a good
state with probability at least `max (1 - a) a`, and `m ≤ π / (4 √a)`. -/
theorem amplitudeAmplification_quadratic_speedup (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (ha : 0 < ampSuccessProb A χ x₀) :
    let a := ampSuccessProb A χ x₀
    let m := ⌊Real.pi / (4 * Real.arcsin (Real.sqrt a))⌋₊
    max (1 - a) a ≤ measureProb (unitaryEquiv (ampAmpIterate A χ x₀ ^ m * A) (ket x₀))
        (univ.filter fun x => χ x = true) ∧
      (m : ℝ) ≤ Real.pi / (4 * Real.sqrt a) := by
  dsimp only
  set a := ampSuccessProb A χ x₀
  set θ := Real.arcsin (Real.sqrt a)
  set m := ⌊Real.pi / (4 * θ)⌋₊
  have ha1 : a ≤ 1 := (ampSuccessProb_mem_Icc A χ x₀).2
  have hsin : Real.sin θ = Real.sqrt a := sin_arcsin_sqrt ha1
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hm1 : (m : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hm2 : Real.pi / (4 * θ) < m + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_⟩
  · rw [measureProb_ampAmpIterate_pow]
    have h1a : 1 - a ≤ Real.sin ((2 * m + 1) * θ) ^ 2 := by
      set y := (2 * (m : ℝ) + 1) * θ
      have hm1' : (m : ℝ) * (4 * θ) ≤ Real.pi := (le_div_iff₀ (by positivity)).mp hm1
      have hm2' : Real.pi < ((m : ℝ) + 1) * (4 * θ) := (div_lt_iff₀ (by positivity)).mp hm2
      have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
        rw [← Real.sin_pi_div_two_sub]
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (show -(Real.pi / 2) ≤ Real.pi / 2 - y by dsimp [y]; linarith) hθpi
          (show Real.pi / 2 - y ≤ θ by dsimp [y]; linarith)
        have h2 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (show -(Real.pi / 2) ≤ -θ by linarith)
          (show Real.pi / 2 - y ≤ Real.pi / 2 by dsimp [y]; linarith)
          (show -θ ≤ Real.pi / 2 - y by dsimp [y]; linarith)
        rw [Real.sin_neg] at h2
        nlinarith
      rw [hsin, Real.sq_sqrt ha.le] at hcos
      nlinarith [Real.sin_sq_add_cos_sq y]
    refine max_le h1a ?_
    rcases le_or_gt a (1 / 2) with hle | hgt
    · linarith
    · have hθ4 : Real.pi / 4 < θ := by
        by_contra h
        push Not at h
        have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h
        rw [Real.sin_pi_div_four, hsin] at hs
        have hsq : a ≤ (Real.sqrt 2 / 2) ^ 2 := by
          rw [← Real.sq_sqrt ha.le]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
        rw [div_pow, Real.sq_sqrt zero_le_two] at hsq
        linarith
      have hm0 : m = 0 := Nat.floor_eq_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith))
      rw [hm0, Nat.cast_zero, mul_zero, zero_add, one_mul, hsin, Real.sq_sqrt ha.le]
  · calc (m : ℝ) ≤ Real.pi / (4 * θ) := hm1
      _ ≤ Real.pi / (4 * Real.sin θ) := by
        gcongr
        · rw [hsin]
          exact mul_pos four_pos (Real.sqrt_pos.mpr ha)
        · exact Real.sin_le hθ0.le
      _ = Real.pi / (4 * Real.sqrt a) := by rw [hsin]

end Amplification

/-! ### Phase estimation via the quantum Fourier transform -/

section PhaseEstimation

/-- **Sine-squared perturbation bound** ([BrassardHoyerMoscaTapp2002], §4, Lemma 7, p. 15): for
all real `θ, θ', ε` with `|θ' - θ| ≤ ε`,
`|sin² θ' - sin² θ| ≤ 2 ε √(sin² θ (1 - sin² θ)) + ε²`. -/
theorem abs_sin_sq_sub_le {θ θ' ε : ℝ} (h : |θ' - θ| ≤ ε) :
    |Real.sin θ' ^ 2 - Real.sin θ ^ 2| ≤
      2 * ε * Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) + ε ^ 2 := by
  set δ := θ' - θ
  have hθ' : θ' = θ + δ := by ring
  have hid : Real.sin (θ + δ) ^ 2 - Real.sin θ ^ 2 =
      Real.sin θ * Real.cos θ * Real.sin (2 * δ) + (1 - 2 * Real.sin θ ^ 2) * Real.sin δ ^ 2 := by
    rw [Real.sin_add, Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq δ, Real.sin_sq_add_cos_sq θ]
  have hsqrt : |Real.sin θ * Real.cos θ| = Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) := by
    rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
      ← mul_pow, Real.sqrt_sq_eq_abs]
  have h1 : |Real.sin θ * Real.cos θ * Real.sin (2 * δ)| ≤
      2 * ε * Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) := by
    rw [abs_mul, hsqrt]
    have hsd : |Real.sin (2 * δ)| ≤ 2 * ε :=
      (Real.abs_sin_le_abs).trans (by
        rw [abs_mul, abs_of_pos zero_lt_two]
        linarith)
    nlinarith [Real.sqrt_nonneg (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2))]
  have h2 : |(1 - 2 * Real.sin θ ^ 2) * Real.sin δ ^ 2| ≤ ε ^ 2 := by
    rw [abs_mul, abs_pow]
    have hcoeff : |1 - 2 * Real.sin θ ^ 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.sin_sq_le_one θ], by linarith [sq_nonneg (Real.sin θ)]⟩
    have hsd : |Real.sin δ| ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans h) 2
    nlinarith [sq_nonneg |Real.sin δ|]
  rw [hθ', hid]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- The **controlled-power unitary** `Λ_M(U)` on `ZMod M × ι`, sending `|j⟩ ⊗ |y⟩` to
`|j⟩ ⊗ U^{j.val} |y⟩` ([BrassardHoyerMoscaTapp2002], §4, eq. (14), p. 15). -/
noncomputable def ctrlPow {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : unitaryGroup (ZMod M × ι) ℂ :=
  ⟨Matrix.of fun p q =>
      if p.1 = q.1 then ((U ^ p.1.val : unitaryGroup ι ℂ) : Matrix ι ι ℂ) p.2 q.2 else 0, by
    rw [mem_unitaryGroup_iff]
    ext ⟨j₁, y₁⟩ ⟨j₂, y₂⟩
    simp only [Matrix.mul_apply, star_apply, of_apply, Matrix.one_apply, Prod.mk.injEq,
      Fintype.sum_prod_type]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [true_and]
      rw [Fintype.sum_eq_single j₁ (fun j hne => sum_eq_zero fun _ _ => by simp [hne.symm])]
      have hu := congrFun (congrFun (mem_unitaryGroup_iff.mp (U ^ j₁.val).property) y₁) y₂
      simpa only [Matrix.mul_apply, star_apply, Matrix.one_apply, ite_true] using hu
    · simp only [hj, false_and, ite_false]
      refine sum_eq_zero fun j _ => sum_eq_zero fun y _ => ?_
      by_cases h1 : j₁ = j
      · subst h1
        simp [Ne.symm hj]
      · simp [h1]⟩

theorem ctrlPow_apply {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (p q : ZMod M × ι) :
    (ctrlPow (M := M) U : Matrix (ZMod M × ι) (ZMod M × ι) ℂ) p q =
      if p.1 = q.1 then ((U ^ p.1.val : unitaryGroup ι ℂ) : Matrix ι ι ℂ) p.2 q.2 else 0 := by
  rfl

/-- The **Fourier phase state** `|S_M(ω)⟩ = M^{-1/2} ∑_{y ∈ ZMod M} e^{2πi ω y} |y⟩`
([BrassardHoyerMoscaTapp2002], §4, Definition 8, p. 16). -/
noncomputable def fourierPhaseState (M : ℕ) (ω : ℝ) : EuclideanSpace ℂ (ZMod M) :=
  WithLp.toLp 2 fun y =>
    (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * y.val)

@[simp] theorem fourierPhaseState_apply (M : ℕ) (ω : ℝ) (y : ZMod M) :
    (fourierPhaseState M ω).ofLp y =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ω * y.val) := by
  rfl

private theorem norm_exp_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * r)‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * r = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast
    ring, Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_two_pi_I_mul_sub_one_sq (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * r) - 1‖ ^ 2 = 4 * Real.sin (r * Real.pi) ^ 2 := by
  rw [show 2 * Real.pi * Complex.I * r = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast
    ring, Complex.exp_ofReal_mul_I, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.one_im]
  have hcos : Real.cos (2 * Real.pi * r) = 1 - 2 * Real.sin (r * Real.pi) ^ 2 := by
    rw [show 2 * Real.pi * r = 2 * (r * Real.pi) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (r * Real.pi)]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * r)]

theorem norm_fourierPhaseState (M : ℕ) [NeZero M] (ω : ℝ) : ‖fourierPhaseState M ω‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ y : ZMod M, ‖(fourierPhaseState M ω).ofLp y‖ ^ 2 = (M : ℝ)⁻¹ := fun y => by
    rw [fourierPhaseState_apply, norm_mul,
      show 2 * Real.pi * Complex.I * ω * y.val = 2 * Real.pi * Complex.I * ((ω * y.val : ℝ) : ℂ) by
        push_cast
        ring, norm_exp_two_pi_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [sum_congr rfl fun y _ => hterm y, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))]

private theorem inner_fourierPhaseState_eq_geom (M : ℕ) [NeZero M] (ω₀ ω₁ : ℝ) :
    inner ℂ (fourierPhaseState M ω₀) (fourierPhaseState M ω₁) =
      (M : ℂ)⁻¹ *
        ∑ j ∈ range M, Complex.exp (2 * Real.pi * Complex.I * (ω₁ - ω₀ - round (ω₁ - ω₀))) ^ j := by
  set n : ℤ := round (ω₁ - ω₀)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← ZMod.sum_range_natCast, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hval : ((j : ZMod M).val : ℕ) = j := ZMod.val_natCast_of_lt (mem_range.mp hj)
  simp only [Pi.star_apply, fourierPhaseState_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_ofNat, Complex.conj_I, map_natCast, hval]
  rw [mul_mul_mul_comm (((Real.sqrt M)⁻¹ : ℝ) : ℂ) _ (((Real.sqrt M)⁻¹ : ℝ) : ℂ) _,
    sqrt_inv_mul_sqrt_inv, ← Complex.exp_add, ← Complex.exp_natCast_mul]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n * j, ?_⟩
  push_cast
  ring

/-- **Squared overlap of Fourier phase states** ([BrassardHoyerMoscaTapp2002], §4, Lemma 10,
p. 16): writing `Δ = distMul (ω₁ - ω₀) 1`, `|⟨S_M(ω₀) | S_M(ω₁)⟩|²` is `1` when `Δ = 0` and
`sin²(M Δ π) / (M² sin²(Δ π))` otherwise. -/
theorem norm_inner_fourierPhaseState_sq (M : ℕ) [NeZero M] (ω₀ ω₁ : ℝ) :
    ‖inner ℂ (fourierPhaseState M ω₀) (fourierPhaseState M ω₁)‖ ^ 2 =
      if distMul (ω₁ - ω₀) 1 = 0 then 1
      else Real.sin (M * distMul (ω₁ - ω₀) 1 * Real.pi) ^ 2 /
        ((M : ℝ) ^ 2 * Real.sin (distMul (ω₁ - ω₀) 1 * Real.pi) ^ 2) := by
  set r : ℝ := ω₁ - ω₀ - round (ω₁ - ω₀)
  have hΔ : distMul (ω₁ - ω₀) 1 = |r| := by simp [distMul, r]
  have hΔ_half : |r| ≤ 1 / 2 := hΔ ▸ distMul_le_half zero_lt_one
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hsin_abs (c : ℝ) :
      Real.sin (c * r * Real.pi) ^ 2 = Real.sin (c * |r| * Real.pi) ^ 2 := by
    rcases le_or_gt 0 r with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, neg_mul, Real.sin_neg, neg_sq]
  rw [inner_fourierPhaseState_eq_geom]
  rw [show ((ω₁ : ℂ) - ω₀ - round (ω₁ - ω₀)) = (r : ℂ) by
    simp only [r]
    push_cast
    ring, norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow, hΔ]
  split_ifs with hr0
  · have hr : r = 0 := abs_eq_zero.mp hr0
    simp [hr, hMpos.ne']
  · have hr_pos : 0 < |r| := abs_pos.mpr fun h => hr0 (by simp [h])
    have hsin_pos : 0 < Real.sin (|r| * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hne : Complex.exp (2 * Real.pi * Complex.I * r) ≠ 1 := by
      intro heq
      have h0 := norm_exp_two_pi_I_mul_sub_one_sq r
      rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at h0
      have h1 := hsin_abs 1
      rw [one_mul, one_mul] at h1
      exact hsin_pos.ne' (sq_eq_zero_iff.mp (by linarith))
    rw [geom_sum_eq hne, norm_div, div_pow, ← Complex.exp_natCast_mul,
      show (M : ℂ) * (2 * Real.pi * Complex.I * r) = 2 * Real.pi * Complex.I * ((M * r : ℝ) : ℂ) by
        push_cast
        ring,
      norm_exp_two_pi_I_mul_sub_one_sq, norm_exp_two_pi_I_mul_sub_one_sq, hsin_abs M,
      show Real.sin (r * Real.pi) ^ 2 = Real.sin (|r| * Real.pi) ^ 2 by
        simpa only [one_mul] using hsin_abs 1]
    field_simp

private theorem zmod_qft_star_fourierPhaseState (M : ℕ) [NeZero M] (ω : ℝ) (x : ZMod M) :
    (unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x =
      inner ℂ (fourierPhaseState M ((x.val : ℝ) / M)) (fourierPhaseState M ω) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [unitaryEquiv_apply, mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine sum_congr rfl fun j _ => ?_
  change star ((qft M : Matrix (ZMod M) (ZMod M) ℂ) j x) * (fourierPhaseState M ω).ofLp j =
    (fourierPhaseState M ω).ofLp j * star ((fourierPhaseState M ((x.val : ℝ) / M)).ofLp j)
  rw [mul_comm (star _) _]
  congr 2
  rw [qft_apply_eq_exp, fourierPhaseState_apply, Complex.ofReal_inv, div_eq_inv_mul]
  congr 2
  push_cast
  field_simp [hM]

/-- The outcome distribution of measuring `F_M⁻¹ |S_M(ω)⟩` in the computational basis
([BrassardHoyerMoscaTapp2002], §4, Theorem 11, p. 17). -/
noncomputable def phaseEstOutcome (M : ℕ) [NeZero M] (ω : ℝ) : PMF (ZMod M) :=
  measure (unitaryEquiv (star (qft M)) (fourierPhaseState M ω))
    (by rw [LinearIsometryEquiv.norm_map, norm_fourierPhaseState])

private theorem phaseEstProb_eq (M : ℕ) [NeZero M] (ω : ℝ) (x : ZMod M) :
    ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x‖ ^ 2 =
      if distMul ((x.val : ℝ) / M - ω) 1 = 0 then 1
      else Real.sin (M * distMul ((x.val : ℝ) / M - ω) 1 * Real.pi) ^ 2 /
        ((M : ℝ) ^ 2 * Real.sin (distMul ((x.val : ℝ) / M - ω) 1 * Real.pi) ^ 2) := by
  rw [zmod_qft_star_fourierPhaseState, norm_inner_fourierPhaseState_sq,
    show ω - (x.val : ℝ) / M = -((x.val : ℝ) / M - ω) by ring, distMul_neg]

/-- Exact measurement probabilities of `F_M⁻¹ |S_M(ω)⟩`
([BrassardHoyerMoscaTapp2002], §4, Theorem 11, p. 17). -/
theorem phaseEstOutcome_apply (M : ℕ) [NeZero M] (ω : ℝ) (x : ZMod M) :
    phaseEstOutcome M ω x = ENNReal.ofReal
      (if distMul ((x.val : ℝ) / M - ω) 1 = 0 then 1
      else Real.sin (M * distMul ((x.val : ℝ) / M - ω) 1 * Real.pi) ^ 2 /
        ((M : ℝ) ^ 2 * Real.sin (distMul ((x.val : ℝ) / M - ω) 1 * Real.pi) ^ 2)) := by
  rw [phaseEstOutcome, measure_apply, phaseEstProb_eq]

private theorem phaseEstProb_le_inv_sq {M : ℕ} [NeZero M] {ω : ℝ} {x : ZMod M}
    (hΔ : distMul ((x.val : ℝ) / M - ω) 1 ≠ 0) :
    ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x‖ ^ 2 ≤
      1 / (2 * M * distMul ((x.val : ℝ) / M - ω) 1) ^ 2 := by
  set Δ := distMul ((x.val : ℝ) / M - ω) 1
  have hΔ0 : 0 < Δ := lt_of_le_of_ne distMul_nonneg (Ne.symm hΔ)
  have hΔh : Δ ≤ 1 / 2 := distMul_le_half zero_lt_one
  have hjordan : 2 * Δ ≤ Real.sin (Δ * Real.pi) := by
    have h := Real.mul_le_sin (x := Δ * Real.pi) (by positivity) (by nlinarith [Real.pi_pos])
    rwa [show 2 / Real.pi * (Δ * Real.pi) = 2 * Δ by field_simp] at h
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [phaseEstProb_eq, ite_eq_right hΔ]
  calc Real.sin (M * Δ * Real.pi) ^ 2 / ((M : ℝ) ^ 2 * Real.sin (Δ * Real.pi) ^ 2)
      ≤ 1 / ((M : ℝ) ^ 2 * Real.sin (Δ * Real.pi) ^ 2) := by
        gcongr
        exact Real.sin_sq_le_one _
    _ ≤ 1 / ((M : ℝ) ^ 2 * (2 * Δ) ^ 2) := by gcongr
    _ = 1 / (2 * M * Δ) ^ 2 := by ring

/-- Pointwise inverse-square tail bound in phase estimation
([BrassardHoyerMoscaTapp2002], §4, Theorem 11, p. 17). -/
theorem phaseEstimation_le_inv_sq {M : ℕ} [NeZero M] {ω : ℝ} {x : ZMod M}
    (hΔ : distMul ((x.val : ℝ) / M - ω) 1 ≠ 0) :
    phaseEstOutcome M ω x ≤ ENNReal.ofReal (1 / (2 * M * distMul ((x.val : ℝ) / M - ω) 1) ^ 2) :=
  ENNReal.ofReal_le_ofReal (phaseEstProb_le_inv_sq hΔ)

private theorem distMul_cast_zmod_sub_frac {M : ℕ} [NeZero M] (r : ℤ) (s : ℝ) :
    distMul ((((r : ZMod M).val : ℝ) / M) - ((r : ℝ) + s) / M) 1 ≤ |s| / M := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hdvd : (M : ℤ) ∣ (((r : ZMod M).val : ℤ) - r) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨q, hq⟩ := hdvd
  have hq' : (((r : ZMod M).val : ℝ) - (r : ℝ)) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
  refine (distMul_le_abs q).trans_eq ?_
  rw [show (((r : ZMod M).val : ℝ) / M) - ((r : ℝ) + s) / M - (q : ℝ) * 1 = -(s / M) by
    field_simp [hM0.ne']
    linarith, abs_neg, abs_div, abs_of_pos hM0]

private theorem distMul_cast_zmod_sub_eq_zero {M : ℕ} [NeZero M] (n : ℤ) :
    distMul ((((n : ZMod M).val : ℝ) / M) - (n : ℝ) / M) 1 = 0 := by
  have h := distMul_cast_zmod_sub_frac (M := M) n 0
  rw [add_zero, abs_zero, zero_div] at h
  exact le_antisymm h distMul_nonneg

private theorem phaseEstProb_eq_one_of_int {M : ℕ} [NeZero M] {ω : ℝ} (n : ℤ)
    (hω : (M : ℝ) * ω = n) :
    ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp (n : ZMod M)‖ ^ 2 = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [phaseEstProb_eq, show ω = (n : ℝ) / M by
    field_simp [hM0]
    linarith, distMul_cast_zmod_sub_eq_zero, ite_eq_left rfl]

private theorem eight_le_sin_sq_mul_inv_sq_half {s : ℝ} (hs0 : 0 < s) (hs_half : s ≤ 1 / 2) :
    8 ≤ Real.sin (Real.pi * s) ^ 2 * (1 / s ^ 2 + 1 / (1 - s) ^ 2) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  rcases le_or_gt s (1 / 5) with hs5 | hs5
  · have hcube := Real.sin_gt_sub_cube (show 0 < Real.pi * s by positivity)
    have hpi3 : Real.pi ^ 3 / 6 ≤ 6 := by nlinarith [sq_nonneg Real.pi]
    have hs2 : s ^ 2 ≤ 1 / 25 := by nlinarith
    have hsin : 2.9 * s ≤ Real.sin (Real.pi * s) := by
      have : Real.pi ^ 3 / 6 * s ^ 2 ≤ 6 / 25 := by nlinarith
      nlinarith [show (Real.pi * s) ^ 3 / 6 = s * (Real.pi ^ 3 / 6 * s ^ 2) by ring]
    have hdiv : 8 ≤ Real.sin (Real.pi * s) ^ 2 * (1 / s ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hs0)]
      nlinarith
    nlinarith [show (0 : ℝ) ≤ Real.sin (Real.pi * s) ^ 2 * (1 / (1 - s) ^ 2) by positivity]
  · set u := 1 / 2 - s
    set v := u ^ 2
    have hu0 : 0 ≤ u := by
      dsimp [u]
      linarith
    have hu3 : u ≤ 3 / 10 := by
      dsimp [u]
      linarith
    have hv0 : 0 ≤ v := sq_nonneg u
    have hv9 : v ≤ 9 / 100 := by
      dsimp [v]
      nlinarith
    have hcos : Real.sin (Real.pi * s) = Real.cos (Real.pi * u) := by
      rw [show Real.pi * s = Real.pi / 2 - Real.pi * u by
        dsimp [u]
        ring, Real.sin_pi_div_two_sub]
    have hcos_lb : 1 - 5 * v ≤ Real.cos (Real.pi * u) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi * u)
      have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith
      nlinarith [show (Real.pi * u) ^ 2 = Real.pi ^ 2 * v by ring]
    have hsin_sq : (1 - 5 * v) ^ 2 ≤ Real.sin (Real.pi * s) ^ 2 := by
      rw [hcos]
      exact pow_le_pow_left₀ (by linarith) hcos_lb 2
    have hfrac : 1 / s ^ 2 + 1 / (1 - s) ^ 2 = 8 * (1 + 4 * v) / (1 - 4 * v) ^ 2 := by
      rw [show s = 1 / 2 - u by
        dsimp [u]
        ring]
      have h1 : (1 / 2 - u) ^ 2 = (1 - 2 * u) ^ 2 / 4 := by ring
      have h2 : (1 - (1 / 2 - u)) ^ 2 = (1 + 2 * u) ^ 2 / 4 := by ring
      rw [show 1 - 4 * v = (1 - 2 * u) * (1 + 2 * u) by
        dsimp [v]
        ring, mul_pow, h1, h2, div_div_eq_mul_div, div_div_eq_mul_div]
      dsimp only [v]
      have ha : 1 - 2 * u ≠ 0 := by linarith
      have hb : 1 + 2 * u ≠ 0 := by linarith
      field_simp [ha, hb]
      ring
    have hpoly : (1 - 4 * v) ^ 2 ≤ (1 - 5 * v) ^ 2 * (1 + 4 * v) := by
      have hid : (1 - 5 * v) ^ 2 * (1 + 4 * v) - (1 - 4 * v) ^ 2 =
          v * ((10 * v - 9 / 10) ^ 2 + 13 * (9 / 100 - v) + 2 / 100) := by ring
      nlinarith [sq_nonneg (10 * v - 9 / 10)]
    calc 8 ≤ (1 - 5 * v) ^ 2 * (8 * (1 + 4 * v) / (1 - 4 * v) ^ 2) := by
          rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (by linarith))]
          linarith
      _ ≤ Real.sin (Real.pi * s) ^ 2 * (8 * (1 + 4 * v) / (1 - 4 * v) ^ 2) := by gcongr
      _ = Real.sin (Real.pi * s) ^ 2 * (1 / s ^ 2 + 1 / (1 - s) ^ 2) := by rw [hfrac]

private theorem eight_le_sin_sq_mul_inv_sq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    8 ≤ Real.sin (Real.pi * t) ^ 2 * (1 / t ^ 2 + 1 / (1 - t) ^ 2) := by
  rcases le_or_gt t (1 / 2) with h | h
  · exact eight_le_sin_sq_mul_inv_sq_half ht0 h
  · have hs := eight_le_sin_sq_mul_inv_sq_half (by linarith : 0 < 1 - t) (by linarith)
    rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub,
      show 1 - (1 - t) = t by ring, add_comm] at hs
    exact hs

private theorem phaseEstProb_ge_sinc_sq {M : ℕ} [NeZero M] {ω s : ℝ} {z : ℤ}
    (hω : (M : ℝ) * ω = z + s) (hs0 : 0 < |s|) (hs1 : |s| < 1) (hM2 : 2 ≤ M) :
    Real.sin (Real.pi * |s|) ^ 2 / (Real.pi * |s|) ^ 2 ≤
      ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp (z : ZMod M)‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hω' : ω = ((z : ℝ) + s) / M := by
    field_simp [hM0.ne']
    linarith
  have hdvd : (M : ℤ) ∣ (((z : ZMod M).val : ℤ) - z) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨q, hq⟩ := hdvd
  have hq' : (((z : ZMod M).val : ℝ) - (z : ℝ)) = (M : ℝ) * (q : ℝ) := by exact_mod_cast hq
  have hd : (((z : ZMod M).val : ℝ) / M) - ω = (q : ℝ) - s / M := by
    rw [hω']
    field_simp [hM0.ne']
    linarith
  have hΔ_eq : distMul ((((z : ZMod M).val : ℝ) / M) - ω) 1 = |s| / M := by
    refine le_antisymm (hω' ▸ distMul_cast_zmod_sub_frac z s) ?_
    rw [distMul, div_one, one_mul, hd]
    by_cases hkq : round ((q : ℝ) - s / M) = q
    · rw [hkq, show (q : ℝ) - s / M - q = -(s / M) by ring, abs_neg, abs_div, abs_of_pos hM0]
    · have h1 : (1 : ℝ) ≤ |(q : ℝ) - round ((q : ℝ) - s / M)| := by
        rw [← Int.cast_sub, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hkq))
      have htri : |(q : ℝ) - round ((q : ℝ) - s / M)| ≤
          |(q : ℝ) - s / M - round ((q : ℝ) - s / M)| + |s| / M := by
        calc |(q : ℝ) - round ((q : ℝ) - s / M)|
            = |((q : ℝ) - s / M - round ((q : ℝ) - s / M)) + s / M| := by ring_nf
          _ ≤ |(q : ℝ) - s / M - round ((q : ℝ) - s / M)| + |s / M| := abs_add_le _ _
          _ = |(q : ℝ) - s / M - round ((q : ℝ) - s / M)| + |s| / M := by
              rw [abs_div, abs_of_pos hM0]
      have hsm : |s| / M ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hM0 two_pos]
        linarith [show (2 : ℝ) ≤ M by exact_mod_cast hM2]
      linarith
  have hΔpos : 0 < |s| / M := div_pos hs0 hM0
  rw [phaseEstProb_eq, hΔ_eq, ite_eq_right hΔpos.ne',
    show (M : ℝ) * (|s| / M) * Real.pi = Real.pi * |s| by field_simp [hM0.ne']]
  have hsm_lt : |s| / M < 1 :=
    (div_lt_one hM0).mpr (hs1.trans_le (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ M))
  have hsin_pos : 0 < Real.sin (|s| / M * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hden : (M : ℝ) ^ 2 * Real.sin (|s| / M * Real.pi) ^ 2 ≤ (Real.pi * |s|) ^ 2 := by
    calc (M : ℝ) ^ 2 * Real.sin (|s| / M * Real.pi) ^ 2
        ≤ (M : ℝ) ^ 2 * (|s| / M * Real.pi) ^ 2 := by
          gcongr
          exact Real.sin_le (by positivity)
      _ = (Real.pi * |s|) ^ 2 := by field_simp [hM0.ne']
  gcongr

private theorem eight_div_pi_sq_le_one : (8 : ℝ) / Real.pi ^ 2 ≤ 1 := by
  rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
  nlinarith [Real.pi_gt_three]

private theorem eight_div_pi_sq_le_phaseEstProb_sum (M : ℕ) [NeZero M] (ω : ℝ) :
    8 / Real.pi ^ 2 ≤
      ∑ x ∈ univ.filter (fun x : ZMod M => distMul ((x.val : ℝ) / M - ω) 1 ≤ 1 / M),
        ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x‖ ^ 2 := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set p : ZMod M → ℝ := fun x => ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x‖ ^ 2
  set good := univ.filter (fun x : ZMod M => distMul ((x.val : ℝ) / M - ω) 1 ≤ 1 / M)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos M)) with hM1 | hM2
  · have hfilt : good = univ := by
      ext x
      simp only [good, mem_filter, mem_univ, true_and, iff_true, ← hM1, Nat.cast_one, div_one]
      linarith [distMul_le_half (x := (x.val : ℝ) - ω) zero_lt_one]
    rw [hfilt, show ∑ x : ZMod M, p x = 1 by
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map,
        norm_fourierPhaseState, one_pow]]
    exact eight_div_pi_sq_le_one
  by_cases hint : ∃ n : ℤ, (M : ℝ) * ω = n
  · obtain ⟨n, hn⟩ := hint
    have hmem : (n : ZMod M) ∈ good := by
      simp only [good, mem_filter, mem_univ, true_and]
      rw [show ω = (n : ℝ) / M by
        field_simp [hM0.ne']
        linarith, distMul_cast_zmod_sub_eq_zero]
      positivity
    exact eight_div_pi_sq_le_one.trans <| (phaseEstProb_eq_one_of_int n hn).symm.trans_le <|
      single_le_sum (f := p) (fun _ _ => sq_nonneg _) hmem
  · set r : ℤ := ⌊(M : ℝ) * ω⌋
    set t : ℝ := (M : ℝ) * ω - r
    have ht0 : 0 < t := lt_of_le_of_ne (sub_nonneg.mpr (Int.floor_le _))
      (fun h => hint ⟨r, by linarith⟩)
    have ht1 : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    have hne : (r : ZMod M) ≠ ((r + 1 : ℤ) : ZMod M) := by
      intro h
      rw [Int.cast_add, Int.cast_one, left_eq_add] at h
      have : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr (by omega)
      exact one_ne_zero h
    have hmem_of (z : ℤ) (s : ℝ) (hω : (M : ℝ) * ω = z + s) (hs : |s| ≤ 1) :
        (z : ZMod M) ∈ good := by
      have hω' : ω = ((z : ℝ) + s) / M := by
        field_simp [hM0.ne']
        linarith
      exact mem_filter.mpr ⟨mem_univ _,
        (hω' ▸ distMul_cast_zmod_sub_frac z s).trans (div_le_div_of_nonneg_right hs hM0.le)⟩
    have hsub : {(r : ZMod M), ((r + 1 : ℤ) : ZMod M)} ⊆ good := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨hmem_of r t (by dsimp [t]; ring) (by rw [abs_of_pos ht0]; exact ht1.le),
        hmem_of (r + 1) (t - 1) (by push_cast; dsimp [t]; ring)
          (by rw [abs_of_neg (by linarith)]; linarith)⟩
    have hp1 := phaseEstProb_ge_sinc_sq (M := M) (ω := ω) (z := r) (s := t)
      (by dsimp [t]; ring) (by rwa [abs_of_pos ht0]) (by rwa [abs_of_pos ht0]) hM2
    have hp2 := phaseEstProb_ge_sinc_sq (M := M) (ω := ω) (z := r + 1) (s := t - 1)
      (by push_cast; dsimp [t]; ring) (by rw [abs_of_neg (by linarith)]; linarith)
      (by rw [abs_of_neg (by linarith)]; linarith) hM2
    rw [abs_of_pos ht0] at hp1
    rw [abs_of_neg (by linarith), neg_sub] at hp2
    rw [show Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]] at hp2
    calc 8 / Real.pi ^ 2
        ≤ Real.sin (Real.pi * t) ^ 2 * (1 / t ^ 2 + 1 / (1 - t) ^ 2) / Real.pi ^ 2 := by
          gcongr
          exact eight_le_sin_sq_mul_inv_sq ht0 ht1
      _ = Real.sin (Real.pi * t) ^ 2 / (Real.pi * t) ^ 2 +
            Real.sin (Real.pi * t) ^ 2 / (Real.pi * (1 - t)) ^ 2 := by
          field_simp [Real.pi_ne_zero, ht0.ne', show 1 - t ≠ 0 by linarith]
      _ ≤ p (r : ZMod M) + p ((r + 1 : ℤ) : ZMod M) := add_le_add hp1 hp2
      _ = ∑ x ∈ {(r : ZMod M), ((r + 1 : ℤ) : ZMod M)}, p x := (sum_pair hne).symm
      _ ≤ ∑ x ∈ good, p x := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

private theorem phaseEst_bad_witness {M : ℕ} [NeZero M] {ω : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hint : ∀ n : ℤ, (M : ℝ) * ω ≠ n) {x : ZMod M}
    (hΔgt : (k : ℝ) / M < distMul ((x.val : ℝ) / M - ω) 1) :
    let r : ℤ := ⌊(M : ℝ) * ω⌋
    let p := ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x‖ ^ 2
    ∃ j ∈ Ico k M, p < 1 / (4 * (j : ℝ) ^ 2) ∧
      (x = ((r + j + 1 : ℤ) : ZMod M) ∨ x = ((r - j : ℤ) : ZMod M)) := by
  dsimp only
  set r : ℤ := ⌊(M : ℝ) * ω⌋
  set Δ := distMul ((x.val : ℝ) / M - ω) 1
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hrt0 : (r : ℝ) < (M : ℝ) * ω := lt_of_le_of_ne (Int.floor_le _) (fun h => hint r h.symm)
  have hrt1 : (M : ℝ) * ω < (r : ℝ) + 1 := Int.lt_floor_add_one _
  have hΔh : Δ ≤ 1 / 2 := distMul_le_half zero_lt_one
  have hΔ0 : 0 < Δ := lt_trans (by positivity) hΔgt
  have hkM : (k : ℝ) < M * Δ := by linarith [(div_lt_iff₀ hM0).mp hΔgt, mul_comm (M : ℝ) Δ]
  set u : ℤ := (x.val : ℤ) - round ((x.val : ℝ) / M - ω) * (M : ℤ)
  have hu_eq : x = (u : ZMod M) := by simp [u]
  have hu_abs : |(u : ℝ) - (M : ℝ) * ω| = M * Δ := by
    have hEq : (u : ℝ) - (M : ℝ) * ω =
        (M : ℝ) * (((x.val : ℝ) / M - ω) - round ((x.val : ℝ) / M - ω)) := by
      simp only [u]
      push_cast
      field_simp [hM0.ne']
      ring
    rw [hEq, abs_mul, abs_of_pos hM0]
    simp [Δ, distMul]
  obtain ⟨d, hkd, hdM, hor⟩ : ∃ d : ℤ, (k : ℝ) - 1 < (d : ℝ) ∧ (d : ℝ) < M * Δ ∧
      (u = r + d + 1 ∨ u = r - d) := by
    rcases le_or_gt ((M : ℝ) * ω) u with hge | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hu_abs
      refine ⟨u - r - 1, ?_, ?_, Or.inl (by omega)⟩
      all_goals
        push_cast
        linarith
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hu_abs
      refine ⟨r - u, ?_, ?_, Or.inr (by omega)⟩
      all_goals
        push_cast
        linarith
  have hkd_int : (k : ℤ) ≤ d := by
    have : (k : ℤ) - 1 < d := by exact_mod_cast hkd
    omega
  have hj_cast : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ d)
  have hj0 : (0 : ℝ) < d.toNat := by exact_mod_cast (by omega : 0 < d.toNat)
  refine ⟨d.toNat, mem_Ico.mpr ⟨by omega, by exact_mod_cast (by nlinarith : (d.toNat : ℝ) < M)⟩,
    (phaseEstProb_le_inv_sq hΔ0.ne').trans_lt ?_, ?_⟩
  · rw [show (4 : ℝ) * (d.toNat : ℝ) ^ 2 = (2 * (d.toNat : ℝ)) ^ 2 by ring,
      one_div_lt_one_div (by positivity) (by positivity),
      pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, hj_cast]
    linarith
  · rw [Int.toNat_of_nonneg (by omega : 0 ≤ d), hu_eq]
    rcases hor with h | h <;> simp [h]

private theorem phaseEstProb_bad_sum_lt (M : ℕ) [NeZero M] (ω : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ∑ x ∈ univ.filter (fun x : ZMod M => (k : ℝ) / M < distMul ((x.val : ℝ) / M - ω) 1),
      ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x‖ ^ 2 <
        1 / (2 * ((k : ℝ) - 1)) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  set p : ZMod M → ℝ := fun x => ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x‖ ^ 2
  set bad := univ.filter (fun x : ZMod M => (k : ℝ) / M < distMul ((x.val : ℝ) / M - ω) 1)
  have hp_nn : ∀ x, 0 ≤ p x := fun _ => sq_nonneg _
  rcases bad.eq_empty_or_nonempty with hemp | hne_bad
  · rw [hemp, sum_empty]
    positivity
  by_cases hint : ∃ n : ℤ, (M : ℝ) * ω = n
  · obtain ⟨n, hn⟩ := hint
    have hnot : (n : ZMod M) ∉ bad := by
      simp only [bad, mem_filter, mem_univ, true_and, not_lt]
      rw [show ω = (n : ℝ) / M by
        field_simp [hM0.ne']
        linarith, distMul_cast_zmod_sub_eq_zero]
      positivity
    have hsum1 : ∑ x : ZMod M, p x = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map,
        norm_fourierPhaseState, one_pow]
    have hle : ∑ x ∈ insert (n : ZMod M) bad, p x ≤ ∑ x : ZMod M, p x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hp_nn _
    have hp1 : p (n : ZMod M) = 1 := phaseEstProb_eq_one_of_int n hn
    rw [sum_insert hnot, hp1, hsum1] at hle
    have : ∑ x ∈ bad, p x = 0 := le_antisymm (by linarith) (sum_nonneg fun _ _ => hp_nn _)
    rw [this]
    positivity
  · set r : ℤ := ⌊(M : ℝ) * ω⌋
    let f₁ : ℕ → ZMod M := fun j => ((r + j + 1 : ℤ) : ZMod M)
    let f₂ : ℕ → ZMod M := fun j => ((r - j : ℤ) : ZMod M)
    let S₁ := (Ico k M).filter fun j => p (f₁ j) < 1 / (4 * (j : ℝ) ^ 2)
    let S₂ := (Ico k M).filter fun j => p (f₂ j) < 1 / (4 * (j : ℝ) ^ 2)
    have hcov : bad ⊆ S₁.image f₁ ∪ S₂.image f₂ := by
      intro x hx
      obtain ⟨j, hj, hlt, hor⟩ := phaseEst_bad_witness hk (not_exists.mp hint) (mem_filter.mp hx).2
      rw [mem_union, mem_image, mem_image]
      rcases hor with rfl | rfl
      · exact Or.inl ⟨j, mem_filter.mpr ⟨hj, hlt⟩, rfl⟩
      · exact Or.inr ⟨j, mem_filter.mpr ⟨hj, hlt⟩, rfl⟩
    have hmod_inj {a b : ℕ} (ha : a < M) (hb : b < M) (hab : (a : ZMod M) = (b : ZMod M)) :
        a = b := by
      have h := (ZMod.natCast_eq_natCast_iff' a b M).mp hab
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
    have hinj₁ : Set.InjOn f₁ S₁ := fun a ha b hb hab =>
      hmod_inj (mem_Ico.mp (mem_filter.mp ha).1).2 (mem_Ico.mp (mem_filter.mp hb).1).2 (by
        simp only [f₁, Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj,
          add_right_inj] at hab
        exact hab)
    have hinj₂ : Set.InjOn f₂ S₂ := fun a ha b hb hab =>
      hmod_inj (mem_Ico.mp (mem_filter.mp ha).1).2 (mem_Ico.mp (mem_filter.mp hb).1).2 (by
        simp only [f₂, Int.cast_sub, Int.cast_natCast, sub_right_inj] at hab
        exact hab)
    have hlt_sum : ∑ j ∈ S₁, p (f₁ j) + ∑ j ∈ S₂, p (f₂ j) <
        ∑ j ∈ S₁, (1 : ℝ) / (4 * (j : ℝ) ^ 2) + ∑ j ∈ S₂, (1 : ℝ) / (4 * (j : ℝ) ^ 2) := by
      obtain ⟨x₀, hx₀⟩ := hne_bad
      rcases mem_union.mp (hcov hx₀) with h1 | h2
      · obtain ⟨j₀, hj₀, _⟩ := mem_image.mp h1
        exact add_lt_add_of_lt_of_le
          (sum_lt_sum (fun j hj => (mem_filter.mp hj).2.le) ⟨j₀, hj₀, (mem_filter.mp hj₀).2⟩)
          (sum_le_sum fun j hj => (mem_filter.mp hj).2.le)
      · obtain ⟨j₀, hj₀, _⟩ := mem_image.mp h2
        exact add_lt_add_of_le_of_lt (sum_le_sum fun j hj => (mem_filter.mp hj).2.le)
          (sum_lt_sum (fun j hj => (mem_filter.mp hj).2.le) ⟨j₀, hj₀, (mem_filter.mp hj₀).2⟩)
    have hsub₁ := sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (1 : ℝ) / (4 * (j : ℝ) ^ 2))
      (filter_subset _ _ : S₁ ⊆ Ico k M) fun _ _ _ => by positivity
    have hsub₂ := sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (1 : ℝ) / (4 * (j : ℝ) ^ 2))
      (filter_subset _ _ : S₂ ⊆ Ico k M) fun _ _ _ => by positivity
    calc ∑ x ∈ bad, p x
        ≤ ∑ x ∈ S₁.image f₁ ∪ S₂.image f₂, p x :=
          sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => hp_nn _
      _ ≤ ∑ x ∈ S₁.image f₁, p x + ∑ x ∈ S₂.image f₂, p x := by
          have hunion := sum_union_inter (s₁ := S₁.image f₁) (s₂ := S₂.image f₂) (f := p)
          have hinter : 0 ≤ ∑ x ∈ S₁.image f₁ ∩ S₂.image f₂, p x := sum_nonneg fun _ _ => hp_nn _
          linarith
      _ = ∑ j ∈ S₁, p (f₁ j) + ∑ j ∈ S₂, p (f₂ j) := by rw [sum_image hinj₁, sum_image hinj₂]
      _ < 2 * ∑ j ∈ Ico k M, (1 : ℝ) / (4 * (j : ℝ) ^ 2) := by linarith
      _ = (1 / 2) * ∑ j ∈ Ico k M, (1 : ℝ) / (j : ℝ) ^ 2 := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j _ => by ring
      _ ≤ 1 / (2 * ((k : ℝ) - 1)) := by
          have htail := Finset.sum_Ico_inv_sq_le (a := k) (b := M) hk
          have hmul : (1 / 2 : ℝ) * (1 / ((k : ℝ) - 1)) = 1 / (2 * ((k : ℝ) - 1)) := by
            field_simp [hk1.ne']
          linarith

/-- **Phase estimation for `k = 1`** ([BrassardHoyerMoscaTapp2002], §4, Theorem 11, pp. 17–18):
for every `M ≥ 1` (`[NeZero M]`) and `ω : ℝ`, measuring `F_M⁻¹ |S_M(ω)⟩` yields `x` with
`distMul (x / M - ω) 1 ≤ 1 / M` with probability at least `8 / π²`. -/
theorem eight_div_pi_sq_le_phaseEstimation (M : ℕ) [NeZero M] (ω : ℝ) :
    ENNReal.ofReal (8 / Real.pi ^ 2) ≤
      (phaseEstOutcome M ω).toOuterMeasure {x | distMul ((x.val : ℝ) / M - ω) 1 ≤ 1 / M} := by
  classical
  let S := univ.filter (fun x : ZMod M => distMul ((x.val : ℝ) / M - ω) 1 ≤ 1 / M)
  have hS : (S : Set (ZMod M)) = {x | distMul ((x.val : ℝ) / M - ω) 1 ≤ 1 / M} := by
    ext x
    simp [S]
  rw [← hS, phaseEstOutcome, measure_toOuterMeasure_apply, measureProb]
  exact ENNReal.ofReal_le_ofReal (eight_div_pi_sq_le_phaseEstProb_sum M ω)

private theorem phaseEstProb_good_sum_gt {M : ℕ} [NeZero M] (ω : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    1 - 1 / (2 * ((k : ℝ) - 1)) <
      ∑ x ∈ univ.filter (fun x : ZMod M => distMul ((x.val : ℝ) / M - ω) 1 ≤ k / M),
        ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp x‖ ^ 2 := by
  let S := univ.filter (fun x : ZMod M => distMul ((x.val : ℝ) / M - ω) 1 ≤ k / M)
  have hcompl := measureProb_compl (unitaryEquiv (star (qft M)) (fourierPhaseState M ω)) S
  rw [LinearIsometryEquiv.norm_map, norm_fourierPhaseState, one_pow] at hcompl
  have hSc : Sᶜ =
      univ.filter (fun x : ZMod M => (k : ℝ) / M < distMul ((x.val : ℝ) / M - ω) 1) := by
    ext x
    simp [S, not_le]
  have hbad := phaseEstProb_bad_sum_lt M ω hk
  rw [← hSc, ← measureProb] at hbad
  change _ < measureProb _ S
  linarith

/-- **Phase estimation for `k ≥ 2`** ([BrassardHoyerMoscaTapp2002], §4, Theorem 11, pp. 17–18):
for every `M ≥ 1`, `ω : ℝ`, and `k ≥ 2`, measuring `F_M⁻¹ |S_M(ω)⟩` yields `x` with
`distMul (x / M - ω) 1 ≤ k / M` with probability strictly greater than `1 - 1 / (2(k - 1))`. -/
theorem one_sub_inv_lt_phaseEstimation (M : ℕ) [NeZero M] (ω : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    ENNReal.ofReal (1 - 1 / (2 * ((k : ℝ) - 1))) <
      (phaseEstOutcome M ω).toOuterMeasure {x | distMul ((x.val : ℝ) / M - ω) 1 ≤ k / M} := by
  classical
  let S := univ.filter (fun x : ZMod M => distMul ((x.val : ℝ) / M - ω) 1 ≤ k / M)
  have hS : (S : Set (ZMod M)) = {x | distMul ((x.val : ℝ) / M - ω) 1 ≤ k / M} := by
    ext x
    simp [S]
  rw [← hS, phaseEstOutcome, measure_toOuterMeasure_apply, measureProb]
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hhalf : 1 / (2 * ((k : ℝ) - 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [phaseEstProb_good_sum_gt (M := M) ω hk])).mpr
    (phaseEstProb_good_sum_gt (M := M) ω hk)

end PhaseEstimation

/-! ### Quantum amplitude estimation (`Est_Amp`) -/

section AmplitudeEstimation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The final joint quantum state `(F_M⁻¹ ⊗ I) Λ_M(Q) (F_M ⊗ I) |0⟩ ⊗ A |x₀⟩` of `Est_Amp`
([BrassardHoyerMoscaTapp2002], §4, p. 18, Figure 1). -/
noncomputable def ampEstState (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] : EuclideanSpace ℂ (ZMod M × ι) :=
  unitaryEquiv (onFirst (star (qft M)))
    (unitaryEquiv (ctrlPow (M := M) (ampAmpIterate A χ x₀))
      (unitaryEquiv (onFirst (qft M))
        (unitaryEquiv (onSecond A) (ket ((0 : ZMod M), x₀)))))

theorem norm_ampEstState (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) (M : ℕ) [NeZero M] :
    ‖ampEstState A χ x₀ M‖ = 1 := by
  simp only [ampEstState, LinearIsometryEquiv.norm_map, norm_ket]

/-- The first-register measurement distribution `PMF (ZMod M)` of `Est_Amp`
([BrassardHoyerMoscaTapp2002], §4, p. 18, step 5). -/
noncomputable def ampEstOutcome (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] : PMF (ZMod M) :=
  (measure (ampEstState A χ x₀ M) (norm_ampEstState A χ x₀ M)).map Prod.fst

/-- The classical post-processed amplitude estimate `ã = sin²(π y / M)` from measurement outcome
`y : ZMod M` ([BrassardHoyerMoscaTapp2002], §4, p. 18, step 6). -/
noncomputable def ampEstValue (M : ℕ) (y : ZMod M) : ℝ :=
  Real.sin (Real.pi * y.val / M) ^ 2

theorem ampEstValue_apply (M : ℕ) (y : ZMod M) :
    ampEstValue M y = Real.sin (Real.pi * y.val / M) ^ 2 := by
  rfl

theorem ampEstValue_mem_Icc (M : ℕ) (y : ZMod M) :
    0 ≤ ampEstValue M y ∧ ampEstValue M y ≤ 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

private theorem unitaryEquiv_onFirst_prodState {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (U : unitaryGroup α ℂ) (u : EuclideanSpace ℂ α)
    (v : EuclideanSpace ℂ β) :
    unitaryEquiv (onFirst U) (prodState u v) = prodState (unitaryEquiv U u) v := by
  ext p
  rw [unitaryEquiv_apply, coe_onFirst, kronecker_mulVec_prodState, prodState_apply,
    Matrix.one_mulVec, unitaryEquiv_apply]

private theorem phaseEstCircuit_eigenvector {M : ℕ} [NeZero M] {U : unitaryGroup ι ℂ}
    {φ : EuclideanSpace ℂ ι} {ω : ℝ}
    (hφ : unitaryEquiv U φ = Complex.exp (2 * Real.pi * Complex.I * ω) • φ) :
    unitaryEquiv (onFirst (star (qft M)))
      (unitaryEquiv (ctrlPow (M := M) U)
        (unitaryEquiv (onFirst (qft M)) (prodState (ket (0 : ZMod M)) φ))) =
      prodState (unitaryEquiv (star (qft M)) (fourierPhaseState M ω)) φ := by
  rw [unitaryEquiv_onFirst_prodState]
  have hq0 : unitaryEquiv (qft M) (ket (0 : ZMod M)) =
      WithLp.toLp 2 fun _ : ZMod M => (((Real.sqrt M)⁻¹ : ℝ) : ℂ) := by
    ext j
    rw [unitaryEquiv_apply, mulVec, dotProduct,
      Fintype.sum_eq_single 0 fun k hk => by simp [hk]]
    simp [qft_apply]
  have hctrl : unitaryEquiv (ctrlPow (M := M) U)
      (prodState (unitaryEquiv (qft M) (ket (0 : ZMod M))) φ) =
      prodState (fourierPhaseState M ω) φ := by
    ext ⟨j, y⟩
    rw [hq0, unitaryEquiv_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      Fintype.sum_eq_single j fun j' hj' =>
        sum_eq_zero fun _ _ => by simp [ctrlPow_apply, hj'.symm]]
    have hpow := congrFun (congrArg WithLp.ofLp (unitaryEquiv_pow_of_eigenvector hφ j.val)) y
    simp only [ctrlPow_apply, ite_true, prodState_apply, fourierPhaseState_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, unitaryEquiv_apply, mulVec, dotProduct,
      ← Complex.exp_natCast_mul] at hpow ⊢
    rw [show (∑ x : ι, ((U ^ j.val : unitaryGroup ι ℂ) : Matrix ι ι ℂ) y x *
          ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * φ.ofLp x)) =
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
          ∑ x : ι, ((U ^ j.val : unitaryGroup ι ℂ) : Matrix ι ι ℂ) y x * φ.ofLp x by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by ring, hpow, ← mul_assoc]
    congr 1
    congr 1
    congr 1
    ring
  rw [hctrl, unitaryEquiv_onFirst_prodState]

private theorem onSecond_ket_eq_prodState {M : ℕ} [NeZero M] (A : unitaryGroup ι ℂ) (x₀ : ι) :
    unitaryEquiv (onSecond A) (ket ((0 : ZMod M), x₀)) =
      prodState (ket (0 : ZMod M)) (unitaryEquiv A (ket x₀)) := by
  ext p
  rw [← prodState_ket, unitaryEquiv_apply, coe_onSecond, kronecker_mulVec_prodState,
    Matrix.one_mulVec, prodState_apply, unitaryEquiv_apply]

private theorem ampEstOutcome_eq_of_eigenvector (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (ω : ℝ)
    (heig : unitaryEquiv (ampAmpIterate A χ x₀) (unitaryEquiv A (ket x₀)) =
      Complex.exp (2 * Real.pi * Complex.I * ω) • unitaryEquiv A (ket x₀)) :
    ampEstOutcome A χ x₀ M = phaseEstOutcome M ω := by
  have hst : ampEstState A χ x₀ M =
      prodState (unitaryEquiv (star (qft M)) (fourierPhaseState M ω))
        (unitaryEquiv A (ket x₀)) := by
    rw [ampEstState, onSecond_ket_eq_prodState, phaseEstCircuit_eigenvector heig]
  ext y
  rw [ampEstOutcome, measure_map_fst_apply, hst, condState_prodState, norm_smul,
    LinearIsometryEquiv.norm_map, norm_ket, mul_one, phaseEstOutcome, measure_apply]

private theorem ampEstOutcome_eq_of_zero (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (ha : ampSuccessProb A χ x₀ = 0) :
    ampEstOutcome A χ x₀ M = phaseEstOutcome M 0 :=
  ampEstOutcome_eq_of_eigenvector A χ x₀ M 0 (by
    rw [(ampAmpIterate_eq_of_zero A χ x₀ ha).2]
    simp)

private theorem ampEstOutcome_eq_of_one (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (ha : ampSuccessProb A χ x₀ = 1) :
    ampEstOutcome A χ x₀ M = phaseEstOutcome M (1 / 2) :=
  ampEstOutcome_eq_of_eigenvector A χ x₀ M (1 / 2) (by
    rw [(ampAmpIterate_eq_of_one A χ x₀ ha).2,
      show 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast
        ring,
      Complex.exp_pi_mul_I])

private theorem ampEstOutcome_apply_of_Ioo (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (ha0 : 0 < ampSuccessProb A χ x₀) (ha1 : ampSuccessProb A χ x₀ < 1)
    (y : ZMod M) :
    let ω := Real.arcsin (Real.sqrt (ampSuccessProb A χ x₀)) / Real.pi
    ‖condState y (ampEstState A χ x₀ M)‖ ^ 2 =
      (‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω)).ofLp y‖ ^ 2 +
        ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M (-ω))).ofLp y‖ ^ 2) / 2 := by
  dsimp only
  set θ := Real.arcsin (Real.sqrt (ampSuccessProb A χ x₀))
  set ω := θ / Real.pi
  let L := unitaryEquiv (onFirst (star (qft M))) |>.toLinearMap.comp <|
    unitaryEquiv (ctrlPow (M := M) (ampAmpIterate A χ x₀)) |>.toLinearMap.comp <|
    unitaryEquiv (onFirst (qft M)) |>.toLinearMap
  have hps_smul (c : ℂ) (u : EuclideanSpace ℂ (ZMod M)) (v : EuclideanSpace ℂ ι) :
      prodState u (c • v) = c • prodState u v := by
    ext p
    simp [mul_left_comm]
  have hps_sub (u : EuclideanSpace ℂ (ZMod M)) (v₁ v₂ : EuclideanSpace ℂ ι) :
      prodState u (v₁ - v₂) = prodState u v₁ - prodState u v₂ := by
    ext p
    simp [mul_sub]
  have hL : ampEstState A χ x₀ M =
      (-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        (Complex.exp ((θ : ℂ) * Complex.I) •
            prodState (unitaryEquiv (star (qft M)) (fourierPhaseState M ω)) (ampEigenvec A χ x₀ 1) -
          Complex.exp (-(θ : ℂ) * Complex.I) •
            prodState (unitaryEquiv (star (qft M)) (fourierPhaseState M (-ω)))
              (ampEigenvec A χ x₀ (-1))) := by
    change L (unitaryEquiv (onSecond A) (ket ((0 : ZMod M), x₀))) = _
    rw [onSecond_ket_eq_prodState, state_eq_ampEigenvec A χ x₀ ha0 ha1, hps_smul, hps_sub,
      hps_smul, hps_smul, map_smul, map_sub, map_smul, map_smul]
    have hL_eig (s : ℝ) (hs : s ^ 2 = 1) (ωs : ℝ)
        (hωs : (ωs : ℂ) = (s : ℂ) * (θ : ℂ) / (Real.pi : ℂ)) :
        L (prodState (ket (0 : ZMod M)) (ampEigenvec A χ x₀ s)) =
          prodState (unitaryEquiv (star (qft M)) (fourierPhaseState M ωs))
            (ampEigenvec A χ x₀ s) := by
      have he := unitaryEquiv_ampEigenvec A χ x₀ ha0 ha1 hs
      rw [← hωs] at he
      simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearIsometryEquiv.coe_toLinearEquiv] using
        phaseEstCircuit_eigenvector (M := M) he
    rw [hL_eig 1 (by norm_num) ω (by simp [ω]),
      hL_eig (-1) (by norm_num) (-ω) (by simp [ω, neg_div])]
  have hnorm (s : ℝ) (hs : s ^ 2 = 1) : ‖ampEigenvec A χ x₀ s‖ ^ 2 = 1 := by
    have h := inner_ampEigenvec A χ x₀ ha0 ha1 s s
    rw [inner_self_eq_norm_sq_to_K, ← map_pow, ← sq, hs] at h
    exact Complex.ofReal_injective (h.trans (by norm_num))
  have hc1 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hc2 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast
      ring, Complex.norm_exp_ofReal_mul_I]
  have hpre : ‖-Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  rw [hL, map_smul, map_sub, map_smul, map_smul, condState_prodState, condState_prodState,
    smul_smul, smul_smul, norm_smul, mul_pow, hpre, @norm_sub_sq ℂ, norm_smul, norm_smul, mul_pow,
    mul_pow, inner_smul_left, inner_smul_right, inner_ampEigenvec A χ x₀ ha0 ha1 1 (-1),
    hnorm 1 (by norm_num), hnorm (-1) (by norm_num)]
  simp only [mul_one, norm_mul, hc1, hc2, one_mul, mul_neg, add_neg_cancel, Complex.ofReal_zero,
    zero_div, mul_zero, map_zero, sub_zero, one_div_mul_eq_div]

private theorem ampEstValue_err_of_distMul_le {M : ℕ} [NeZero M] {θ : ℝ} {k : ℕ} {s : ℝ}
    (hs : s ^ 2 = 1) {y : ZMod M}
    (hd : distMul ((y.val : ℝ) / M - s * (θ / Real.pi)) 1 ≤ k / M) :
    |ampEstValue M y - Real.sin θ ^ 2| ≤
      2 * Real.pi * k * Real.sqrt (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2)) / M +
        (k : ℝ) ^ 2 * Real.pi ^ 2 / M ^ 2 := by
  set z := round ((y.val : ℝ) / M - s * (θ / Real.pi))
  have hpow2 : ((-1 : ℝ) ^ z) ^ 2 = 1 := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
    norm_num
  have hsin' : Real.sin (s * (Real.pi * y.val / M - z * Real.pi)) ^ 2 = ampEstValue M y := by
    rw [ampEstValue_apply]
    rcases sq_eq_one_iff.mp hs with rfl | rfl
    · rw [one_mul, Real.sin_sub_int_mul_pi, mul_pow, hpow2, one_mul]
    · rw [neg_one_mul, Real.sin_neg, neg_sq, Real.sin_sub_int_mul_pi, mul_pow, hpow2, one_mul]
  have hdiff : |s * (Real.pi * y.val / M - z * Real.pi) - θ| ≤ Real.pi * k / M := by
    have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    rw [distMul, div_one, one_mul] at hd
    have habs_s : |s| = 1 := by
      rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
    have heq : s * (Real.pi * y.val / M - z * Real.pi) - θ =
        s * Real.pi * ((y.val : ℝ) / M - s * (θ / Real.pi) - z) := by
      field_simp [Real.pi_ne_zero, hM0.ne']
      linear_combination θ * (M : ℝ) * hs
    rw [heq, abs_mul, abs_mul, habs_s, one_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |(y.val : ℝ) / M - s * (θ / Real.pi) - z|
        ≤ Real.pi * (k / M) := by gcongr
      _ = Real.pi * k / M := by ring
  rw [← hsin']
  exact (abs_sin_sq_sub_le hdiff).trans_eq (by ring)

private theorem ampEstOutcome_measure_eq_ofReal (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (S : Finset (ZMod M)) :
    (ampEstOutcome A χ x₀ M).toOuterMeasure (S : Set (ZMod M)) =
      ENNReal.ofReal (∑ y ∈ S, ‖condState y (ampEstState A χ x₀ M)‖ ^ 2) := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    show ∑ x : ZMod M, (S : Set (ZMod M)).indicator (ampEstOutcome A χ x₀ M) x =
        ∑ y ∈ S, ampEstOutcome A χ x₀ M y by
      rw [← sum_subset (subset_univ S) fun y _ hy => Set.indicator_of_notMem hy _]
      exact sum_congr rfl fun y hy => Set.indicator_of_mem hy _]
  exact sum_congr rfl fun y _ => by rw [ampEstOutcome, measure_map_fst_apply]

private theorem ampEstOutcome_sum_ge (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (S : Finset (ZMod M)) :
    let ω := Real.arcsin (Real.sqrt (ampSuccessProb A χ x₀)) / Real.pi
    let q : ℝ → ℝ := fun ω' =>
      ∑ y ∈ S, ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω')).ofLp y‖ ^ 2
    min (q ω) (q (-ω)) ≤ ∑ y ∈ S, ‖condState y (ampEstState A χ x₀ M)‖ ^ 2 := by
  dsimp only
  set a := ampSuccessProb A χ x₀
  set θ := Real.arcsin (Real.sqrt a)
  have hEq (ω' : ℝ) (h : ampEstOutcome A χ x₀ M = phaseEstOutcome M ω') :
      ∑ y ∈ S, ‖condState y (ampEstState A χ x₀ M)‖ ^ 2 =
        ∑ y ∈ S, ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M ω')).ofLp y‖ ^ 2 := by
    refine sum_congr rfl fun y _ => ?_
    have hy := congrFun (congrArg DFunLike.coe h) y
    rw [ampEstOutcome, measure_map_fst_apply, phaseEstOutcome, measure_apply] at hy
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hy
  obtain ⟨ha0, ha1⟩ := ampSuccessProb_mem_Icc A χ x₀
  rcases ha0.eq_or_lt with h0 | ha_pos
  · rw [hEq 0 (ampEstOutcome_eq_of_zero A χ x₀ M h0.symm),
      show θ / Real.pi = 0 by simp [θ, a, ← h0]]
    exact min_le_left _ _
  rcases ha1.eq_or_lt with h1 | ha_lt
  · rw [hEq (1 / 2) (ampEstOutcome_eq_of_one A χ x₀ M h1),
      show θ / Real.pi = 1 / 2 by
        rw [show θ = Real.pi / 2 by simp [θ, a, h1]]
        field_simp]
    exact min_le_left _ _
  · rw [sum_congr rfl fun y _ => ampEstOutcome_apply_of_Ioo A χ x₀ M ha_pos ha_lt y, ← sum_div,
      sum_add_distrib]
    linarith [min_le_left (∑ y ∈ S, ‖(unitaryEquiv (star (qft M))
        (fourierPhaseState M (θ / Real.pi))).ofLp y‖ ^ 2)
      (∑ y ∈ S, ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M (-(θ / Real.pi)))).ofLp y‖ ^ 2),
      min_le_right (∑ y ∈ S, ‖(unitaryEquiv (star (qft M))
        (fourierPhaseState M (θ / Real.pi))).ofLp y‖ ^ 2)
      (∑ y ∈ S, ‖(unitaryEquiv (star (qft M)) (fourierPhaseState M (-(θ / Real.pi)))).ofLp y‖ ^ 2)]

private theorem ampEst_filter_subset (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (k : ℕ) {s : ℝ} (hs : s ^ 2 = 1) :
    let a := ampSuccessProb A χ x₀
    let ω := Real.arcsin (Real.sqrt a) / Real.pi
    univ.filter (fun y : ZMod M => distMul ((y.val : ℝ) / M - s * ω) 1 ≤ k / M) ⊆
      univ.filter (fun y : ZMod M => |ampEstValue M y - a| ≤
        2 * Real.pi * k * Real.sqrt (a * (1 - a)) / M + (k : ℝ) ^ 2 * Real.pi ^ 2 / M ^ 2) := by
  classical
  dsimp only
  obtain ⟨ha0, ha1⟩ := ampSuccessProb_mem_Icc A χ x₀
  have hsin : Real.sin (Real.arcsin (Real.sqrt (ampSuccessProb A χ x₀))) ^ 2 =
      ampSuccessProb A χ x₀ := by rw [sin_arcsin_sqrt ha1, Real.sq_sqrt ha0]
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  rw [← hsin]
  exact ampEstValue_err_of_distMul_le hs hy

/-- **Quantum amplitude estimation (`k = 1`)** ([BrassardHoyerMoscaTapp2002], §4, Theorem 12,
pp. 19–20): `Est_Amp(A, χ, M)` outputs `ã = ampEstValue M y ∈ [0, 1]` satisfying
`|ã - a| ≤ 2π √(a(1 - a)) / M + π² / M²` with probability at least `8 / π²`. -/
theorem amplitudeEstimation (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι) (M : ℕ) [NeZero M] :
    let a := ampSuccessProb A χ x₀
    ENNReal.ofReal (8 / Real.pi ^ 2) ≤
      (ampEstOutcome A χ x₀ M).toOuterMeasure
        {y | |ampEstValue M y - a| ≤
          2 * Real.pi * Real.sqrt (a * (1 - a)) / M + Real.pi ^ 2 / M ^ 2} := by
  classical
  dsimp only
  set a := ampSuccessProb A χ x₀
  set S : Finset (ZMod M) := univ.filter fun y =>
    |ampEstValue M y - a| ≤
      2 * Real.pi * (1 : ℕ) * Real.sqrt (a * (1 - a)) / M +
        ((1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / M ^ 2
  have hS : (S : Set (ZMod M)) =
      {y | |ampEstValue M y - a| ≤
        2 * Real.pi * Real.sqrt (a * (1 - a)) / M + Real.pi ^ 2 / M ^ 2} := by
    ext y
    simp [S]
  have hω (s : ℝ) (hs : s ^ 2 = 1) :
      8 / Real.pi ^ 2 ≤ ∑ y ∈ S,
        ‖(unitaryEquiv (star (qft M))
          (fourierPhaseState M (s * (Real.arcsin (Real.sqrt a) / Real.pi)))).ofLp y‖ ^ 2 := by
    have hsub := ampEst_filter_subset A χ x₀ M 1 hs
    rw [show ((1 : ℕ) : ℝ) / M = 1 / M by simp] at hsub
    exact (eight_div_pi_sq_le_phaseEstProb_sum M _).trans <|
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  rw [← hS, ampEstOutcome_measure_eq_ofReal]
  exact ENNReal.ofReal_le_ofReal <| (le_min (by simpa using hω 1 (by norm_num))
    (by simpa using hω (-1) (by norm_num))).trans (ampEstOutcome_sum_ge A χ x₀ M S)

/-- **Quantum amplitude estimation (`k ≥ 2`)** ([BrassardHoyerMoscaTapp2002], §4, Theorem 12,
pp. 19–20): for every integer `k ≥ 2`, `Est_Amp(A, χ, M)` outputs `ã = ampEstValue M y ∈ [0, 1]`
satisfying `|ã - a| ≤ 2π k √(a(1 - a)) / M + k² π² / M²` with probability strictly greater than
`1 - 1 / (2(k - 1))`. -/
theorem amplitudeEstimation_of_two_le (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] {k : ℕ} (hk : 2 ≤ k) :
    let a := ampSuccessProb A χ x₀
    ENNReal.ofReal (1 - 1 / (2 * ((k : ℝ) - 1))) <
      (ampEstOutcome A χ x₀ M).toOuterMeasure
        {y | |ampEstValue M y - a| ≤
          2 * Real.pi * k * Real.sqrt (a * (1 - a)) / M +
            (k : ℝ) ^ 2 * Real.pi ^ 2 / M ^ 2} := by
  classical
  dsimp only
  set a := ampSuccessProb A χ x₀
  set S : Finset (ZMod M) := univ.filter fun y =>
    |ampEstValue M y - a| ≤
      2 * Real.pi * k * Real.sqrt (a * (1 - a)) / M + (k : ℝ) ^ 2 * Real.pi ^ 2 / M ^ 2
  have hS : (S : Set (ZMod M)) =
      {y | |ampEstValue M y - a| ≤
        2 * Real.pi * k * Real.sqrt (a * (1 - a)) / M + (k : ℝ) ^ 2 * Real.pi ^ 2 / M ^ 2} := by
    ext y
    simp [S]
  have hω (s : ℝ) (hs : s ^ 2 = 1) :
      1 - 1 / (2 * ((k : ℝ) - 1)) < ∑ y ∈ S,
        ‖(unitaryEquiv (star (qft M))
          (fourierPhaseState M (s * (Real.arcsin (Real.sqrt a) / Real.pi)))).ofLp y‖ ^ 2 :=
    (phaseEstProb_good_sum_gt _ hk).trans_le <|
      sum_le_sum_of_subset_of_nonneg (ampEst_filter_subset A χ x₀ M k hs) fun _ _ _ => sq_nonneg _
  have hlt := (lt_min (by simpa only [one_mul] using hω 1 (by norm_num))
    (by simpa only [neg_one_mul] using hω (-1) (by norm_num))).trans_le
      (ampEstOutcome_sum_ge A χ x₀ M S)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hhalf : 1 / (2 * ((k : ℝ) - 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]
    linarith
  rw [← hS, ampEstOutcome_measure_eq_ofReal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt

/-- **Exactness at `a = 0`** ([BrassardHoyerMoscaTapp2002], §4, Theorem 12, p. 19): if `a = 0`,
then `Est_Amp(A, χ, M)` measures `y = 0` with probability `1` and outputs `ã = 0`. -/
theorem ampEstOutcome_eq_one_of_zero (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (ha : ampSuccessProb A χ x₀ = 0) :
    ampEstOutcome A χ x₀ M 0 = 1 ∧ ampEstValue M 0 = 0 := by
  refine ⟨?_, by simp [ampEstValue]⟩
  rw [ampEstOutcome_eq_of_zero A χ x₀ M ha, phaseEstOutcome_apply,
    show distMul (((0 : ZMod M).val : ℝ) / M - 0) 1 = 0 by simp [distMul], ite_eq_left rfl,
    ENNReal.ofReal_one]

/-- **Exactness at `a = 1` for even `M`** ([BrassardHoyerMoscaTapp2002], §4, Theorem 12, p. 19):
if `a = 1` and `M` is even, then `Est_Amp(A, χ, M)` measures `y = M / 2` with probability `1` and
outputs `ã = 1`. -/
theorem ampEstOutcome_eq_one_of_one (A : unitaryGroup ι ℂ) (χ : ι → Bool) (x₀ : ι)
    (M : ℕ) [NeZero M] (ha : ampSuccessProb A χ x₀ = 1) (hM : Even M) :
    ampEstOutcome A χ x₀ M ((M / 2 : ℕ) : ZMod M) = 1 ∧
      ampEstValue M ((M / 2 : ℕ) : ZMod M) = 1 := by
  obtain ⟨r, rfl⟩ := hM
  have hr : 0 < r := by
    have := NeZero.pos (r + r)
    omega
  have hhalf : (r + r) / 2 = r := by omega
  have hval : ((r : ZMod (r + r)).val : ℕ) = r := ZMod.val_natCast_of_lt (by omega)
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  refine ⟨?_, ?_⟩
  · rw [ampEstOutcome_eq_of_one A χ x₀ (r + r) ha, phaseEstOutcome_apply, hhalf, hval,
      show distMul ((r : ℝ) / ((r + r : ℕ) : ℝ) - 1 / 2) 1 = 0 by
        rw [show (r : ℝ) / ((r + r : ℕ) : ℝ) - 1 / 2 = 0 by
          push_cast
          field_simp [hr']
          ring]
        simp [distMul],
      ite_eq_left rfl, ENNReal.ofReal_one]
  · rw [ampEstValue, hhalf, hval,
      show Real.pi * r / ((r + r : ℕ) : ℝ) = Real.pi / 2 by
        push_cast
        field_simp [hr']
        ring,
      Real.sin_pi_div_two, one_pow]

end AmplitudeEstimation

/-! ### Checked boundary and non-vacuity witnesses -/

/-- Non-vacuity of the universal success probability threshold `8 / π² > 4 / 5` and a non-trivial
error bound `< 1` at `M = 20`, `a = 1 / 4`. -/
private example :
    (4 : ℝ) / 5 < 8 / Real.pi ^ 2 ∧
      2 * Real.pi * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) / 20 + Real.pi ^ 2 / 20 ^ 2 < 1 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hpi0)]
    nlinarith
  · nlinarith

/-- Concrete instantiation on `ZMod 4` with `A = qft 4` and a single marked element `0`:
`a = 1 / 4`, one iteration of `Q` succeeds with certainty, and Theorem 12 gives a non-trivial
(`4 / 5 < 8 / π²`, error `< 1`) bound at `M = 20`. -/
private example :
    ampSuccessProb (qft 4) (fun x : ZMod 4 => decide (x = 0)) 0 = 1 / 4 ∧
      measureProb (unitaryEquiv (ampAmpIterate (qft 4) (fun x => decide (x = 0)) 0 ^ 1 * qft 4)
        (ket (0 : ZMod 4))) (univ.filter fun x => decide (x = 0) = true) = 1 ∧
      ENNReal.ofReal (8 / Real.pi ^ 2) ≤
        (ampEstOutcome (qft 4) (fun x : ZMod 4 => decide (x = 0)) 0 20).toOuterMeasure
          {y | |ampEstValue 20 y - 1 / 4| ≤
            2 * Real.pi * Real.sqrt ((1 / 4 : ℝ) * (1 - 1 / 4)) / 20 + Real.pi ^ 2 / 20 ^ 2} := by
  have ha : ampSuccessProb (qft 4) (fun x : ZMod 4 => decide (x = 0)) 0 = 1 / 4 := by
    rw [ampSuccessProb, measureProb, show univ.filter (fun x : ZMod 4 => decide (x = 0) = true) =
        {0} by decide, sum_singleton, unitaryEquiv_apply, mulVec, dotProduct,
      Fintype.sum_eq_single 0 fun k hk => by simp [hk]]
    simp only [qft_apply, ket_apply, ite_true, mul_one, mul_zero, AddChar.map_zero_eq_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
    norm_num
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  refine ⟨ha, ?_, ?_⟩
  · rw [measureProb_ampAmpIterate_pow, ha,
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num,
      harcsin, show (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 by
        push_cast
        ring,
      Real.sin_pi_div_two, one_pow]
  · simpa [ha] using amplitudeEstimation (qft 4) (fun x : ZMod 4 => decide (x = 0)) 0 20

end Cslib.Quantum
