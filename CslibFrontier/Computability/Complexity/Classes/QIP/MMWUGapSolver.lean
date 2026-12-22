/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.MatrixWeightsSDP
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.MatrixSign
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbed-Oracle and Matrix-Polynomial MMWU SDP Gap Solver for 3-Message `QIP`

Single-instance, finite-dimensional step toward uniform `QIP ⊆ PSPACE` (see `ROADMAP.md`),
building directly on `CslibFrontier.Computability.Complexity.Classes.QIP.MatrixWeightsSDP`,
`CslibFrontier.Foundations.LinearAlgebra.Matrix.MMWU`, and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.MatrixSign` (after [AroraHazanKale2012],
[KitaevWatrous2000], and [Watrous2008]).

## Scope

This module does **not** prove uniform `QIP ⊆ PSPACE`, `NC` circuit-depth bounds, or machine-model
complexity over `Cslib.Complexity.QIP` / `UniformInteractiveVerifier`; its definitions remain
`noncomputable` over `ℂ` and `ℝ`. Rather, it removes the exact spectral and transcendental calls
(`NormedSpace.exp`, `helstromObservable`, and `Matrix.traceNorm`) from the single-instance
`QIPVerifier 3 VReg MReg` MMWU decision procedure of `MatrixWeightsSDP.lean`:

* `Cslib.Quantum.QIP3ApproxTrace` and `Cslib.Quantum.qip3ApproxTrace_separates` generalize
  `qip3MMWU_separates` to arbitrary perturbed-exponential weights, approximate Hermitian
  contractive separating observables (`signObs`), and additive-error scalar readouts
  (`acceptEst`, `traceNormEst`) within tolerance `(c - s)² / 256`.
* `Cslib.Quantum.qip3PolyTrace` instantiates `QIP3ApproxTrace` deterministically using only finite
  truncated Taylor matrix exponentials (`Cslib.Matrix.MMWU.expTrunc`), finite-step Newton–Schulz
  matrix-sign iterates (`Cslib.ForMathlib.Matrix.newtonSchulzSign`), trace normalization, partial
  trace, Kronecker products, and real traces, yielding `Cslib.Quantum.qip3PolyMMWU_separates`.
* `Cslib.Quantum.qip3GapExpOrder_le` and `Cslib.Quantum.qip3GapSignIters_le` bound the Taylor
  truncation order by `O(log (|VReg| * |MReg|²) / (c - s)² + log (1 / (c - s)))` and the
  Newton–Schulz iteration count by `O(log (|VReg| + 1) + log (1 / (c - s)))` for `0 < c - s ≤ 1`.
* `Cslib.Quantum.qip3ApproxTrace_isValid_of_perturbed` certifies validity when `expTrunc` and
  `newtonSchulzSign` are themselves evaluated with additive `L2Operator` rounding errors.

Bridging uniform `UniformInteractiveVerifier` families to `QIPVerifier 3` and implementing the
finite-precision matrix arithmetic inside uniform `NC` / polynomial-space machines remain open
follow-up steps toward `QIP ⊆ PSPACE`.

## Main definitions

* `Cslib.Quantum.qip3GapRounds`, `Cslib.Quantum.qip3GapExpTol`, `Cslib.Quantum.qip3GapExpOrder`,
  `Cslib.Quantum.qip3GapSignIters`: explicit round count, exponential error budget, Taylor
  truncation order, and Newton–Schulz iteration count.
* `Cslib.Quantum.QIP3ApproxTrace`, `Cslib.Quantum.QIP3ApproxTrace.acceptsAt`,
  `Cslib.Quantum.QIP3ApproxTrace.gain₁`, `Cslib.Quantum.QIP3ApproxTrace.gain₂`,
  `Cslib.Quantum.QIP3ApproxTrace.IsValid`: approximate-oracle MMWU trace contract.
* `Cslib.Quantum.qip3PolyTrace`: deterministic finite-iteration matrix-polynomial MMWU trace.

## Main results

* `Cslib.Quantum.qip3ApproxTrace_complete`, `Cslib.Quantum.qip3ApproxTrace_sound`,
  `Cslib.Quantum.qip3ApproxTrace_separates`: completeness, soundness, and promise-gap separation
  for any valid `QIP3ApproxTrace`.
* `Cslib.Quantum.qip3PolyTrace_isValid`, `Cslib.Quantum.qip3PolyMMWU_separates`: validity and
  promise-gap separation for `qip3PolyTrace`.
* `Cslib.Quantum.qip3GapExpOrder_le`, `Cslib.Quantum.qip3GapSignIters_le`: explicit logarithmic
  and inverse-gap upper bounds on truncation degree and Newton–Schulz iteration count.
* `Cslib.Quantum.qip3ApproxTrace_isValid_of_perturbed`: perturbation-stability transfer from
  approximate `expTrunc` weights and perturbed Newton–Schulz iterates to `QIP3ApproxTrace.IsValid`.

## References

* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012]
* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

open Finset Matrix Cslib.Matrix.MMWU Cslib.ForMathlib.Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace Cslib.Quantum

/-! ### Solver Parameters and Approximate-Oracle Trace Contract -/

section Parameters

/-- Number of perturbed-oracle MMWU rounds
`⌈1048576 * log (|VReg| * |MReg|²) / (c - s)⁴⌉₊ + 1`. -/
@[expose] noncomputable def qip3GapRounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    (c s : ℝ) : ℕ :=
  Nat.ceil (1048576 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) / (c - s) ^ 4) + 1

/-- Required `L2Operator`-norm accuracy for matrix-exponential weights in the gap solver:
`((c - s)² / 6144) * exp (-((c - s)² / 2048 * qip3GapRounds VReg MReg c s))`. -/
@[expose] noncomputable def qip3GapExpTol (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    (c s : ℝ) : ℝ :=
  ((c - s) ^ 2 / 6144) *
    Real.exp (-((c - s) ^ 2 / 2048 * qip3GapRounds VReg MReg c s))

/-- Truncated Taylor order achieving `qip3GapExpTol` on accumulated MMWU log-potentials. -/
@[expose] noncomputable def qip3GapExpOrder (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    (c s : ℝ) : ℕ :=
  expTruncOrder ((c - s) ^ 2 / 2048 * qip3GapRounds VReg MReg c s) (qip3GapExpTol VReg MReg c s)

/-- Number of Newton–Schulz matrix-sign iterations yielding trace-norm overlap error
`≤ (c - s)² / 256` on scaled marginal differences `(1 / 2) • (Tr_M ξ - Φ₁ σ)`. -/
@[expose] noncomputable def qip3GapSignIters (VReg : Type*) [Fintype VReg] (c s : ℝ) : ℕ :=
  Nat.ceil (5 * Real.log (1024 * (Fintype.card VReg + 1 : ℝ) / (c - s) ^ 2)) +
    Nat.ceil (4 * Real.log (1024 / (c - s) ^ 2))

private theorem qip3GapLog_nonneg (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    [Nonempty VReg] [Nonempty MReg] :
    0 ≤ Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) := by
  have hv : (1 : ℝ) ≤ Fintype.card VReg := by exact_mod_cast Fintype.card_pos (α := VReg)
  have hm : (1 : ℝ) ≤ Fintype.card MReg := by exact_mod_cast Fintype.card_pos (α := MReg)
  exact Real.log_nonneg (by nlinarith)

/-- The Taylor truncation order `qip3GapExpOrder` scales as
`O(log (|VReg| * |MReg|²) / (c - s)² + log (1 / (c - s)))` for `0 < c - s ≤ 1`. -/
theorem qip3GapExpOrder_le (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    [Nonempty VReg] [Nonempty MReg] {c s : ℝ} (hsc : s < c) (hg1 : c - s ≤ 1) :
    (qip3GapExpOrder VReg MReg c s : ℝ) ≤
      3072 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) / (c - s) ^ 2 +
        4 * Real.log (1 / (c - s)) + 36 := by
  set g : ℝ := c - s
  set L : ℝ := Real.log (Fintype.card VReg * Fintype.card MReg ^ 2)
  set T : ℕ := qip3GapRounds VReg MReg c s
  set r : ℝ := g ^ 2 / 2048 * T
  have hg0 : 0 < g := sub_pos.mpr hsc
  have hL0 : 0 ≤ L := qip3GapLog_nonneg VReg MReg
  have hT_le : (T : ℝ) ≤ 1048576 * L / g ^ 4 + 2 := by
    have hc := Nat.ceil_lt_add_one (a := 1048576 * L / g ^ 4) (by positivity)
    simp only [T, qip3GapRounds, g, L, Nat.cast_add, Nat.cast_one]
    linarith
  have hr_le : r ≤ 512 * L / g ^ 2 + 1 := by
    have h1 := mul_le_mul_of_nonneg_left hT_le (by positivity : (0 : ℝ) ≤ g ^ 2 / 2048)
    have h2 : g ^ 2 / 2048 * (1048576 * L / g ^ 4 + 2) = 512 * L / g ^ 2 + g ^ 2 / 1024 := by
      field_simp [hg0.ne']
      ring
    have h3 : g ^ 2 ≤ 1 := by nlinarith
    exact h1.trans (h2 ▸ by linarith)
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog12288 : Real.log 12288 ≤ 14 := by
    simpa only [Nat.cast_ofNat] using
      Real.log_le_of_le_two_pow (k := 14) (by norm_num : (0 : ℝ) < 12288) (by norm_num)
  have hlog_inv : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg0).mpr hg1)
  have hlog_eta : Real.log (2 / qip3GapExpTol VReg MReg c s) =
      Real.log 12288 + 2 * Real.log (1 / g) + r := by
    have hrew : 2 / qip3GapExpTol VReg MReg c s = (12288 * (1 / g) ^ 2) * Real.exp r := by
      change 2 / (g ^ 2 / 6144 * Real.exp (-r)) = _
      rw [Real.exp_neg]
      field_simp [hg0.ne', (Real.exp_pos r).ne']
      ring
    rw [hrew, Real.log_mul (mul_pos (by norm_num) (pow_pos (one_div_pos.mpr hg0) 2)).ne'
        (Real.exp_pos r).ne',
      Real.log_mul (by norm_num) (pow_pos (one_div_pos.mpr hg0) 2).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hr0 : 0 ≤ r := by positivity
  have hnum0 : 0 ≤ r + Real.log (2 / qip3GapExpTol VReg MReg c s) := by
    rw [hlog_eta]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 12288)]
  have hdiv : (r + Real.log (2 / qip3GapExpTol VReg MReg c s)) / Real.log 2 ≤
      2 * (r + Real.log (2 / qip3GapExpTol VReg MReg c s)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hc1 := Nat.ceil_lt_add_one (a := 2 * r) (by linarith)
  have hc2 := Nat.ceil_lt_add_one (div_nonneg hnum0 (Real.log_pos one_lt_two).le)
  rw [qip3GapExpOrder, expTruncOrder, Nat.cast_add]
  change (Nat.ceil (2 * r) : ℝ) +
    (Nat.ceil ((r + Real.log (2 / qip3GapExpTol VReg MReg c s)) / Real.log 2) : ℝ) ≤ _
  have hmul : 6 * (512 * L / g ^ 2) = 3072 * L / g ^ 2 := by ring
  linarith

/-- The Newton–Schulz iteration count `qip3GapSignIters` scales as
`O(log (|VReg| + 1) + log (1 / (c - s)))` for `0 < c - s ≤ 1`. -/
theorem qip3GapSignIters_le (VReg : Type*) [Fintype VReg] {c s : ℝ}
    (hsc : s < c) (hg1 : c - s ≤ 1) :
    (qip3GapSignIters VReg c s : ℝ) ≤
      5 * Real.log (Fintype.card VReg + 1 : ℝ) + 18 * Real.log (1 / (c - s)) + 92 := by
  set g : ℝ := c - s
  set d : ℝ := (Fintype.card VReg + 1 : ℝ)
  have hg0 : 0 < g := sub_pos.mpr hsc
  have hd1 : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hlog1024 : Real.log 1024 ≤ 10 := by
    simpa only [Nat.cast_ofNat] using
      Real.log_le_of_le_two_pow (k := 10) (by norm_num : (0 : ℝ) < 1024) (by norm_num)
  have ha : Real.log (1024 * d / g ^ 2) = Real.log 1024 + Real.log d + 2 * Real.log (1 / g) := by
    rw [show 1024 * d / g ^ 2 = (1024 * d) * (1 / g) ^ 2 by field_simp [hg0.ne'],
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by linarith),
      Real.log_pow]
    push_cast
    ring
  have hb : Real.log (1024 / g ^ 2) = Real.log 1024 + 2 * Real.log (1 / g) := by
    rw [show 1024 / g ^ 2 = 1024 * (1 / g) ^ 2 by field_simp [hg0.ne'],
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have h1024_0 : 0 ≤ Real.log 1024 := Real.log_nonneg (by norm_num)
  have hd_0 : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hg_0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg0).mpr hg1)
  have hc1 := Nat.ceil_lt_add_one (a := 5 * Real.log (1024 * d / g ^ 2)) (by linarith)
  have hc2 := Nat.ceil_lt_add_one (a := 4 * Real.log (1024 / g ^ 2)) (by linarith)
  simp only [qip3GapSignIters, Nat.cast_add]
  linarith

end Parameters

/-! ### Perturbed-Oracle MMWU Trace and Separation -/

section ApproxTrace

/-- Perturbed-oracle MMWU trace on registers `VReg` and `MReg`, pairing approximate unnormalized
weight matrices `(weight₁, weight₂)` with an approximate Hermitian contractive separating
observable `signObs` and scalar readouts `(acceptEst, traceNormEst)`. -/
structure QIP3ApproxTrace (VReg MReg : Type*) where
  /-- Approximate unnormalized primal weight matrix on `VReg × MReg`. -/
  weight₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ
  /-- Approximate unnormalized channel-input weight matrix on `MReg`. -/
  weight₂ : ℕ → Matrix MReg MReg ℂ
  /-- Approximate Hermitian contractive separating observable on `VReg`. -/
  signObs : ℕ → Matrix VReg VReg ℂ
  /-- Approximate acceptance readout `≈ Re Tr(qip3AcceptOp V * traceNormalize (weight₁ t))`. -/
  acceptEst : ℕ → ℝ
  /-- Approximate separating-overlap readout `≈ Re Tr(signObs t * (Tr_M ξ_t - Φ₁ σ_t))`. -/
  traceNormEst : ℕ → ℝ

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Acceptance test at round `t` of a `QIP3ApproxTrace` for promise gap `(c, s)`. -/
@[expose] def QIP3ApproxTrace.acceptsAt (tr : QIP3ApproxTrace VReg MReg) (c s : ℝ) (t : ℕ) :
    Prop :=
  (c + s) / 2 + (c - s) ^ 2 / 256 ≤ tr.acceptEst t ∧ tr.traceNormEst t ≤ (c - s) ^ 2 / 128

open Classical in
/-- Primal-track MMWU gain matrix selected at round `t` of `tr`. -/
@[expose] noncomputable def QIP3ApproxTrace.gain₁ (V : QIPVerifier 3 VReg MReg)
    (tr : QIP3ApproxTrace VReg MReg) (c s : ℝ) (t : ℕ) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ :=
  if tr.acceptEst t < (c + s) / 2 + (c - s) ^ 2 / 256 then qip3AcceptOp V
  else -(tr.signObs t ⊗ₖ (1 : Matrix MReg MReg ℂ))

open Classical in
/-- Channel-input-track MMWU gain matrix selected at round `t` of `tr`. -/
@[expose] noncomputable def QIP3ApproxTrace.gain₂ (V : QIPVerifier 3 VReg MReg)
    (tr : QIP3ApproxTrace VReg MReg) (c s : ℝ) (t : ℕ) : Matrix MReg MReg ℂ :=
  if tr.acceptEst t < (c + s) / 2 + (c - s) ^ 2 / 256 then 0
  else qip3InitChannelAdjoint V (tr.signObs t)

/-- Accuracy contract ensuring `tr` faithfully tracks perturbed MMWU with an approximate
separating observable and additive-error scalar readouts across all `t < qip3GapRounds`. -/
structure QIP3ApproxTrace.IsValid (V : QIPVerifier 3 VReg MReg) (tr : QIP3ApproxTrace VReg MReg)
    (c s : ℝ) : Prop where
  /-- Each primal weight matrix is Hermitian. -/
  weight₁_isHermitian : ∀ t < qip3GapRounds VReg MReg c s, (tr.weight₁ t).IsHermitian
  /-- Each channel-input weight matrix is Hermitian. -/
  weight₂_isHermitian : ∀ t < qip3GapRounds VReg MReg c s, (tr.weight₂ t).IsHermitian
  /-- Each primal weight matrix approximates the accumulated MMWU matrix exponential. -/
  weight₁_approx : ∀ t < qip3GapRounds VReg MReg c s,
    ‖tr.weight₁ t - NormedSpace.exp
      (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₁ V c s) t)‖ ≤
      qip3GapExpTol VReg MReg c s
  /-- Each channel-input weight matrix approximates the accumulated MMWU matrix exponential. -/
  weight₂_approx : ∀ t < qip3GapRounds VReg MReg c s,
    ‖tr.weight₂ t - NormedSpace.exp
      (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₂ V c s) t)‖ ≤
      qip3GapExpTol VReg MReg c s
  /-- Each separating observable is Hermitian. -/
  signObs_isHermitian : ∀ t < qip3GapRounds VReg MReg c s, (tr.signObs t).IsHermitian
  /-- Each separating observable is a contraction in `L2Operator` norm. -/
  signObs_norm_le_one : ∀ t < qip3GapRounds VReg MReg c s, ‖tr.signObs t‖ ≤ 1
  /-- Each separating observable recovers the marginal trace norm up to `(c - s)² / 256`. -/
  signObs_traceNorm_ge : ∀ t < qip3GapRounds VReg MReg c s,
    let Δ := partialTraceRight (traceNormalize (tr.weight₁ t)) -
      qip3Channel1 V (traceNormalize (tr.weight₂ t))
    Δ.traceNorm - (c - s) ^ 2 / 256 ≤ (tr.signObs t * Δ).trace.re
  /-- Each acceptance readout has additive error at most `(c - s)² / 256`. -/
  acceptEst_approx : ∀ t < qip3GapRounds VReg MReg c s,
    |tr.acceptEst t - (qip3AcceptOp V * traceNormalize (tr.weight₁ t)).trace.re| ≤
      (c - s) ^ 2 / 256
  /-- Each overlap readout has additive error at most `(c - s)² / 256`. -/
  traceNormEst_approx : ∀ t < qip3GapRounds VReg MReg c s,
    let Δ := partialTraceRight (traceNormalize (tr.weight₁ t)) -
      qip3Channel1 V (traceNormalize (tr.weight₂ t))
    |tr.traceNormEst t - (tr.signObs t * Δ).trace.re| ≤ (c - s) ^ 2 / 256

private theorem gain_isHermitian_and_norm (V : QIPVerifier 3 VReg MReg)
    (tr : QIP3ApproxTrace VReg MReg) (c s : ℝ) {t : ℕ}
    (hYh : (tr.signObs t).IsHermitian) (hYn : ‖tr.signObs t‖ ≤ 1) :
    ((tr.gain₁ V c s t).IsHermitian ∧ (tr.gain₂ V c s t).IsHermitian) ∧
      (‖tr.gain₁ V c s t‖ ≤ 1 ∧ ‖tr.gain₂ V c s t‖ ≤ 1) := by
  dsimp only [QIP3ApproxTrace.gain₁, QIP3ApproxTrace.gain₂]
  split_ifs
  · exact ⟨⟨isHermitian_qip3AcceptOp V, Matrix.isHermitian_zero⟩,
      ⟨l2_opNorm_qip3AcceptOp_le_one V, by simp⟩⟩
  · have hkr : (tr.signObs t ⊗ₖ (1 : Matrix MReg MReg ℂ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_kronecker, hYh.eq, conjTranspose_one]
    exact ⟨⟨hkr.neg, isHermitian_qip3InitChannelAdjoint V hYh⟩,
      ⟨(norm_neg _).trans_le ((Matrix.l2_opNorm_kronecker_one_le _).trans hYn),
        (l2_opNorm_qip3InitChannelAdjoint_le V _).trans hYn⟩⟩

private theorem gap_of_not_acceptsAt (V : QIPVerifier 3 VReg MReg)
    (tr : QIP3ApproxTrace VReg MReg) {c s : ℝ} {t : ℕ}
    (hfail : ¬ tr.acceptsAt c s t)
    (hacc_err : |tr.acceptEst t - (qip3AcceptOp V * traceNormalize (tr.weight₁ t)).trace.re| ≤
      (c - s) ^ 2 / 256)
    (hnorm_err : |tr.traceNormEst t - (tr.signObs t *
      (partialTraceRight (traceNormalize (tr.weight₁ t)) -
        qip3Channel1 V (traceNormalize (tr.weight₂ t)))).trace.re| ≤ (c - s) ^ 2 / 256)
    {ξ_star : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ_star : Matrix MReg MReg ℂ}
    (hch_star : partialTraceRight ξ_star = qip3Channel1 V σ_star)
    (hacc_star : (c + s) / 2 + 3 * (c - s) ^ 2 / 256 ≤ (qip3AcceptOp V * ξ_star).trace.re) :
    (c - s) ^ 2 / 256 ≤
      ((ξ_star * tr.gain₁ V c s t).trace.re -
        (traceNormalize (tr.weight₁ t) * tr.gain₁ V c s t).trace.re) +
      ((σ_star * tr.gain₂ V c s t).trace.re -
        (traceNormalize (tr.weight₂ t) * tr.gain₂ V c s t).trace.re) := by
  by_cases hlt : tr.acceptEst t < (c + s) / 2 + (c - s) ^ 2 / 256
  · simp only [QIP3ApproxTrace.gain₁, QIP3ApproxTrace.gain₂, hlt, ↓reduceIte, Matrix.mul_zero,
      Matrix.trace_zero, Complex.zero_re, sub_self, add_zero]
    rw [Matrix.trace_mul_comm ξ_star, Matrix.trace_mul_comm (traceNormalize (tr.weight₁ t))]
    linarith [(abs_sub_le_iff.mp hacc_err).2]
  · have hge : (c + s) / 2 + (c - s) ^ 2 / 256 ≤ tr.acceptEst t := le_of_not_gt hlt
    have hgt : (c - s) ^ 2 / 128 < tr.traceNormEst t := not_le.mp fun h => hfail ⟨hge, h⟩
    have hpair (A : Matrix (VReg × MReg) (VReg × MReg) ℂ) (B : Matrix MReg MReg ℂ) :
        (A * -(tr.signObs t ⊗ₖ (1 : Matrix MReg MReg ℂ))).trace.re +
          (B * qip3InitChannelAdjoint V (tr.signObs t)).trace.re =
          -(tr.signObs t * (partialTraceRight A - qip3Channel1 V B)).trace.re := by
      rw [Matrix.trace_mul_comm A, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
        trace_kronecker_one_mul, Matrix.trace_mul_comm B, trace_qip3InitChannelAdjoint_mul,
        Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      ring
    simp only [QIP3ApproxTrace.gain₁, QIP3ApproxTrace.gain₂, hlt, ↓reduceIte]
    have h1 := hpair ξ_star σ_star
    have h2 := hpair (traceNormalize (tr.weight₁ t)) (traceNormalize (tr.weight₂ t))
    rw [hch_star, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, neg_zero] at h1
    linarith [(abs_sub_le_iff.mp hnorm_err).1]

/-- **Perturbed-oracle MMWU completeness**: if `0 ≤ s < c ≤ qipUnitaryValue V`, every valid
`QIP3ApproxTrace` accepts within `qip3GapRounds VReg MReg c s` rounds. -/
theorem qip3ApproxTrace_complete (V : QIPVerifier 3 VReg MReg) {tr : QIP3ApproxTrace VReg MReg}
    {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s < c) (hvalid : tr.IsValid V c s)
    (hc_val : c ≤ qipUnitaryValue V) :
    ∃ t < qip3GapRounds VReg MReg c s, tr.acceptsAt c s t := by
  set g : ℝ := c - s
  set T : ℕ := qip3GapRounds VReg MReg c s
  set ε : ℝ := g ^ 2 / 2048
  have hg0 : 0 < g := sub_pos.mpr hsc
  have hg1 : g ≤ 1 := by linarith [hc_val.trans (qipUnitaryValue_le_one V)]
  have hε0 : 0 < ε := div_pos (sq_pos_of_pos hg0) (by norm_num)
  have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by norm_num)
  have hG {t : ℕ} (ht : t < T) := gain_isHermitian_and_norm V tr c s
    (hvalid.signObs_isHermitian t ht) (hvalid.signObs_norm_le_one t ht)
  have hη : qip3GapExpTol VReg MReg c s ≤ (ε / 3) * Real.exp (-(ε * T)) :=
    mul_le_mul_of_nonneg_right (show g ^ 2 / 6144 ≤ g ^ 2 / 2048 / 3 by linarith)
      (Real.exp_nonneg _)
  obtain ⟨_, P, hP_gt⟩ : ∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), c - g / 4 < P.acceptProb :=
    by_contra fun hall => absurd
      ((qipUnitaryValue_le_iff V).mpr fun d P => not_lt.mp fun h => hall ⟨d, P, h⟩)
      (not_le.mpr (by linarith))
  obtain ⟨ξ_star, σ_star, hξ_star, hσ_star, hch_star, hacc_star⟩ := exists_feasible_of_prover V P
  by_contra hnone
  push Not at hnone
  have hsum_gap : (T : ℝ) * (g ^ 2 / 256) ≤
      (∑ t ∈ range T, (ξ_star * tr.gain₁ V c s t).trace.re -
        ∑ t ∈ range T, (traceNormalize (tr.weight₁ t) * tr.gain₁ V c s t).trace.re) +
      (∑ t ∈ range T, (σ_star * tr.gain₂ V c s t).trace.re -
        ∑ t ∈ range T, (traceNormalize (tr.weight₂ t) * tr.gain₂ V c s t).trace.re) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun t ht => gap_of_not_acceptsAt V tr
      (hnone t (mem_range.mp ht)) (hvalid.acceptEst_approx t (mem_range.mp ht))
      (hvalid.traceNormEst_approx t (mem_range.mp ht)) hch_star
      (by nlinarith [hg0, hg1, hacc_star, hP_gt])).trans_eq' (by simp [T, g, mul_comm])
  have hreg₁ := (mmwu_perturbed_regret_le hε0 hε1 hε1
    (fun t ht => (hG ht).1.1) (fun t ht => (hG ht).2.1)
    hvalid.weight₁_isHermitian hη hvalid.weight₁_approx
    hξ_star.posSemidef hξ_star.trace_eq_one).2
  have hreg₂ := (mmwu_perturbed_regret_le hε0 hε1 hε1
    (fun t ht => (hG ht).1.2) (fun t ht => (hG ht).2.2)
    hvalid.weight₂_isHermitian hη hvalid.weight₂_approx
    hσ_star.posSemidef hσ_star.trace_eq_one).2
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at hreg₁ hreg₂
  set L : ℝ := Real.log (Fintype.card VReg * Fintype.card MReg ^ 2)
  have hlog : Real.log (Fintype.card (VReg × MReg)) + Real.log (Fintype.card MReg) = L := by
    have hv : (Fintype.card VReg : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨V.v0⟩).ne'
    have hm : (Fintype.card MReg : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨V.m0⟩).ne'
    simp only [L, Fintype.card_prod, Nat.cast_mul, sq, Real.log_mul, hv, hm, mul_ne_zero,
      ne_eq, not_false_eq_true]
    ring
  have hceil : 1048576 * L / g ^ 4 < (T : ℝ) :=
    (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  have hlt : 2048 * L / g ^ 2 < g ^ 2 / 512 * T := by
    have heq : g ^ 2 / 512 * (1048576 * L / g ^ 4) = 2048 * L / g ^ 2 := by
      field_simp [hg0.ne']
      ring
    linarith [mul_lt_mul_of_pos_left hceil (by positivity : 0 < g ^ 2 / 512)]
  have hsplit : (Real.log (Fintype.card (VReg × MReg)) / ε + (ε + ε) * T) +
      (Real.log (Fintype.card MReg) / ε + (ε + ε) * T) = 2048 * L / g ^ 2 + g ^ 2 / 512 * T := by
    rw [add_add_add_comm, ← add_div, hlog, show ε = g ^ 2 / 2048 from rfl, div_div_eq_mul_div]
    ring
  linarith [show (T : ℝ) * (g ^ 2 / 256) = g ^ 2 / 512 * T + g ^ 2 / 512 * T by ring]

private theorem isDensityMatrix_pair_of_gap_approx (V : QIPVerifier 3 VReg MReg)
    (tr : QIP3ApproxTrace VReg MReg) {c s : ℝ} {t : ℕ}
    (ht : t < qip3GapRounds VReg MReg c s)
    (hG : ∀ u < t, ((tr.gain₁ V c s u).IsHermitian ∧ (tr.gain₂ V c s u).IsHermitian) ∧
      (‖tr.gain₁ V c s u‖ ≤ 1 ∧ ‖tr.gain₂ V c s u‖ ≤ 1))
    (hw₁_h : (tr.weight₁ t).IsHermitian) (hw₂_h : (tr.weight₂ t).IsHermitian)
    (hw₁_a : ‖tr.weight₁ t - NormedSpace.exp
      (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₁ V c s) t)‖ ≤
      qip3GapExpTol VReg MReg c s)
    (hw₂_a : ‖tr.weight₂ t - NormedSpace.exp
      (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₂ V c s) t)‖ ≤
      qip3GapExpTol VReg MReg c s) :
    IsDensityMatrix (traceNormalize (tr.weight₁ t)) ∧
      IsDensityMatrix (traceNormalize (tr.weight₂ t)) := by
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  have : Nonempty MReg := ⟨V.m0⟩
  have hη : qip3GapExpTol VReg MReg c s ≤ (((c - s) ^ 2 / 2048) / 3) *
      Real.exp (-(((c - s) ^ 2 / 2048) * qip3GapRounds VReg MReg c s)) :=
    le_of_eq (by
      simp only [qip3GapExpTol]
      ring)
  have hpd₁ := posDef_of_mmwuLogPotential_approx ht
    (fun u hu => (hG u hu).1.1) (fun u hu => (hG u hu).2.1) hw₁_h hη hw₁_a
  have hpd₂ := posDef_of_mmwuLogPotential_approx ht
    (fun u hu => (hG u hu).1.2) (fun u hu => (hG u hu).2.2) hw₂_h hη hw₂_a
  exact ⟨⟨posSemidef_traceNormalize hpd₁.posSemidef, trace_traceNormalize hpd₁⟩,
    ⟨posSemidef_traceNormalize hpd₂.posSemidef, trace_traceNormalize hpd₂⟩⟩

/-- **Perturbed-oracle MMWU soundness**: if `qipUnitaryValue V ≤ s < c`, no round of a valid
`QIP3ApproxTrace` accepts. -/
theorem qip3ApproxTrace_sound (V : QIPVerifier 3 VReg MReg) {tr : QIP3ApproxTrace VReg MReg}
    {c s : ℝ} (hsc : s < c) (hvalid : tr.IsValid V c s) (hs_val : qipUnitaryValue V ≤ s) :
    ∀ t < qip3GapRounds VReg MReg c s, ¬ tr.acceptsAt c s t := by
  intro t ht hacc
  obtain ⟨hξ, hσ⟩ := isDensityMatrix_pair_of_gap_approx V tr ht
    (fun u hu => gain_isHermitian_and_norm V tr c s
      (hvalid.signObs_isHermitian u (hu.trans ht)) (hvalid.signObs_norm_le_one u (hu.trans ht)))
    (hvalid.weight₁_isHermitian t ht) (hvalid.weight₂_isHermitian t ht)
    (hvalid.weight₁_approx t ht) (hvalid.weight₂_approx t ht)
  have hξ_acc : (c + s) / 2 ≤ (qip3AcceptOp V * traceNormalize (tr.weight₁ t)).trace.re := by
    linarith [hacc.1, (abs_sub_le_iff.mp (hvalid.acceptEst_approx t ht)).1]
  have hgt := not_nearFeasible_of_qipUnitaryValue_le V hsc hs_val hξ hσ hξ_acc
  linarith [hacc.2, hvalid.signObs_traceNorm_ge t ht,
    (abs_sub_le_iff.mp (hvalid.traceNormEst_approx t ht)).2]

/-- **Perturbed-oracle MMWU separation**: under promise
`c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s` with `0 ≤ s < c`, any valid `QIP3ApproxTrace`
accepts within `qip3GapRounds VReg MReg c s` rounds iff `c ≤ qipUnitaryValue V`. -/
theorem qip3ApproxTrace_separates (V : QIPVerifier 3 VReg MReg) {tr : QIP3ApproxTrace VReg MReg}
    {c s : ℝ} (hs0 : 0 ≤ s) (hsc : s < c) (hvalid : tr.IsValid V c s)
    (hpromise : c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s) :
    (∃ t < qip3GapRounds VReg MReg c s, tr.acceptsAt c s t) ↔ c ≤ qipUnitaryValue V := by
  constructor
  · rintro ⟨t, ht, hacc⟩
    rcases hpromise with hc_val | hs_val
    · exact hc_val
    · exact False.elim (qip3ApproxTrace_sound V hsc hvalid hs_val t ht hacc)
  · exact qip3ApproxTrace_complete V hs0 hsc hvalid

end ApproxTrace

/-! ### Finite-Iteration Matrix-Polynomial Solver and Perturbation Stability -/

section PolySolver

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

private structure PolyAcc (VReg MReg : Type*) where
  sum₁ : Matrix (VReg × MReg) (VReg × MReg) ℂ
  sum₂ : Matrix MReg MReg ℂ

open Classical in
private noncomputable def qip3PolyAcc (V : QIPVerifier 3 VReg MReg) (c s : ℝ) :
    ℕ → PolyAcc VReg MReg
  | 0 => ⟨0, 0⟩
  | t + 1 =>
      let prev := qip3PolyAcc V c s t
      let ε := (c - s) ^ 2 / 2048
      let K := qip3GapExpOrder VReg MReg c s
      let ξ := traceNormalize (expTrunc K (ε • prev.sum₁))
      if (qip3AcceptOp V * ξ).trace.re < (c + s) / 2 + (c - s) ^ 2 / 256 then
        ⟨prev.sum₁ + qip3AcceptOp V, prev.sum₂⟩
      else
        let σ := traceNormalize (expTrunc K (ε • prev.sum₂))
        let Y := newtonSchulzSign (qip3GapSignIters VReg c s)
          ((2 : ℝ)⁻¹ • (partialTraceRight ξ - qip3Channel1 V σ))
        ⟨prev.sum₁ + -(Y ⊗ₖ (1 : Matrix MReg MReg ℂ)), prev.sum₂ + qip3InitChannelAdjoint V Y⟩

/-- Deterministic finite-iteration matrix-polynomial MMWU trace: replaces `NormedSpace.exp` with
`expTrunc (qip3GapExpOrder VReg MReg c s)` and replaces `helstromObservable` / `Matrix.traceNorm`
with `newtonSchulzSign (qip3GapSignIters VReg c s)` applied to `(1 / 2) • (Tr_M ξ - Φ₁ σ)`. -/
noncomputable def qip3PolyTrace (V : QIPVerifier 3 VReg MReg) (c s : ℝ) :
    QIP3ApproxTrace VReg MReg where
  weight₁ t := expTrunc (qip3GapExpOrder VReg MReg c s)
    (((c - s) ^ 2 / 2048) • (qip3PolyAcc V c s t).sum₁)
  weight₂ t := expTrunc (qip3GapExpOrder VReg MReg c s)
    (((c - s) ^ 2 / 2048) • (qip3PolyAcc V c s t).sum₂)
  signObs t :=
    let ξ := traceNormalize (expTrunc (qip3GapExpOrder VReg MReg c s)
      (((c - s) ^ 2 / 2048) • (qip3PolyAcc V c s t).sum₁))
    let σ := traceNormalize (expTrunc (qip3GapExpOrder VReg MReg c s)
      (((c - s) ^ 2 / 2048) • (qip3PolyAcc V c s t).sum₂))
    newtonSchulzSign (qip3GapSignIters VReg c s)
      ((2 : ℝ)⁻¹ • (partialTraceRight ξ - qip3Channel1 V σ))
  acceptEst t :=
    (qip3AcceptOp V * traceNormalize (expTrunc (qip3GapExpOrder VReg MReg c s)
      (((c - s) ^ 2 / 2048) • (qip3PolyAcc V c s t).sum₁))).trace.re
  traceNormEst t :=
    let ξ := traceNormalize (expTrunc (qip3GapExpOrder VReg MReg c s)
      (((c - s) ^ 2 / 2048) • (qip3PolyAcc V c s t).sum₁))
    let σ := traceNormalize (expTrunc (qip3GapExpOrder VReg MReg c s)
      (((c - s) ^ 2 / 2048) • (qip3PolyAcc V c s t).sum₂))
    let Δ := partialTraceRight ξ - qip3Channel1 V σ
    (newtonSchulzSign (qip3GapSignIters VReg c s) ((2 : ℝ)⁻¹ • Δ) * Δ).trace.re

/-- The acceptance readout of `qip3PolyTrace` is `Re Tr(qip3AcceptOp V * traceNormalize w₁)`. -/
@[simp] theorem qip3PolyTrace_acceptEst (V : QIPVerifier 3 VReg MReg) (c s : ℝ) (t : ℕ) :
    (qip3PolyTrace V c s).acceptEst t =
      (qip3AcceptOp V * traceNormalize ((qip3PolyTrace V c s).weight₁ t)).trace.re := by
  rfl

private theorem qip3PolyAcc_eq_sum (V : QIPVerifier 3 VReg MReg) (c s : ℝ) (t : ℕ) :
    (qip3PolyAcc V c s t).sum₁ =
        ∑ u ∈ range t, (qip3PolyTrace V c s).gain₁ V c s u ∧
      (qip3PolyAcc V c s t).sum₂ =
        ∑ u ∈ range t, (qip3PolyTrace V c s).gain₂ V c s u := by
  induction t with
  | zero => simp [qip3PolyAcc]
  | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
      dsimp only [qip3PolyAcc, QIP3ApproxTrace.gain₁, QIP3ApproxTrace.gain₂, qip3PolyTrace]
      split_ifs <;> simp

private theorem scaled_diff_props (V : QIPVerifier 3 VReg MReg)
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ : Matrix MReg MReg ℂ}
    (hξ : IsDensityMatrix ξ) (hσ : IsDensityMatrix σ) :
    let Δ := partialTraceRight ξ - qip3Channel1 V σ
    ((2 : ℝ)⁻¹ • Δ).IsHermitian ∧ Δ.traceNorm ≤ 2 ∧
      ((2 : ℝ)⁻¹ • Δ).traceNorm ≤ 1 ∧ ‖(2 : ℝ)⁻¹ • Δ‖ ≤ 1 := by
  set Δ := partialTraceRight ξ - qip3Channel1 V σ
  have hΔ_h : Δ.IsHermitian :=
    hξ.partialTraceRight.posSemidef.isHermitian.sub
      (isDensityMatrix_qip3Channel1 V hσ).posSemidef.isHermitian
  have hΔ_tr : Δ.traceNorm ≤ 2 := by
    have h := traceDistance_le_one hξ.partialTraceRight (isDensityMatrix_qip3Channel1 V hσ)
    rw [traceDistance] at h
    linarith
  have hA_h : ((2 : ℝ)⁻¹ • Δ).IsHermitian := hΔ_h.smul (IsSelfAdjoint.all _)
  have hA_tr : ((2 : ℝ)⁻¹ • Δ).traceNorm ≤ 1 := by
    rw [show (2 : ℝ)⁻¹ • Δ = ((2⁻¹ : ℝ) : ℂ) • Δ by rfl, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  exact ⟨hA_h, hΔ_tr, hA_tr, (l2_opNorm_le_traceNorm _).trans hA_tr⟩

private theorem signObs_approx_of_scaled {Δ : Matrix VReg VReg ℂ}
    (hA_h : ((2 : ℝ)⁻¹ • Δ).IsHermitian) (hA_tr : ((2 : ℝ)⁻¹ • Δ).traceNorm ≤ 1)
    (hA_n : ‖(2 : ℝ)⁻¹ • Δ‖ ≤ 1) {τ : ℝ} (hτ : 0 < τ) {m : ℕ}
    (hm : Nat.ceil (5 * Real.log (4 * (Fintype.card VReg + 1 : ℝ) / τ)) +
      Nat.ceil (4 * Real.log (4 / τ)) ≤ m) :
    Δ.traceNorm - τ ≤ (newtonSchulzSign m ((2 : ℝ)⁻¹ • Δ) * Δ).trace.re := by
  set μ : ℝ := τ / (4 * (Fintype.card VReg + 1 : ℝ))
  set κ : ℝ := τ / 4
  have hd : (0 : ℝ) < Fintype.card VReg + 1 := by positivity
  have hm' : Nat.ceil (5 * Real.log (1 / μ)) + Nat.ceil (4 * Real.log (1 / κ)) ≤ m := by
    simpa [μ, κ, one_div_div] using hm
  have hbd := (re_trace_newtonSchulzSign_mul_bounds hA_h hA_n
    (div_pos hτ (mul_pos (by norm_num) hd)) (div_pos hτ (by norm_num)) hm').1
  have hcard : (Fintype.card VReg : ℝ) * μ ≤ τ / 4 := by
    simp only [μ]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsc_tr : ((2 : ℝ)⁻¹ • Δ).traceNorm = (2 : ℝ)⁻¹ * Δ.traceNorm := by
    rw [show (2 : ℝ)⁻¹ • Δ = ((2⁻¹ : ℝ) : ℂ) • Δ by rfl, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  have hsc_re : (newtonSchulzSign m ((2 : ℝ)⁻¹ • Δ) * ((2 : ℝ)⁻¹ • Δ)).trace.re =
      (2 : ℝ)⁻¹ * (newtonSchulzSign m ((2 : ℝ)⁻¹ • Δ) * Δ).trace.re := by
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [hsc_tr, hsc_re] at hbd
  rw [hsc_tr] at hA_tr
  nlinarith [mul_le_mul_of_nonneg_left hA_tr (by positivity : 0 ≤ κ)]

private theorem isValid_of_inductive (V : QIPVerifier 3 VReg MReg)
    (tr : QIP3ApproxTrace VReg MReg) {c s : ℝ}
    (hstep : ∀ t < qip3GapRounds VReg MReg c s,
      (∀ u < t, ((tr.gain₁ V c s u).IsHermitian ∧ (tr.gain₂ V c s u).IsHermitian) ∧
        (‖tr.gain₁ V c s u‖ ≤ 1 ∧ ‖tr.gain₂ V c s u‖ ≤ 1)) →
      ((tr.weight₁ t).IsHermitian ∧ (tr.weight₂ t).IsHermitian) ∧
      (‖tr.weight₁ t - NormedSpace.exp
          (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₁ V c s) t)‖ ≤
          qip3GapExpTol VReg MReg c s ∧
       ‖tr.weight₂ t - NormedSpace.exp
          (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₂ V c s) t)‖ ≤
          qip3GapExpTol VReg MReg c s))
    (hobs : ∀ t < qip3GapRounds VReg MReg c s,
      IsDensityMatrix (traceNormalize (tr.weight₁ t)) →
      IsDensityMatrix (traceNormalize (tr.weight₂ t)) →
      ((tr.signObs t).IsHermitian ∧ ‖tr.signObs t‖ ≤ 1) ∧
      let Δ := partialTraceRight (traceNormalize (tr.weight₁ t)) -
        qip3Channel1 V (traceNormalize (tr.weight₂ t))
      Δ.traceNorm - (c - s) ^ 2 / 256 ≤ (tr.signObs t * Δ).trace.re)
    (hacc_err : ∀ t < qip3GapRounds VReg MReg c s,
      |tr.acceptEst t - (qip3AcceptOp V * traceNormalize (tr.weight₁ t)).trace.re| ≤
        (c - s) ^ 2 / 256)
    (hnorm_err : ∀ t < qip3GapRounds VReg MReg c s,
      let Δ := partialTraceRight (traceNormalize (tr.weight₁ t)) -
        qip3Channel1 V (traceNormalize (tr.weight₂ t))
      |tr.traceNormEst t - (tr.signObs t * Δ).trace.re| ≤ (c - s) ^ 2 / 256) :
    tr.IsValid V c s := by
  have hinv : ∀ t < qip3GapRounds VReg MReg c s,
      ((tr.weight₁ t).IsHermitian ∧ (tr.weight₂ t).IsHermitian) ∧
      (‖tr.weight₁ t - NormedSpace.exp
          (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₁ V c s) t)‖ ≤
          qip3GapExpTol VReg MReg c s ∧
       ‖tr.weight₂ t - NormedSpace.exp
          (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₂ V c s) t)‖ ≤
          qip3GapExpTol VReg MReg c s) ∧
      ((tr.signObs t).IsHermitian ∧ ‖tr.signObs t‖ ≤ 1) ∧
      let Δ := partialTraceRight (traceNormalize (tr.weight₁ t)) -
        qip3Channel1 V (traceNormalize (tr.weight₂ t))
      Δ.traceNorm - (c - s) ^ 2 / 256 ≤ (tr.signObs t * Δ).trace.re := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        intro ht
        have hG u hu := gain_isHermitian_and_norm V tr c s
          (ih u hu (hu.trans ht)).2.2.1.1 (ih u hu (hu.trans ht)).2.2.1.2
        obtain ⟨⟨hw₁_h, hw₂_h⟩, ⟨hw₁_a, hw₂_a⟩⟩ := hstep t ht hG
        obtain ⟨hξ, hσ⟩ := isDensityMatrix_pair_of_gap_approx V tr ht hG hw₁_h hw₂_h hw₁_a hw₂_a
        exact ⟨⟨hw₁_h, hw₂_h⟩, ⟨hw₁_a, hw₂_a⟩, hobs t ht hξ hσ⟩
  exact ⟨fun t ht => (hinv t ht).1.1, fun t ht => (hinv t ht).1.2,
    fun t ht => (hinv t ht).2.1.1, fun t ht => (hinv t ht).2.1.2,
    fun t ht => (hinv t ht).2.2.1.1, fun t ht => (hinv t ht).2.2.1.2,
    fun t ht => (hinv t ht).2.2.2, hacc_err, hnorm_err⟩

/-- `qip3PolyTrace V c s` satisfies the `QIP3ApproxTrace.IsValid` contract for every `s < c`. -/
theorem qip3PolyTrace_isValid (V : QIPVerifier 3 VReg MReg) {c s : ℝ} (hsc : s < c) :
    (qip3PolyTrace V c s).IsValid V c s := by
  have hg0 : 0 < c - s := sub_pos.mpr hsc
  have hε0 : 0 < (c - s) ^ 2 / 2048 := by positivity
  have hη0 : 0 < qip3GapExpTol VReg MReg c s := mul_pos (by positivity) (Real.exp_pos _)
  refine isValid_of_inductive V (qip3PolyTrace V c s) (fun t ht hG => ?_) (fun t _ hξ hσ => ?_)
    (fun _ _ => by
      simp only [qip3PolyTrace, sub_self, abs_zero]
      positivity)
    (fun _ _ => by
      simp only [qip3PolyTrace, sub_self, abs_zero]
      positivity)
  · have hsum := qip3PolyAcc_eq_sum V c s t
    have hw₁ : (qip3PolyTrace V c s).weight₁ t = expTrunc (qip3GapExpOrder VReg MReg c s)
        (mmwuLogPotential ((c - s) ^ 2 / 2048) ((qip3PolyTrace V c s).gain₁ V c s) t) := by
      simp only [qip3PolyTrace, mmwuLogPotential, hsum.1]
    have hw₂ : (qip3PolyTrace V c s).weight₂ t = expTrunc (qip3GapExpOrder VReg MReg c s)
        (mmwuLogPotential ((c - s) ^ 2 / 2048) ((qip3PolyTrace V c s).gain₂ V c s) t) := by
      simp only [qip3PolyTrace, mmwuLogPotential, hsum.2]
    rw [hw₁, hw₂]
    exact ⟨⟨isHermitian_expTrunc _ (isHermitian_mmwuLogPotential _ fun u hu => (hG u hu).1.1),
        isHermitian_expTrunc _ (isHermitian_mmwuLogPotential _ fun u hu => (hG u hu).1.2)⟩,
      ⟨l2_opNorm_expTrunc_order_le ((l2_opNorm_mmwuLogPotential_le hε0.le
          fun u hu => (hG u hu).2.1).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le)
            hε0.le)) hη0,
        l2_opNorm_expTrunc_order_le ((l2_opNorm_mmwuLogPotential_le hε0.le
          fun u hu => (hG u hu).2.2).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le)
            hε0.le)) hη0⟩⟩
  · obtain ⟨hAh, _, hAtr, hAn⟩ := scaled_diff_props V hξ hσ
    exact ⟨⟨isHermitian_newtonSchulzSign _ hAh, l2_opNorm_newtonSchulzSign_le_one _ hAh hAn⟩,
      signObs_approx_of_scaled hAh hAtr hAn (by positivity)
        (le_of_eq (by
          simp only [qip3GapSignIters, div_div_eq_mul_div]
          rw [show 4 * (Fintype.card VReg + 1 : ℝ) * 256 / (c - s) ^ 2 =
              1024 * (Fintype.card VReg + 1 : ℝ) / (c - s) ^ 2 by ring,
            show (4 : ℝ) * 256 / (c - s) ^ 2 = 1024 / (c - s) ^ 2 by ring]))⟩

/-- **Matrix-polynomial MMWU separation**: under promise
`c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s` (`0 ≤ s < c`), the deterministic finite-iteration
matrix-polynomial trajectory `qip3PolyTrace V c s` accepts within `qip3GapRounds VReg MReg c s`
rounds iff `c ≤ qipUnitaryValue V`. -/
theorem qip3PolyMMWU_separates (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hs0 : 0 ≤ s) (hsc : s < c)
    (hpromise : c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s) :
    (∃ t < qip3GapRounds VReg MReg c s, (qip3PolyTrace V c s).acceptsAt c s t) ↔
      c ≤ qipUnitaryValue V :=
  qip3ApproxTrace_separates V hs0 hsc (qip3PolyTrace_isValid V hsc) hpromise

private theorem signIters_add_seven (VReg : Type*) [Fintype VReg] {c s : ℝ} (hsc : s < c) :
    Nat.ceil (5 * Real.log (4 * (Fintype.card VReg + 1 : ℝ) / ((c - s) ^ 2 / 512))) +
      Nat.ceil (4 * Real.log (4 / ((c - s) ^ 2 / 512))) ≤
      qip3GapSignIters VReg c s + 7 := by
  have hg0 : 0 < (c - s) ^ 2 := sq_pos_of_pos (sub_pos.mpr hsc)
  have hd0 : (0 : ℝ) < Fintype.card VReg + 1 := by positivity
  have hlog2_hi : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  have ha : 5 * Real.log (4 * (Fintype.card VReg + 1 : ℝ) / ((c - s) ^ 2 / 512)) =
      5 * Real.log (1024 * (Fintype.card VReg + 1 : ℝ) / (c - s) ^ 2) + 5 * Real.log 2 := by
    rw [div_div_eq_mul_div, show 4 * (Fintype.card VReg + 1 : ℝ) * 512 / (c - s) ^ 2 =
        (1024 * (Fintype.card VReg + 1 : ℝ) / (c - s) ^ 2) * 2 by ring,
      Real.log_mul (by positivity) two_ne_zero]
    ring
  have hb : 4 * Real.log (4 / ((c - s) ^ 2 / 512)) =
      4 * Real.log (1024 / (c - s) ^ 2) + 4 * Real.log 2 := by
    rw [div_div_eq_mul_div, show (4 : ℝ) * 512 / (c - s) ^ 2 =
        (1024 / (c - s) ^ 2) * 2 by ring,
      Real.log_mul (by positivity) two_ne_zero]
    ring
  have hc5 : Nat.ceil (5 * Real.log 2) ≤ 4 := Nat.ceil_le.mpr (by
    rw [Nat.cast_ofNat]
    linarith)
  have hc4 : Nat.ceil (4 * Real.log 2) ≤ 3 := Nat.ceil_le.mpr (by
    rw [Nat.cast_ofNat]
    linarith)
  have h1 : Nat.ceil (5 * Real.log (4 * (Fintype.card VReg + 1 : ℝ) / ((c - s) ^ 2 / 512))) ≤
      Nat.ceil (5 * Real.log (1024 * (Fintype.card VReg + 1 : ℝ) / (c - s) ^ 2)) +
        Nat.ceil (5 * Real.log 2) := by
    rw [ha]
    exact Nat.ceil_add_le _ _
  have h2 : Nat.ceil (4 * Real.log (4 / ((c - s) ^ 2 / 512))) ≤
      Nat.ceil (4 * Real.log (1024 / (c - s) ^ 2)) + Nat.ceil (4 * Real.log 2) := by
    rw [hb]
    exact Nat.ceil_add_le _ _
  simp only [qip3GapSignIters]
  omega

private theorem perturbed_signObs_valid {Δ Zf : Matrix VReg VReg ℂ} {c s ρ_out : ℝ}
    (hsc : s < c) (hAh : ((2 : ℝ)⁻¹ • Δ).IsHermitian) (hΔtr : Δ.traceNorm ≤ 2)
    (hAtr : ((2 : ℝ)⁻¹ • Δ).traceNorm ≤ 1) (hAn : ‖(2 : ℝ)⁻¹ • Δ‖ ≤ 1)
    (hZf_h : Zf.IsHermitian) (hρ0 : 0 ≤ ρ_out) (hρ_gap : ρ_out ≤ (c - s) ^ 2 / 2048)
    (hclose : ‖Zf - newtonSchulzSign (qip3GapSignIters VReg c s + 7) ((2 : ℝ)⁻¹ • Δ)‖ ≤ ρ_out) :
    let Y := (1 + ρ_out)⁻¹ • Zf
    Y.IsHermitian ∧ ‖Y‖ ≤ 1 ∧ Δ.traceNorm - (c - s) ^ 2 / 256 ≤ (Y * Δ).trace.re := by
  set X := newtonSchulzSign (qip3GapSignIters VReg c s + 7) ((2 : ℝ)⁻¹ • Δ)
  set Y := (1 + ρ_out)⁻¹ • Zf
  have h1p : 0 < 1 + ρ_out := by linarith
  have hXn : ‖X‖ ≤ 1 := l2_opNorm_newtonSchulzSign_le_one _ hAh hAn
  have hZf_n : ‖Zf‖ ≤ 1 + ρ_out := by linarith [norm_sub_norm_le Zf X]
  have hYh : Y.IsHermitian := hZf_h.smul (IsSelfAdjoint.all _)
  have hYn : ‖Y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h1p.le), inv_mul_le_iff₀ h1p,
      mul_one]
    exact hZf_n
  have hYZ : ‖Y - Zf‖ ≤ ρ_out := by
    have heq : Y - Zf = (-(ρ_out * (1 + ρ_out)⁻¹)) • Zf := by
      conv_lhs => rhs; rw [← one_smul ℝ Zf]
      rw [← sub_smul]
      congr 1
      field_simp [h1p.ne']
      ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg hρ0 (inv_nonneg.mpr h1p.le)), mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ h1p).mpr (by linarith)) hρ0).trans_eq
      (mul_one _)
  have hYX : ‖Y - X‖ ≤ 2 * ρ_out := by linarith [norm_sub_le_norm_sub_add_norm_sub Y Zf X]
  have hpair := abs_re_trace_mul_le_l2_opNorm_mul_traceNorm (Y - X) Δ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hpair
  have hX_lb := signObs_approx_of_scaled hAh hAtr hAn
    (div_pos (sq_pos_of_pos (sub_pos.mpr hsc)) (by norm_num)) (signIters_add_seven VReg hsc)
  change Δ.traceNorm - (c - s) ^ 2 / 512 ≤ (X * Δ).trace.re at hX_lb
  have hprod : ‖Y - X‖ * Δ.traceNorm ≤ (2 * ρ_out) * 2 :=
    mul_le_mul hYX hΔtr Δ.traceNorm_nonneg (by linarith)
  refine ⟨hYh, hYn, ?_⟩
  linarith [(abs_sub_le_iff.mp hpair).2, hprod]

/-- Perturbation-stability transfer for finite-precision implementations: if `tr` evaluates
`expTrunc` at order `expTruncOrder (ε * T) (η / 2)` within additive `L2Operator` error `η / 2`,
computes `signObs t` as `(1 + ρ_out)⁻¹ • Z t m'` for a perturbed `(qip3GapSignIters + 7)`-step
Newton–Schulz sequence with `ρ_out = 5 ^ m' * ρ₀ + (5 ^ m' - 1) / 4 * ρ ≤ min 1 ((c - s)² / 2048)`,
and reads `(acceptEst t, traceNormEst t)` within `(c - s)² / 256`, then `tr.IsValid V c s`. -/
theorem qip3ApproxTrace_isValid_of_perturbed (V : QIPVerifier 3 VReg MReg)
    (tr : QIP3ApproxTrace VReg MReg) {c s ρ₀ ρ : ℝ} (hsc : s < c)
    (Z : ℕ → ℕ → Matrix VReg VReg ℂ)
    (hw₁_h : ∀ t < qip3GapRounds VReg MReg c s, (tr.weight₁ t).IsHermitian)
    (hw₂_h : ∀ t < qip3GapRounds VReg MReg c s, (tr.weight₂ t).IsHermitian)
    (hw₁_a : ∀ t < qip3GapRounds VReg MReg c s,
      let K := expTruncOrder ((c - s) ^ 2 / 2048 * qip3GapRounds VReg MReg c s)
        (qip3GapExpTol VReg MReg c s / 2)
      ‖tr.weight₁ t - expTrunc K
        (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₁ V c s) t)‖ ≤
        qip3GapExpTol VReg MReg c s / 2)
    (hw₂_a : ∀ t < qip3GapRounds VReg MReg c s,
      let K := expTruncOrder ((c - s) ^ 2 / 2048 * qip3GapRounds VReg MReg c s)
        (qip3GapExpTol VReg MReg c s / 2)
      ‖tr.weight₂ t - expTrunc K
        (mmwuLogPotential ((c - s) ^ 2 / 2048) (tr.gain₂ V c s) t)‖ ≤
        qip3GapExpTol VReg MReg c s / 2)
    (hZ0 : ∀ t < qip3GapRounds VReg MReg c s,
      ‖Z t 0 - (2 : ℝ)⁻¹ • (partialTraceRight (traceNormalize (tr.weight₁ t)) -
        qip3Channel1 V (traceNormalize (tr.weight₂ t)))‖ ≤ ρ₀)
    (hZstep : ∀ t < qip3GapRounds VReg MReg c s, ∀ j < qip3GapSignIters VReg c s + 7,
      ‖Z t (j + 1) - newtonSchulzStep (Z t j)‖ ≤ ρ)
    (hZf_h : ∀ t < qip3GapRounds VReg MReg c s,
      (Z t (qip3GapSignIters VReg c s + 7)).IsHermitian)
    (hobs_eq : ∀ t < qip3GapRounds VReg MReg c s,
      let m' := qip3GapSignIters VReg c s + 7
      tr.signObs t = (1 + (5 ^ m' * ρ₀ + (5 ^ m' - 1) / 4 * ρ))⁻¹ • Z t m')
    (hρ_small : let m' := qip3GapSignIters VReg c s + 7
      5 ^ m' * ρ₀ + (5 ^ m' - 1) / 4 * ρ ≤ min 1 ((c - s) ^ 2 / 2048))
    (hacc_err : ∀ t < qip3GapRounds VReg MReg c s,
      |tr.acceptEst t - (qip3AcceptOp V * traceNormalize (tr.weight₁ t)).trace.re| ≤
        (c - s) ^ 2 / 256)
    (hnorm_err : ∀ t < qip3GapRounds VReg MReg c s,
      let Δ := partialTraceRight (traceNormalize (tr.weight₁ t)) -
        qip3Channel1 V (traceNormalize (tr.weight₂ t))
      |tr.traceNormEst t - (tr.signObs t * Δ).trace.re| ≤ (c - s) ^ 2 / 256) :
    tr.IsValid V c s := by
  have hg0 : 0 < c - s := sub_pos.mpr hsc
  have hε0 : 0 < (c - s) ^ 2 / 2048 := by positivity
  have hη0 : 0 < qip3GapExpTol VReg MReg c s := mul_pos (by positivity) (Real.exp_pos _)
  have hρ_out_nn : 0 ≤ 5 ^ (qip3GapSignIters VReg c s + 7) * ρ₀ +
      (5 ^ (qip3GapSignIters VReg c s + 7) - 1) / 4 * ρ := by
    have h5m : (1 : ℝ) ≤ 5 ^ (qip3GapSignIters VReg c s + 7) := one_le_pow₀ (by norm_num)
    nlinarith [(norm_nonneg _).trans (hZ0 0 (Nat.succ_pos _)),
      (norm_nonneg _).trans (hZstep 0 (Nat.succ_pos _) 0 (by omega))]
  refine isValid_of_inductive V tr (fun t ht hG => ?_) (fun t ht hξ hσ => ?_) hacc_err hnorm_err
  · have ht₁ := l2_opNorm_expTrunc_order_le ((l2_opNorm_mmwuLogPotential_le hε0.le
      fun u hu => (hG u hu).2.1).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le)
        hε0.le)) (half_pos hη0)
    have ht₂ := l2_opNorm_expTrunc_order_le ((l2_opNorm_mmwuLogPotential_le hε0.le
      fun u hu => (hG u hu).2.2).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le)
        hε0.le)) (half_pos hη0)
    refine ⟨⟨hw₁_h t ht, hw₂_h t ht⟩,
      ((norm_sub_le_norm_sub_add_norm_sub (tr.weight₁ t) _ _).trans
        (add_le_add (hw₁_a t ht) ht₁)).trans_eq (add_halves _),
      ((norm_sub_le_norm_sub_add_norm_sub (tr.weight₂ t) _ _).trans
        (add_le_add (hw₂_a t ht) ht₂)).trans_eq (add_halves _)⟩
  · obtain ⟨hAh, hΔtr, hAtr, hAn⟩ := scaled_diff_props V hξ hσ
    have hns := l2_opNorm_perturbed_newtonSchulz_le hAh hAn (hZ0 t ht) (hZstep t ht)
      (hρ_small.trans (min_le_left _ _))
    have hobs := perturbed_signObs_valid hsc hAh hΔtr hAtr hAn (hZf_h t ht) hρ_out_nn
      (hρ_small.trans (min_le_right _ _)) hns
    rw [← hobs_eq t ht] at hobs
    exact ⟨⟨hobs.1, hobs.2.1⟩, hobs.2.2⟩

end PolySolver

end Cslib.Quantum
