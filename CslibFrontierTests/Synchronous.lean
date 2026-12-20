/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.GameAlgebraPerfect
import CslibFrontier.Computability.PCP.TwoProverGame.SynchronousCorrelation
import CslibFrontier.Foundations.Quantum.Algebra.Involution
import CslibFrontier.Foundations.Quantum.Algebra.SpectralCut
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Foundations.Quantum.Pauli
import CslibFrontier.Probability.PMF.Uniform

/-!
# Tests for synchronous strategies, game algebras, correlation rounding, and spectral cuts

Concrete witnesses:
- Non-commuting Pauli `Z`/`X` measurements giving a synchronous tracial strategy with cross-basis
  probability `1/4`
- `rejectAll` game forcing `0 = 1` in any C*-representation of its game algebra
- Near-synchronous rectangular randomized strategy (`0 < δ`, `bound < 1`) approximated
  simultaneously on distinct `diagonal ≠ independent` couplings
- Spectral cuts of unequal two-coordinate spectra and Pauli `X` on the pure diagonal state
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Synchronous

section PauliAndGameAlgebra

open Cslib.PCP Cslib.Quantum Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private noncomputable def qubitTrace : AlgState (Matrix Bool Bool ℂ) where
  toFun T := trace T / 2
  map_add' T U := by rw [trace_add, add_div]
  map_smul' c T := by simp [trace_smul, smul_eq_mul, mul_div_assoc]
  monotone' T U h := by
    have htr := (Matrix.le_iff.mp h).trace_nonneg
    have hhalf : (0 : ℂ) ≤ 2⁻¹ := by
      have hp : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := Complex.nonneg_iff.mpr (by simp)
      simpa only [Complex.ofReal_inv, Complex.ofReal_ofNat] using hp
    have hpos := mul_nonneg htr hhalf
    rw [trace_sub, ← div_eq_mul_inv, sub_div, sub_nonneg] at hpos
    exact hpos
  map_one' := by simp [trace_one]

private theorem qubitTrace_isTracial : qubitTrace.IsTracial := fun T U => by
  change trace (T * U) / 2 = trace (U * T) / 2
  rw [trace_mul_comm]

private noncomputable def pauliMeasurement : Bool → Measurement Bool (Matrix Bool Bool ℂ)
  | false => Measurement.ofInvolution pauliZ_isHermitian.isSelfAdjoint pauliZ_mul_self
  | true => Measurement.ofInvolution pauliX_isHermitian.isSelfAdjoint pauliX_mul_self

private theorem pauliMeasurement_isProjective (x : Bool) : (pauliMeasurement x).IsProjective := by
  cases x
  · exact Measurement.isProjective_ofInvolution pauliZ_isHermitian.isSelfAdjoint pauliZ_mul_self
  · exact Measurement.isProjective_ofInvolution pauliX_isHermitian.isSelfAdjoint pauliX_mul_self

private noncomputable def strategy := CommutingStrategy.ofTracial qubitTrace
  qubitTrace_isTracial pauliMeasurement

-- Non-commuting Pauli Z/X effects, synchronous realization, and cross-basis probability `1/4`.
example :
    ¬Commute ((pauliMeasurement false).effect false) ((pauliMeasurement true).effect false) ∧
    strategy.IsSynchronous ∧ strategy.prob false true false false = 1 / 4 := by
  refine ⟨fun hc => ?_,
    CommutingStrategy.ofTracial_isSynchronous _ _ _ pauliMeasurement_isProjective, ?_⟩
  · have h := congrFun (congrFun hc.eq false) true
    change (signProj pauliZ false * signProj pauliX false) false true =
      (signProj pauliX false * signProj pauliZ false) false true at h
    norm_num [signProj, Cslib.BitString.signVal_false, Fintype.sum_bool,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply] at h
  · apply Complex.ofReal_injective
    rw [strategy, CommutingStrategy.ofTracial_prob]
    change trace (signProj pauliZ false * signProj pauliX false) / (2 : ℂ) = _
    norm_num [signProj, Cslib.BitString.signVal_false, Matrix.trace,
      Fintype.sum_bool, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply]

private noncomputable def rejectAll : TwoProverGame Unit Unit Unit Unit where
  questions := PMF.pure ((), ())
  accepts _ _ _ _ := False

-- Rejecting every answer forces the lone generator to be both `0` and `1`.
example (π : rejectAll.GameAlgebra →⋆ₐ[ℂ] ℂ) : False := by
  let e := TwoProverGame.GameAlgebra.effect rejectAll () ()
  have hzero : e = 0 :=
    (TwoProverGame.GameAlgebra.effect_mul_self rejectAll () ()).symm.trans
      (TwoProverGame.GameAlgebra.effect_mul_eq_zero_of_rejected rejectAll () () () () id)
  have hone : e = 1 := by
    simpa only [Fintype.sum_unique] using TwoProverGame.GameAlgebra.sum_effect rejectAll ()
  exact zero_ne_one (by simpa only [map_zero, map_one] using congrArg π (hzero.symm.trans hone))

end PauliAndGameAlgebra

section SynchronousCorrelation

open Cslib.PCP Cslib.Quantum
open Cslib.Probability.PMF (coin uniformOfFintype)
open scoped unitInterval

private noncomputable def rectangular : QuantumStrategy Bool Bool Bool Bool Bool Unit where
  state := EuclideanSpace.single (false, ()) 1
  norm_state := by simp
  alice x := POVM.mixture (coin ⟨1 / 10 ^ 6, by norm_num, by norm_num⟩) fun flip =>
    POVM.const (if flip then !x else x)
  bob y := POVM.const y

private noncomputable def marginal : PMF Bool := uniformOfFintype Bool
private noncomputable def independent : PMF (Bool × Bool) := uniformOfFintype (Bool × Bool)
private noncomputable def diagonal : PMF (Bool × Bool) := marginal.map fun x => (x, x)

-- Single synchronous mixture approximates near-synchronous `rectangular` with `0 < δ` and
-- nontrivial `bound < 1` on distinct `diagonal ≠ independent`.
example :
    let δ := rectangular.synchronyDefect marginal
    ∃ (p : PMF {s : Finset (Unit × Bool) // s.Nonempty})
        (T : (s : {s : Finset (Unit × Bool) // s.Nonempty}) →
          QuantumStrategy Bool Bool Bool Bool s.val s.val),
      let error (μ : PMF (Bool × Bool)) := ∑ q, (μ q).toReal * ∑ a, ∑ b,
        |rectangular.prob q.1 q.2 a b - ∑ s, (p s).toReal * (T s).prob q.1 q.2 a b|
      let bound := 2 * √(2 * δ) + 4 * √(18 * δ + 20 * √δ)
      diagonal ≠ independent ∧
        0 < δ ∧ bound < 1 ∧
        (∀ s x a b, a ≠ b → (T s).prob x x a b = 0) ∧
        error diagonal ≤ bound ∧ error independent ≤ bound := by
  intro δ
  have hne : diagonal ≠ independent := by
    intro h
    have hs := Cslib.Probability.PMF.mem_support_uniformOfFintype (false, true)
      (α := Bool × Bool)
    change (false, true) ∈ independent.support at hs
    rw [← h, diagonal, PMF.support_map] at hs
    obtain ⟨x, _, hx⟩ := hs
    cases x <;> contradiction
  have hprob (x a : Bool) :
      rectangular.prob x x a a = if a = x then 1 - 1 / 10 ^ 6 else 0 := by
    rw [QuantumStrategy.prob_eq]
    simp only [rectangular, POVM.mixture_effect, POVM.const, Fintype.sum_bool,
      Cslib.Probability.PMF.coin_apply_toReal, ite_true, Bool.false_eq_true, ite_false]
    cases x <;> cases a <;>
      simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Complex.real_smul, -Complex.ofReal_sub]
  have hδ : δ = 1 / 10 ^ 6 := by
    change rectangular.synchronyDefect marginal = _
    rw [QuantumStrategy.synchronyDefect_eq_sum]
    simp only [hprob, marginal, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Fintype.sum_bool]
    norm_num
  have hδ_pos : 0 < δ := hδ ▸ by norm_num
  have hsqrt_δ : √δ = 1 / 10 ^ 3 := by
    rw [hδ, show (1 / 10 ^ 6 : ℝ) = (1 / 10 ^ 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : √(2 * δ) ≤ 1 / 500 := by
    rw [hδ, Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num⟩
  have h2 : √(18 * δ + 20 * √δ) ≤ 1 / 5 := by
    rw [hsqrt_δ, hδ, Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hbound : 2 * √(2 * δ) + 4 * √(18 * δ + 20 * √δ) < 1 := by linarith
  have hdiag_fst : diagonal.map Prod.fst = marginal := by
    rw [diagonal, PMF.map_comp]; exact PMF.map_id marginal
  have hdiag_snd : diagonal.map Prod.snd = marginal := by
    rw [diagonal, PMF.map_comp]; exact PMF.map_id marginal
  obtain ⟨p, T, _, _, hT, _, h⟩ := rectangular.exists_synchronous_correlation_mixture marginal
  exact ⟨p, T, hne, hδ_pos, hbound, hT, h diagonal hdiag_fst hdiag_snd,
    h independent Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
      Cslib.Probability.PMF.uniformOfFintype_prod_map_snd⟩

end SynchronousCorrelation

section SpectralCut

open Cslib.Quantum Matrix Cslib.ForMathlib.Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

private noncomputable def testSpectrum (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

/-- Only the two off-diagonal entries contribute, with the same positive gap. -/
example (A : Matrix Bool Bool ℂ) :
    ∫ t : ℝ, ‖A * diagonalCut testSpectrum t - diagonalCut testSpectrum t * A‖ ^ 2 =
      (‖A false true‖ ^ 2 + ‖A true false‖ ^ 2) / 2 := by
  rw [integral_norm_commutator_diagonalCut_sq testSpectrum (by
    intro b
    cases b <;> norm_num [testSpectrum])]
  norm_num [Fintype.sum_bool, testSpectrum]
  ring

private noncomputable def pauliXMeasurement : Measurement Bool (Matrix Bool Bool ℂ) :=
  Measurement.ofInvolution pauliX_isHermitian.isSelfAdjoint pauliX_mul_self

private def pureSpectrum (b : Bool) : ℝ := if b then 0 else 1

private theorem norm_pauliX_effect (a i j : Bool) :
    ‖pauliXMeasurement.effect a i j‖ = 1 / 2 := by
  change ‖signProj pauliX a i j‖ = _
  rw [signProj]
  change ‖(2⁻¹ : ℂ) * ((1 : Matrix Bool Bool ℂ) i j +
    (Cslib.BitString.signVal a : ℂ) * pauliX i j)‖ = _
  cases a <;> cases i <;> cases j <;>
    norm_num [Matrix.one_apply, Cslib.BitString.signVal, Complex.norm_mul]

/-- The Pauli X measurement on the pure diagonal state has agreement one half and
a strictly positive squared commutator sum. -/
example :
    let P := fun s : Finset Bool => Matrix.diagonal fun i => if i ∈ s then (1 : ℂ) else 0
    (∑ s : {s : Finset Bool // s.Nonempty}, diagonalCutWidth pureSpectrum s *
        ∑ a, ‖pauliXMeasurement.effect a * P s.val - P s.val * pauliXMeasurement.effect a‖ ^ 2) =
      1 ∧ 1 ≤ 2 * Real.sqrt (2 * (1 / 2)) := by
  intro P
  have hd (i : Bool) : 0 ≤ pureSpectrum i := by cases i <;> norm_num [pureSpectrum]
  have he (a : Bool) :
      (∑ s : {s : Finset Bool // s.Nonempty},
        diagonalCutWidth pureSpectrum s *
          ‖pauliXMeasurement.effect a * P s.val - P s.val * pauliXMeasurement.effect a‖ ^ 2) =
        1 / 2 := by
    rw [← integral_diagonalCutSupport pureSpectrum
      (fun s => ‖pauliXMeasurement.effect a * P s - P s * pauliXMeasurement.effect a‖ ^ 2)
      (by simp [P])]
    simp only [P, ← diagonalCut_eq_diagonal_support]
    rw [integral_norm_commutator_diagonalCut_sq pureSpectrum hd]
    norm_num [Fintype.sum_bool, pureSpectrum, norm_pauliX_effect]
  have hsum :
      (∑ s : {s : Finset Bool // s.Nonempty}, diagonalCutWidth pureSpectrum s *
        ∑ a, ‖pauliXMeasurement.effect a * P s.val - P s.val * pauliXMeasurement.effect a‖ ^ 2) =
      1 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    norm_num [he]
  have hbound := pauliXMeasurement.sum_diagonalCutWidth_norm_commutator_sq_le pureSpectrum hd
    (by norm_num [Fintype.sum_bool, pureSpectrum]) (1 / 2) (by
      norm_num [Fintype.sum_bool, pureSpectrum, norm_pauliX_effect])
  change _ ≤ _ at hbound
  rw [hsum] at hbound
  exact ⟨hsum, hbound⟩

end SpectralCut

end CslibFrontierTests.Synchronous
