/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.ClassicalShadows.SingleQubit
public import CslibFrontier.Foundations.Quantum.ClassicalShadows.Projective3Design
public import CslibFrontier.Foundations.Quantum.ClassicalShadows.Protocol
public import CslibFrontier.Foundations.Quantum.ClassicalShadows.PauliWords
public import CslibFrontier.Foundations.Quantum.ClassicalShadows.General
public import CslibFrontier.Probability.MedianOfMeans
public import CslibFrontier.Probability.PMF.Variance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Shadows Tomography

This module formalizes the classical shadow tomography framework of
[Huang, Kueng, and Preskill][HuangKuengPreskill2020]. Foundational components are organized into
submodules under `ClassicalShadows/` (while Aaronson's gentle sequential shadow tomography
foundations live in `CslibFrontier.Foundations.Quantum.DensityMatrix.GentleMeasurement` and
the gentle tomography algorithms live in `CslibFrontier.Algorithms.Quantum.GentleShadowTomography`):

* `ClassicalShadows.SingleQubit`: single-qubit Pauli bases, six stabilizer eigenstates, exact
  depolarizing shadow channel and inverse, and `tracelessPart`.
* `ClassicalShadows.Projective3Design`: tensor powers, permutation operators, general
  `d`-dimensional `Projective3Design` variance bound `Var(tr(O ρ̂)) ≤ 3 tr(O₀²)`, and the
  unconditional `d = 2` six-state Pauli 3-design witness.
* `ClassicalShadows.Protocol`: multi-qubit `qubitTensor` algebra, randomized Pauli shadow POVM
  `pauliShadowPOVM`, `shadowPMF`, `shadowSnapshot`, `shadowEstimator`, and exact snapshot
  unbiasedness `expect_shadowSnapshot`.
* `ClassicalShadows.PauliWords`: Hermitian `n`-qubit Pauli strings `pauliWordMatrix`, weight/support
  metadata, exact phase bridge to `Cslib.Quantum.pauliString`, orthogonality, and completeness.
* `ClassicalShadows.General`: general unitary `ShadowEnsemble`, tomographical completeness and
  channel inversion `channelEquiv`, shadow norm `shadowNormSq`, estimator variance bound
  `variance_estimator_le_shadowNormSq` (Lemma 1), and depolarizing channel shadow norm bounds
  (Proposition 1).

This top-level module re-exports these submodules and proves general unitary, projective 3-design,
and local Pauli shadow tomography sample-complexity theorems:

## Main definitions

* `Cslib.Quantum.pauliShadowEstimator`, `Cslib.Quantum.pauliShadowEnsemble`: closed-form
  factorized Pauli shadow estimator and local Pauli unitary ensemble.
* `Cslib.Quantum.pauliShadowInvLinear`: closed-form linear inverse of
  `(pauliShadowEnsemble ι).channel`.
* `Cslib.Quantum.IsSupportedOn`, `Cslib.Quantum.IsKLocal`: `k`-local quantum observables.
* `Cslib.Quantum.shadowBatchSize`, `Cslib.Quantum.shadowMedianRounds`: guarded median-of-means
  batch-size and round-count schedules.

## Main results

* `Cslib.Quantum.unitaryShadow_sampleComplexity`,
  `Cslib.Quantum.unitaryShadow_sampleComplexity_of_tomographic`,
  `Cslib.Quantum.projective3Design_sampleComplexity`: Theorem 1 and Proposition 1 sample
  complexity bounds for general unitary ensembles and projective 3-designs.
* `Cslib.Quantum.pauliShadowEnsemble_shadowNormSq_pauliWord_le`,
  `Cslib.Quantum.pauliShadowEnsemble_shadowNormSq_local_le`, `Cslib.Quantum.localShadow_var_le_hs`,
  `Cslib.Quantum.localShadow_var_le_min_opNorm_sq`, `Cslib.Quantum.pauliShadow_sampleComplexity`,
  `Cslib.Quantum.localShadow_sampleComplexity`: `3^k` and `4^k` Pauli shadow norm, variance,
  and simultaneous sample-complexity bounds (Lemma 3 and Proposition 3).

## References

* [H.-Y. Huang, R. Kueng, and J. Preskill, *Predicting many properties of a quantum system from
  very few measurements*][HuangKuengPreskill2020].
-/

set_option autoImplicit false

open scoped ComplexOrder

namespace Cslib.Quantum

open Cslib.Probability

public section

/-! ### Estimator unbiasedness and closed-form Pauli shadow estimator -/

section PauliEstimators

variable {ι : Type*} [Fintype ι]

/-- Exact unbiasedness of the real linear shadow estimator `shadowEstimator O`. -/
theorem expect_shadowEstimator [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    PMF.expect (shadowPMF ρ hρ) (shadowEstimator O) = (O * ρ).trace.re := by
  have hC :
      ∑ o : ShadowOutcome ι, ((shadowPMF ρ hρ o).toReal : ℂ) * (O * shadowSnapshot o).trace =
        (O * ρ).trace := by
    conv_rhs => rw [← expect_shadowSnapshot ρ hρ]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun o _ => by
      rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simpa only [PMF.expect, Complex.re_ofReal_mul, shadowEstimator_def] using hre

private def singleQubitPauliEstimator (p : Option PauliBasis) (b : PauliBasis) (s : Bool) : ℝ :=
  match p with
  | none => 1
  | some b' => if b' = b then (if s then -3 else 3) else 0

@[simp]
private theorem singleQubitPauliEstimator_none (b : PauliBasis) (s : Bool) :
    singleQubitPauliEstimator none b s = 1 := by rfl

@[simp]
private theorem singleQubitPauliEstimator_some (b' b : PauliBasis) (s : Bool) :
    singleQubitPauliEstimator (some b') b s =
      if b' = b then (if s then -3 else 3) else 0 := by rfl

/-- Closed-form factorized Pauli shadow estimator `ô_w(b, s) = ∏_i ô_{w_i}(b_i, s_i)`. -/
def pauliShadowEstimator (w : ι → Option PauliBasis) (o : ShadowOutcome ι) : ℝ :=
  ∏ i, singleQubitPauliEstimator (w i) (o.basis i) (o.bits i)

/-- Closed-form conditional evaluation of `pauliShadowEstimator`:
`3^{|w|} ∏_{i ∈ supp(w)} (-1)^{s_i}` when `b` matches `w` on its support, and `0` otherwise. -/
theorem pauliShadowEstimator_eq_ite (w : ι → Option PauliBasis)
    (b : ι → PauliBasis) (s : ι → Bool) :
    pauliShadowEstimator w ⟨b, s⟩ =
      if ∀ i, w i = none ∨ w i = some (b i) then
        (3 : ℝ) ^ pauliWeight w * ∏ i ∈ pauliSupport w, (if s i then (-1 : ℝ) else 1)
      else 0 := by
  change ∏ i, singleQubitPauliEstimator (w i) (b i) (s i) = _
  by_cases hmatch : ∀ i, w i = none ∨ w i = some (b i)
  · have hsupp : pauliSupport w = Finset.univ.filter fun i => (w i).isSome := by
      ext i
      simp [mem_pauliSupport]
    rw [ite_eq_left hmatch, pauliWeight_def, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      hsupp, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases hmatch i with hnone | hsome
    · simp [hnone]
    · rw [hsome]
      cases s i <;> simp
  · rw [ite_eq_right hmatch]
    push Not at hmatch
    rcases hmatch with ⟨i, hne_none, hne_b⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hw : w i with
    | none => exact absurd hw hne_none
    | some b' => exact ite_eq_right fun h => hne_b (by rw [hw, h])

private theorem trace_pauliBasisMatrix_mul_singleQubitSnapshot (b b' : PauliBasis) (s : Bool) :
    (pauliBasisMatrix b' * singleQubitSnapshot b s).trace =
      if b' = b then (if s then -3 else 3) else 0 := by
  rw [singleQubitSnapshot_pauli, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add, trace_pauliBasisMatrix,
    zero_add, Matrix.trace_smul, Matrix.trace_smul, trace_pauliBasisMatrix_mul]
  by_cases h : b' = b
  · subst h
    cases s <;> simp <;> ring
  · simp [h]

private theorem trace_pauliWordMatrix_mul_shadowSnapshot [DecidableEq ι] (w : ι → Option PauliBasis)
    (o : ShadowOutcome ι) :
    (pauliWordMatrix w * shadowSnapshot o).trace = (pauliShadowEstimator w o : ℂ) := by
  rcases o with ⟨b, s⟩
  rw [pauliWordMatrix_def, shadowSnapshot_def, trace_qubitTensor_mul, pauliShadowEstimator,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hw : w i with
  | none => simp
  | some b' =>
    rw [pauliOpMatrix_some, trace_pauliBasisMatrix_mul_singleQubitSnapshot,
      singleQubitPauliEstimator_some]
    by_cases h : b' = b i
    · cases hsi : s i <;> simp [h, hsi]
    · simp [h]

/-- The general `shadowEstimator` evaluated on a Hermitian Pauli string `P_w` coincides with the
closed-form `pauliShadowEstimator w`. -/
theorem shadowEstimator_pauliWordMatrix_eq [DecidableEq ι] (w : ι → Option PauliBasis)
    (o : ShadowOutcome ι) :
    shadowEstimator (pauliWordMatrix w) o = pauliShadowEstimator w o := by
  rw [shadowEstimator_def, trace_pauliWordMatrix_mul_shadowSnapshot, Complex.ofReal_re]

/-- Exact unbiasedness of the closed-form Pauli shadow estimator `ô_w`. -/
theorem expect_pauliShadowEstimator [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (w : ι → Option PauliBasis) :
    PMF.expect (shadowPMF ρ hρ) (pauliShadowEstimator w) = (pauliWordMatrix w * ρ).trace.re := by
  have hfun : pauliShadowEstimator w = shadowEstimator (pauliWordMatrix w) :=
    funext fun o => (shadowEstimator_pauliWordMatrix_eq w o).symm
  exact hfun ▸ expect_shadowEstimator ρ hρ (pauliWordMatrix w)

end PauliEstimators

/-! ### Exact Pauli cross-moments and `3 ^ k` variance -/

private noncomputable def pauliCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Option PauliBasis) (A : Matrix (ι → Bool) (ι → Bool) ℂ) : ℝ :=
  ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (pauliWordMatrix w * A).trace.re

private theorem eq_sum_pauliCoeff_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : A.IsHermitian) :
    A = ∑ w : ι → Option PauliBasis, (pauliCoeff w A : ℂ) • pauliWordMatrix w := by
  conv_lhs => rw [eq_sum_pauliWordMatrix A, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hre : ((pauliWordMatrix w * A).trace.re : ℂ) = (pauliWordMatrix w * A).trace :=
    Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul (isHermitian_pauliWordMatrix w) hA
  rw [smul_smul, pauliCoeff, ← hre]
  push_cast
  rfl

private theorem sum_pauliCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix (ι → Bool) (ι → Bool) ℂ} (hA : A.IsHermitian) :
    ∑ w : ι → Option PauliBasis, (pauliCoeff w A) ^ 2 =
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (A * A).trace.re := by
  have htr : (A * A).trace =
      ((((2 : ℝ) ^ Fintype.card ι) *
        ∑ w : ι → Option PauliBasis, (pauliCoeff w A) ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [eq_sum_pauliCoeff_smul hA]
    rw [Finset.sum_mul, Matrix.trace_sum]
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, trace_pauliWordMatrix_mul]
    simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    exact Finset.sum_congr rfl fun w _ => by ring
  have hre := congrArg Complex.re htr
  rw [Complex.ofReal_re] at hre
  rw [hre]
  field_simp [pow_ne_zero (Fintype.card ι) (by norm_num : (2 : ℝ) ≠ 0)]

private theorem expect_shadowPMF_eq_re_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (f : ShadowOutcome ι → ℝ) :
    PMF.expect (shadowPMF ρ hρ) f =
      ((∑ o : ShadowOutcome ι, (f o : ℂ) • (pauliShadowPOVM ι).effect o) * ρ).trace.re := by
  rw [PMF.expect, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun o _ => by
    rw [shadowPMF_toReal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, mul_comm]

private theorem singleQubit_firstMoment_matrix (b₀ : PauliBasis) :
    (3 : ℂ)⁻¹ • ∑ b : PauliBasis, ∑ s : Bool,
      ((singleQubitPauliEstimator (some b₀) b s : ℝ) : ℂ) • pureState (pauliEigenvec b s) =
      pauliBasisMatrix b₀ := by
  have hinner (b : PauliBasis) :
      ∑ s : Bool, ((singleQubitPauliEstimator (some b₀) b s : ℝ) : ℂ) •
          pureState (pauliEigenvec b s) =
        if b = b₀ then (3 : ℂ) • pauliBasisMatrix b₀ else 0 := by
    by_cases hbb : b = b₀
    · subst hbb
      rw [ite_eq_left rfl, ← sum_sign_smul_pureState_pauliEigenvec b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [singleQubitPauliEstimator_some, ite_eq_left rfl, smul_smul]
      cases s <;> norm_num
    · rw [ite_eq_right hbb]
      exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hbb]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
  norm_num

private theorem singleQubit_secondMoment_matrix (p q : Option PauliBasis) :
    (3 : ℂ)⁻¹ • ∑ b : PauliBasis, ∑ s : Bool,
      ((singleQubitPauliEstimator p b s * singleQubitPauliEstimator q b s : ℝ) : ℂ) •
        pureState (pauliEigenvec b s) =
    if p = none ∨ q = none ∨ p = q then
      (if p.isSome ∧ q.isSome then (3 : ℂ) else 1) • (pauliOpMatrix p * pauliOpMatrix q)
    else 0 := by
  cases p with
  | none =>
    cases q with
    | none =>
      simp only [singleQubitPauliEstimator_none, mul_one, Complex.ofReal_one, one_smul,
        sum_pureState_pauliEigenvec, Finset.sum_const, Finset.card_univ, card_pauliBasis,
        ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, smul_smul, Option.isSome_none,
        Bool.false_eq_true, false_and, ite_false, ite_true, pauliOpMatrix_none, true_or]
      norm_num
    | some b₂ => simpa using singleQubit_firstMoment_matrix b₂
  | some b₁ =>
    cases q with
    | none => simpa using singleQubit_firstMoment_matrix b₁
    | some b₂ =>
      by_cases h12 : b₁ = b₂
      · subst h12
        have hinner (b : PauliBasis) :
            ∑ s : Bool, ((singleQubitPauliEstimator (some b₁) b s *
                singleQubitPauliEstimator (some b₁) b s : ℝ) : ℂ) •
                pureState (pauliEigenvec b s) =
              if b = b₁ then (9 : ℂ) • 1 else 0 := by
          by_cases hbb : b = b₁
          · subst hbb
            have hsq (s : Bool) : ((singleQubitPauliEstimator (some b) b s *
                singleQubitPauliEstimator (some b) b s : ℝ) : ℂ) = 9 := by
              cases s <;> simp <;> norm_num
            simp only [ite_true, hsq, ← Finset.smul_sum, sum_pureState_pauliEigenvec]
          · rw [ite_eq_right hbb]
            exact Finset.sum_eq_zero fun s _ => by simp [Ne.symm hbb]
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul,
          Option.isSome_some, and_self, or_true, pauliOpMatrix_some, pauliBasisMatrix_mul_self]
        norm_num
      · simp [h12]

private def pauliCompatible {ι : Type*} (v w : ι → Option PauliBasis) : Prop :=
  ∀ i : ι, v i = none ∨ w i = none ∨ v i = w i

private instance instDecidablePauliCompatible {ι : Type*} [Fintype ι]
    (v w : ι → Option PauliBasis) : Decidable (pauliCompatible v w) :=
  Fintype.decidableForallFintype

private theorem pauliCompatible_symm {ι : Type*} {v w : ι → Option PauliBasis}
    (h : pauliCompatible v w) : pauliCompatible w v :=
  fun i => (h i).elim (Or.inr ∘ Or.inl) fun h' => h'.elim Or.inl (Or.inr ∘ Or.inr ∘ Eq.symm)

private def pauliOverlap {ι : Type*} [Fintype ι] (v w : ι → Option PauliBasis) : ℕ :=
  (Finset.univ.filter fun i => (v i).isSome ∧ (w i).isSome).card

private theorem pauliOverlap_comm {ι : Type*} [Fintype ι] (v w : ι → Option PauliBasis) :
    pauliOverlap v w = pauliOverlap w v := by
  simp only [pauliOverlap]
  congr 1
  ext i
  simp [and_comm]

private theorem multiQubit_secondMoment_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : ι → Option PauliBasis) :
    ∑ o : ShadowOutcome ι,
      ((pauliShadowEstimator v o * pauliShadowEstimator w o : ℝ) : ℂ) •
        (pauliShadowPOVM ι).effect o =
    if pauliCompatible v w then
      ((3 : ℂ) ^ pauliOverlap v w) • (pauliWordMatrix v * pauliWordMatrix w)
    else 0 := by
  let term (i : ι) (p : PauliBasis × Bool) : Matrix Bool Bool ℂ :=
    (3 : ℂ)⁻¹ • (((singleQubitPauliEstimator (v i) p.1 p.2 *
      singleQubitPauliEstimator (w i) p.1 p.2 : ℝ) : ℂ) • pureState (pauliEigenvec p.1 p.2))
  have hsplit (o : ShadowOutcome ι) :
      ((pauliShadowEstimator v o * pauliShadowEstimator w o : ℝ) : ℂ) •
        (pauliShadowPOVM ι).effect o =
      qubitTensor fun i => term i (o.basis i, o.bits i) := by
    simp only [term, pauliShadowPOVM_effect, smul_smul, qubitTensor_smul]
    congr 1
    simp only [pauliShadowEstimator, Finset.prod_const, Finset.card_univ, inv_pow,
      Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib]
    ring
  have hlhs :
      ∑ o : ShadowOutcome ι,
        ((pauliShadowEstimator v o * pauliShadowEstimator w o : ℝ) : ℂ) •
          (pauliShadowPOVM ι).effect o =
      qubitTensor fun i => (3 : ℂ)⁻¹ • ∑ b : PauliBasis, ∑ s : Bool,
        ((singleQubitPauliEstimator (v i) b s *
          singleQubitPauliEstimator (w i) b s : ℝ) : ℂ) • pureState (pauliEigenvec b s) := by
    simp_rw [hsplit]
    refine (Fintype.sum_equiv (ShadowOutcome.equivFunProd ι) _
      (fun f : ι → PauliBasis × Bool => qubitTensor fun i => term i (f i))
      (fun _ => by simp only [ShadowOutcome.equivFunProd_apply])).trans ?_
    rw [sum_qubitTensor_eq_qubitTensor_sum (A := term)]
    congr 1
    funext i
    simp only [term, ← Finset.smul_sum, Fintype.sum_prod_type]
  rw [hlhs]
  simp_rw [singleQubit_secondMoment_matrix]
  by_cases hcompat : pauliCompatible v w
  · simp only [hcompat, ite_true, hcompat _]
    rw [qubitTensor_smul, pauliWordMatrix_def, pauliWordMatrix_def, qubitTensor_mul]
    congr 1
    rw [pauliOverlap, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · simp only [hcompat, ite_false]
    have ⟨i, hi⟩ : ∃ i : ι, ¬ (v i = none ∨ w i = none ∨ v i = w i) := by
      unfold pauliCompatible at hcompat
      push Not at hcompat
      rcases hcompat with ⟨i, h1, h2, h3⟩
      exact ⟨i, fun h => h.elim h1 fun h' => h'.elim h2 h3⟩
    ext x y
    simp only [qubitTensor_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem expect_pauliEstimator_mul_pauliEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (v w : ι → Option PauliBasis) :
    PMF.expect (shadowPMF ρ hρ) (fun o => pauliShadowEstimator v o * pauliShadowEstimator w o) =
    if pauliCompatible v w then
      (3 : ℝ) ^ pauliOverlap v w * (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re
    else 0 := by
  rw [expect_shadowPMF_eq_re_trace, multiQubit_secondMoment_matrix]
  by_cases hcompat : pauliCompatible v w
  · simp only [hcompat, ite_true, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hcast : (3 : ℂ) ^ pauliOverlap v w = (((3 : ℝ) ^ pauliOverlap v w : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.re_ofReal_mul]
  · simp [hcompat]

/-- Exact second moment of a weight-`k` Pauli shadow estimator: `E[ô_w²] = 3 ^ k`. -/
theorem pauliShadow_secondMoment_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : ι → Option PauliBasis) :
    PMF.expect (shadowPMF ρ hρ) (fun o => (pauliShadowEstimator w o) ^ 2) =
      (3 : ℝ) ^ pauliWeight w := by
  have h := expect_pauliEstimator_mul_pauliEstimator ρ hρ w w
  have hcompat : pauliCompatible w w := fun _ => Or.inr (Or.inr rfl)
  have hov : pauliOverlap w w = pauliWeight w := by
    rw [pauliWeight_def, pauliOverlap]
    congr 1
    ext i
    simp [mem_pauliSupport]
  simp only [hcompat, ite_true, hov, pauliWordMatrix_mul_self, one_mul, hρ.trace_eq_one,
    Complex.one_re, mul_one] at h
  simpa [sq] using h

/-- Exact variance of a weight-`k` Pauli shadow estimator:
`Var(ô_w) = 3 ^ k - (tr(P_w ρ).re)²`. -/
theorem pauliShadow_var_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : ι → Option PauliBasis) :
    PMF.variance (shadowPMF ρ hρ) (pauliShadowEstimator w) =
      (3 : ℝ) ^ pauliWeight w - ((pauliWordMatrix w * ρ).trace.re) ^ 2 := by
  rw [PMF.variance_eq_expect_sq_sub_sq, pauliShadow_secondMoment_eq, expect_pauliShadowEstimator]

/-- Upper bound on the variance of a weight-`k` Pauli shadow estimator: `Var(ô_w) ≤ 3 ^ k`. -/
theorem pauliShadow_var_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : ι → Option PauliBasis) :
    PMF.variance (shadowPMF ρ hρ) (pauliShadowEstimator w) ≤ (3 : ℝ) ^ pauliWeight w := by
  rw [pauliShadow_var_eq]
  linarith [sq_nonneg ((pauliWordMatrix w * ρ).trace.re)]

/-- Exact variance of `shadowEstimator (pauliWordMatrix w)`. -/
theorem shadowEstimator_pauliWordMatrix_var_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : ι → Option PauliBasis) :
    PMF.variance (shadowPMF ρ hρ) (shadowEstimator (pauliWordMatrix w)) =
      (3 : ℝ) ^ pauliWeight w - ((pauliWordMatrix w * ρ).trace.re) ^ 2 := by
  have hfun : shadowEstimator (pauliWordMatrix w) = pauliShadowEstimator w :=
    funext fun o => shadowEstimator_pauliWordMatrix_eq w o
  exact hfun ▸ pauliShadow_var_eq ρ hρ w

/-! ### General `k`-local Hermitian AM–GM variance bound -/

private theorem variance_shadowEstimator_eq_tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    PMF.variance (shadowPMF ρ hρ) (shadowEstimator O) =
      PMF.variance (shadowPMF ρ hρ) (shadowEstimator (tracelessPart O)) := by
  have hshift : shadowEstimator O =
      fun o => shadowEstimator (tracelessPart O) o +
        ((Fintype.card (ι → Bool) : ℂ)⁻¹ * O.trace).re := by
    funext o
    simp only [shadowEstimator_def, tracelessPart_eq, Matrix.sub_mul, Matrix.smul_mul, one_mul,
      Matrix.trace_sub, Matrix.trace_smul, trace_shadowSnapshot, smul_eq_mul, mul_one,
      Complex.sub_re]
    ring
  rw [hshift, PMF.variance_add_const]

/-- An observable `O` is supported on a qubit subset `S` if every Pauli word acting non-trivially
outside `S` has zero Hilbert–Schmidt overlap with `O`. -/
def IsSupportedOn {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  ∀ w : ι → Option PauliBasis, (∃ i : ι, i ∉ S ∧ (w i).isSome) →
    (pauliWordMatrix w * O).trace = 0

/-- Equational specification of `IsSupportedOn`. -/
theorem isSupportedOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    IsSupportedOn S O ↔
      ∀ w : ι → Option PauliBasis, (∃ i : ι, i ∉ S ∧ (w i).isSome) →
        (pauliWordMatrix w * O).trace = 0 := by rfl

/-- An observable `O` is `k`-local if it is supported on some subset `S` of at most `k` qubits. -/
def IsKLocal {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) : Prop :=
  ∃ S : Finset ι, S.card ≤ k ∧ IsSupportedOn S O

/-- Equational specification of `IsKLocal`. -/
theorem isKLocal_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    IsKLocal k O ↔ ∃ S : Finset ι, S.card ≤ k ∧ IsSupportedOn S O := by rfl

private theorem isSupportedOn_tracelessPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Finset ι} {O : Matrix (ι → Bool) (ι → Bool) ℂ} (hS : IsSupportedOn S O) :
    IsSupportedOn S (tracelessPart O) := by
  intro w hw
  rw [tracelessPart_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, hS w hw, zero_sub]
  rcases hw with ⟨i, _, hi⟩
  have htr : (pauliWordMatrix w).trace = 0 := by
    rw [pauliWordMatrix_def, trace_qubitTensor]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hwi : w i with
    | none => simp [hwi] at hi
    | some b =>
      rw [pauliOpMatrix_some]
      exact trace_pauliBasisMatrix b
  simp [htr]

private theorem abs_re_trace_pauliProd_mul_density_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (ι → Bool) (ι → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {v w : ι → Option PauliBasis} (hcompat : pauliCompatible v w) :
    |(pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re| ≤ 1 := by
  let Q (i : ι) : Matrix Bool Bool ℂ := pauliOpMatrix (v i) * pauliOpMatrix (w i)
  have hP : pauliWordMatrix v * pauliWordMatrix w = qubitTensor Q := by
    rw [pauliWordMatrix_def, pauliWordMatrix_def, qubitTensor_mul]
  have hQ (i : ι) : (Q i).IsHermitian ∧ Q i * Q i = 1 := by
    rcases hcompat i with hv | hw | hvw
    · exact ⟨by simp [Q, hv, isHermitian_pauliOpMatrix], by simp [Q, hv]⟩
    · exact ⟨by simp [Q, hw, isHermitian_pauliOpMatrix], by simp [Q, hw]⟩
    · exact ⟨by simp [Q, hvw, Matrix.isHermitian_one], by simp [Q, hvw]⟩
  have hP_herm : (qubitTensor Q).IsHermitian := isHermitian_qubitTensor fun i => (hQ i).1
  have hP_sq : qubitTensor Q * qubitTensor Q = 1 := by
    rw [qubitTensor_mul]
    simp only [fun i => (hQ i).2, qubitTensor_one]
  have hpos_signed (c : ℝ) (hc : c = 1 ∨ c = -1) :
      (0 : ℝ) ≤ ((1 + (c : ℂ) • qubitTensor Q) * ρ).trace.re := by
    have hc2 : (c : ℂ) * (c : ℂ) = 1 := by rcases hc with rfl | rfl <;> norm_num
    have hEq : (1 + (c : ℂ) • qubitTensor Q) =
        (2 : ℂ)⁻¹ • ((1 + (c : ℂ) • qubitTensor Q).conjTranspose *
          (1 + (c : ℂ) • qubitTensor Q)) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        hP_herm.eq, Complex.star_def, Complex.conj_ofReal, add_mul, mul_add, mul_add]
      simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hc2, hP_sq, one_smul]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    exact (hEq ▸ (Matrix.posSemidef_conjTranspose_mul_self _).smul
      (Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩)).re_trace_mul_nonneg hρ.posSemidef
  rw [hP]
  have h1 := hpos_signed 1 (Or.inl rfl)
  have h2 := hpos_signed (-1) (Or.inr rfl)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul, add_mul, one_mul,
    Matrix.neg_mul, Matrix.trace_add, Matrix.trace_neg, hρ.trace_eq_one, Complex.add_re,
    Complex.one_re, Complex.neg_re] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem sum_compatible_three_pow_overlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (v : ι → Option PauliBasis) (hv : ∀ i : ι, i ∉ S → v i = none) :
    ∑ w : ι → Option PauliBasis,
      (if (∀ i : ι, i ∉ S → w i = none) ∧ pauliCompatible v w then
        (3 : ℝ) ^ pauliOverlap v w
      else 0) = (4 : ℝ) ^ S.card := by
  let g : ι → Option PauliBasis → ℝ := fun i p =>
    if i ∈ S then
      if v i = none then 1 else if p = none then 1 else if p = v i then 3 else 0
    else if p = none then 1 else 0
  have hterm (w : ι → Option PauliBasis) :
      (if (∀ i : ι, i ∉ S → w i = none) ∧ pauliCompatible v w then
        (3 : ℝ) ^ pauliOverlap v w
      else 0) = ∏ i : ι, g i (w i) := by
    split_ifs with hcond
    · rcases hcond with ⟨hwS, hcompat⟩
      have hcoord (i : ι) :
          g i (w i) = if (v i).isSome ∧ (w i).isSome then (3 : ℝ) else 1 := by
        by_cases hiS : i ∈ S
        · rcases hcompat i with hc | hc | hc
          · simp [g, hiS, hc]
          · cases hvi : v i <;> simp [g, hiS, hvi, hc]
          · cases hvi : v i <;> simp [g, hiS, hvi, ← hc]
        · simp [g, hiS, hv i hiS, hwS i hiS]
      simp_rw [hcoord]
      rw [pauliOverlap, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    · have hex : ∃ i : ι, g i (w i) = 0 := by
        by_cases hwS : ∀ i : ι, i ∉ S → w i = none
        · have hnc : ¬ pauliCompatible v w := fun hc => hcond ⟨hwS, hc⟩
          unfold pauliCompatible at hnc
          push Not at hnc
          rcases hnc with ⟨i, hvi, hwi, hne⟩
          have hiS : i ∈ S := by_contra fun hnot => hvi (hv i hnot)
          exact ⟨i, by simp [g, hiS, hvi, hwi, Ne.symm hne]⟩
        · push Not at hwS
          rcases hwS with ⟨i, hiS, hwi⟩
          exact ⟨i, by simp [g, hiS, hwi]⟩
      rcases hex with ⟨i, hi⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hfactor (i : ι) : ∑ p : Option PauliBasis, g i p = if i ∈ S then (4 : ℝ) else 1 := by
    rw [Fintype.sum_option, sum_pauliBasis]
    by_cases hiS : i ∈ S
    · cases hvi : v i with
      | none =>
        simp [g, hiS, hvi]
        norm_num
      | some b => cases b <;> simp [g, hiS, hvi] <;> norm_num
    · simp [g, hiS]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem expect_sq_shadowEstimator_eq_sum_pauliCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (A : Matrix (ι → Bool) (ι → Bool) ℂ) (hA : A.IsHermitian) :
    PMF.expect (shadowPMF ρ hρ) (fun o => (shadowEstimator A o) ^ 2) =
      ∑ v : ι → Option PauliBasis, ∑ w : ι → Option PauliBasis,
        pauliCoeff v A * pauliCoeff w A *
          (if pauliCompatible v w then
            (3 : ℝ) ^ pauliOverlap v w * (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re
          else 0) := by
  have hest (o : ShadowOutcome ι) :
      shadowEstimator A o =
        ∑ w : ι → Option PauliBasis, pauliCoeff w A * pauliShadowEstimator w o := by
    rw [shadowEstimator_def]
    conv_lhs => rw [eq_sum_pauliCoeff_smul hA]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun w _ => by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliWordMatrix_mul_shadowSnapshot,
        ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [PMF.expect]
  simp_rw [hest]
  calc ∑ o : ShadowOutcome ι, (shadowPMF ρ hρ o).toReal *
          (∑ w : ι → Option PauliBasis, pauliCoeff w A * pauliShadowEstimator w o) ^ 2
      = ∑ v : ι → Option PauliBasis, ∑ w : ι → Option PauliBasis,
          pauliCoeff v A * pauliCoeff w A *
            ∑ o : ShadowOutcome ι, (shadowPMF ρ hρ o).toReal *
              (pauliShadowEstimator v o * pauliShadowEstimator w o) := by sum_ring
    _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by
        rw [← PMF.expect, expect_pauliEstimator_mul_pauliEstimator]

private theorem sum_symm_amgm_le {α : Type*} [Fintype α] (c : α → ℝ) (W : α → α → ℝ)
    (hW_nn : ∀ v w, 0 ≤ W v w) (hW_symm : ∀ v w, W w v = W v w)
    (B : α → α → ℝ) (hB : ∀ v w, |B v w| ≤ 1) :
    ∑ v, ∑ w, c v * c w * (W v w * B v w) ≤ ∑ v, c v ^ 2 * ∑ w, W v w := by
  have hle : ∑ v, ∑ w, c v * c w * (W v w * B v w) ≤
      ∑ v, ∑ w, (c v ^ 2 + c w ^ 2) / 2 * W v w := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
    have h1 : |c v * c w * B v w| ≤ |c v| * |c w| := by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (hB v w)
    have habs : c v * c w * B v w ≤ (c v ^ 2 + c w ^ 2) / 2 := by
      nlinarith [le_abs_self (c v * c w * B v w), sq_nonneg (|c v| - |c w|),
        sq_abs (c v), sq_abs (c w)]
    nlinarith [mul_le_mul_of_nonneg_right habs (hW_nn v w)]
  have hswap : ∑ v, ∑ w, c w ^ 2 * W v w = ∑ v, ∑ w, c v ^ 2 * W v w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by rw [hW_symm]
  have hsymm : ∑ v, ∑ w, (c v ^ 2 + c w ^ 2) / 2 * W v w = ∑ v, c v ^ 2 * ∑ w, W v w := by
    calc ∑ v, ∑ w, (c v ^ 2 + c w ^ 2) / 2 * W v w
        = (∑ v, ∑ w, c v ^ 2 * W v w) / 2 + (∑ v, ∑ w, c w ^ 2 * W v w) / 2 := by sum_ring
      _ = ∑ v, c v ^ 2 * ∑ w, W v w := by
          rw [hswap]
          sum_ring
  exact hsymm ▸ hle

private theorem localShadow_secondMoment_traceless_le_hs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {k : ℕ} (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hO : O.IsHermitian) (hloc : IsKLocal k O) :
    PMF.expect (shadowPMF ρ hρ) (fun o => (shadowEstimator (tracelessPart O) o) ^ 2) ≤
      (4 : ℝ) ^ k * ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        (tracelessPart O * tracelessPart O).trace.re := by
  rcases hloc with ⟨S, hSk, hSO⟩
  set O₀ : Matrix (ι → Bool) (ι → Bool) ℂ := tracelessPart O
  have hO₀ : O₀.IsHermitian := isHermitian_tracelessPart hO
  have hSO₀ : IsSupportedOn S O₀ := isSupportedOn_tracelessPart hSO
  rw [expect_sq_shadowEstimator_eq_sum_pauliCoeff ρ hρ O₀ hO₀]
  have hzero_out (w : ι → Option PauliBasis) (hnot : ¬ (∀ i : ι, i ∉ S → w i = none)) :
      pauliCoeff w O₀ = 0 := by
    push Not at hnot
    rcases hnot with ⟨i, hiS, hwi⟩
    rw [pauliCoeff, hSO₀ w ⟨i, hiS, Option.isSome_iff_ne_none.mpr hwi⟩, Complex.zero_re, mul_zero]
  let W (v w : ι → Option PauliBasis) : ℝ :=
    if (∀ i : ι, i ∉ S → v i = none) ∧ (∀ i : ι, i ∉ S → w i = none) ∧ pauliCompatible v w then
      (3 : ℝ) ^ pauliOverlap v w
    else 0
  let B (v w : ι → Option PauliBasis) : ℝ :=
    if pauliCompatible v w then (pauliWordMatrix v * pauliWordMatrix w * ρ).trace.re else 0
  calc _ = ∑ v, ∑ w, pauliCoeff v O₀ * pauliCoeff w O₀ * (W v w * B v w) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        dsimp only [W, B]
        by_cases hvS : ∀ i : ι, i ∉ S → v i = none
        · by_cases hwS : ∀ i : ι, i ∉ S → w i = none
          · by_cases hc : pauliCompatible v w
            · rw [ite_eq_left hc, ite_eq_left ⟨hvS, hwS, hc⟩, ite_eq_left hc]
            · rw [ite_eq_right hc, ite_eq_right (fun ⟨_, _, h⟩ => hc h), zero_mul]
          · simp [hzero_out w hwS]
        · simp [hzero_out v hvS]
    _ ≤ ∑ v, (pauliCoeff v O₀) ^ 2 * ∑ w, W v w := by
        refine sum_symm_amgm_le (fun v => pauliCoeff v O₀) W
          (fun v w => by dsimp only [W]; split_ifs <;> positivity)
          (fun v w => by
            dsimp only [W]
            rw [pauliOverlap_comm w v]
            have hcs : pauliCompatible w v ↔ pauliCompatible v w :=
              ⟨pauliCompatible_symm, pauliCompatible_symm⟩
            exact if_congr (by tauto) rfl rfl)
          B (fun v w => by
            dsimp only [B]
            split_ifs with hc
            · exact abs_re_trace_pauliProd_mul_density_le_one hρ hc
            · norm_num)
    _ = (4 : ℝ) ^ S.card * ∑ v, (pauliCoeff v O₀) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hvS : ∀ i : ι, i ∉ S → v i = none
        · have hWsum : ∑ w, W v w = (4 : ℝ) ^ S.card :=
            (Finset.sum_congr rfl fun w _ => if_congr (and_iff_right hvS) rfl rfl).trans
              (sum_compatible_three_pow_overlap S v hvS)
          rw [hWsum, mul_comm]
        · simp [hzero_out v hvS]
    _ ≤ (4 : ℝ) ^ k * ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (O₀ * O₀).trace.re := by
        rw [sum_pauliCoeff_sq hO₀, mul_assoc]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hSk) ?_
        rw [← sum_pauliCoeff_sq hO₀]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- General `k`-local Hermitian AM–GM Hilbert–Schmidt variance bound
([Huang, Kueng, and Preskill][HuangKuengPreskill2020]):
for any Hermitian `O` supported on at most `k` qubits,
`Var(tr(O ρ̂)) ≤ 4 ^ k * 2^{-|ι|} * tr(O₀²)`. -/
theorem localShadow_var_le_hs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {k : ℕ} (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hO : O.IsHermitian) (hloc : IsKLocal k O) :
    PMF.variance (shadowPMF ρ hρ) (shadowEstimator O) ≤
      (4 : ℝ) ^ k * ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        (tracelessPart O * tracelessPart O).trace.re := by
  rw [variance_shadowEstimator_eq_tracelessPart ρ hρ O]
  exact (PMF.variance_le_expect_sq (shadowPMF ρ hρ) (shadowEstimator (tracelessPart O))).trans
    (localShadow_secondMoment_traceless_le_hs ρ hρ O hO hloc)

/-! ### Hilbert–Schmidt to spectral-norm bound (`min ‖O₀‖_∞² ‖O‖_∞²`) -/

section SpectralNorm
open scoped Matrix.Norms.L2Operator

private theorem trace_tracelessPart_sq_re_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    (tracelessPart O * tracelessPart O).trace.re ≤ (O * O).trace.re := by
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htrC :
      (tracelessPart O * tracelessPart O).trace =
        (O * O).trace - (Fintype.card ι : ℂ)⁻¹ * O.trace ^ 2 := by
    simp only [tracelessPart_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul]
    field_simp [hd]
    ring
  have hOtr : (O.trace.re : ℂ) = O.trace := hO.ofReal_re_trace
  have hre :
      (tracelessPart O * tracelessPart O).trace.re =
        (O * O).trace.re - (Fintype.card ι : ℝ)⁻¹ * (O.trace.re) ^ 2 := by
    have h := congrArg Complex.re htrC
    rw [← hOtr] at h
    simpa [Complex.sub_re, Complex.mul_re, sq] using h
  nlinarith [mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι))) (sq_nonneg O.trace.re)]

private theorem trace_mul_self_re_le_card_mul_opNorm_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re ≤ (Fintype.card κ : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by
  have htr : (A * A).trace.re = ∑ x : κ, ∑ y : κ, ‖A y x‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hxy : A x y = star (A y x) := by
      simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hA.eq x) y).symm
    rw [hxy, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  have hcol (x : κ) : ∑ y : κ, ‖A y x‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by
    let e : EuclideanSpace ℂ κ := PiLp.single (2 : ENNReal) x (1 : ℂ)
    have hvec : ∑ y : κ, ‖A y x‖ ^ 2 =
        ‖(EuclideanSpace.equiv κ ℂ).symm (A.mulVec e.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun y _ => by simp [e]
    have he_norm : ‖e‖ = 1 := by
      change ‖(PiLp.single (2 : ENNReal) x (1 : ℂ) : EuclideanSpace ℂ κ)‖ = 1
      simp [PiLp.norm_single]
    rw [hvec, Matrix.l2_opNorm_toEuclideanCLM]
    have hle := Matrix.l2_opNorm_mulVec A e
    rw [he_norm, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc ∑ x : κ, ∑ y : κ, ‖A y x‖ ^ 2
      ≤ ∑ _x : κ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := Finset.sum_le_sum fun x _ => hcol x
    _ = (Fintype.card κ : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ^ 2 := by simp

private theorem normalized_hs_tracelessPart_le_min_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix (ι → Bool) (ι → Bool) ℂ} (hO : O.IsHermitian) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (tracelessPart O * tracelessPart O).trace.re ≤
      min (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart O)‖ ^ 2)
        (‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ^ 2) := by
  have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  refine le_min ((inv_mul_le_iff₀ hpos).mpr ?_) ((inv_mul_le_iff₀ hpos).mpr ?_)
  · simpa only [hcard] using trace_mul_self_re_le_card_mul_opNorm_sq (isHermitian_tracelessPart hO)
  · exact (trace_tracelessPart_sq_re_le hO).trans
      (by simpa only [hcard] using trace_mul_self_re_le_card_mul_opNorm_sq hO)

/-- Spectral-norm form of the `k`-local Hermitian variance bound
([Huang, Kueng, and Preskill][HuangKuengPreskill2020]):
for any `k`-local Hermitian observable `O`,
`Var(tr(O ρ̂)) ≤ 4 ^ k * min (‖O₀‖_∞²) (‖O‖_∞²)`. -/
theorem localShadow_var_le_min_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {k : ℕ} (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hO : O.IsHermitian) (hloc : IsKLocal k O) :
    PMF.variance (shadowPMF ρ hρ) (shadowEstimator O) ≤
      (4 : ℝ) ^ k *
        min (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart O)‖ ^ 2)
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ^ 2) := by
  have h1 := localShadow_var_le_hs ρ hρ O hO hloc
  rw [mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (normalized_hs_tracelessPart_le_min_opNorm_sq hO)
    (by positivity))

end SpectralNorm

/-! ### Guarded median-of-means schedules and simultaneous sample complexity -/

section MedianOfMeans

/-- Guarded batch size `K ≥ 1` for Median-of-Means with variance cap `V` and accuracy `ε`. -/
noncomputable def shadowBatchSize (V ε : ℝ) : ℕ :=
  max 1 ⌈3 * V / ε ^ 2⌉₊

/-- Definitional unfolding lemma for `shadowBatchSize`. -/
@[simp]
theorem shadowBatchSize_eq (V ε : ℝ) :
    shadowBatchSize V ε = max 1 ⌈3 * V / ε ^ 2⌉₊ := by rfl

/-- The guarded batch size `shadowBatchSize V ε` is always at least `1`. -/
theorem one_le_shadowBatchSize (V ε : ℝ) : 1 ≤ shadowBatchSize V ε :=
  Nat.le_max_left 1 _

private theorem shadowBatchSize_le {V : ℝ} (hV : 0 ≤ V) (ε : ℝ) :
    (shadowBatchSize V ε : ℝ) ≤ 3 * V / ε ^ 2 + 1 := by
  have hx : 0 ≤ 3 * V / ε ^ 2 := div_nonneg (by linarith) (sq_nonneg ε)
  rw [shadowBatchSize_eq, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (le_of_lt (Nat.ceil_lt_add_one hx))

/-- Guarded median-round half-count `r ≥ 1` for `M` observables and failure probability `δ`,
producing `2 * r` independent groups with failure probability `(8 / 9) ^ r ≤ δ / M`. -/
noncomputable def shadowMedianRounds (M : ℕ) (δ : ℝ) : ℕ :=
  max 1 ⌈Real.log ((M : ℝ) / δ) / Real.log (9 / 8)⌉₊

/-- Definitional unfolding lemma for `shadowMedianRounds`. -/
@[simp]
theorem shadowMedianRounds_eq (M : ℕ) (δ : ℝ) :
    shadowMedianRounds M δ = max 1 ⌈Real.log ((M : ℝ) / δ) / Real.log (9 / 8)⌉₊ := by rfl

/-- The guarded median-round half-count `shadowMedianRounds M δ` is always at least `1`. -/
theorem one_le_shadowMedianRounds (M : ℕ) (δ : ℝ) : 1 ≤ shadowMedianRounds M δ :=
  Nat.le_max_left 1 _

private theorem log_nine_eighths_pos : (0 : ℝ) < Real.log (9 / 8) :=
  Real.log_pos (by norm_num)

private theorem one_ninth_le_log_nine_eighths : (1 / 9 : ℝ) ≤ Real.log (9 / 8) := by
  have h1 : (8 / 9 : ℝ) ≤ (Real.exp (1 / 9 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 / 9 : ℝ))]
  have hexp : Real.exp (1 / 9 : ℝ) ≤ 9 / 8 := by
    simpa [inv_inv] using inv_anti₀ (by norm_num : (0 : ℝ) < 8 / 9) h1
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp

private theorem mul_eight_ninths_pow_shadowMedianRounds_le {M : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (M : ℝ) * (8 / 9) ^ shadowMedianRounds M δ ≤ δ := by
  by_cases hM : M = 0
  · simp [hM, hδ.le]
  · set r := shadowMedianRounds M δ
    have hr : Real.log ((M : ℝ) / δ) / Real.log (9 / 8) ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_max_right 1 _)
    have hlog : Real.log ((M : ℝ) / δ) ≤ Real.log ((9 / 8 : ℝ) ^ r) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ log_nine_eighths_pos).mp hr
    have hmul : (M : ℝ) ≤ (9 / 8 : ℝ) ^ r * δ :=
      (div_le_iff₀ hδ).mp ((Real.log_le_log_iff
        (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)) hδ) (pow_pos (by norm_num) _)).mp hlog)
    calc (M : ℝ) * (8 / 9) ^ r
        ≤ ((9 / 8 : ℝ) ^ r * δ) * (8 / 9) ^ r :=
          mul_le_mul_of_nonneg_right hmul (pow_nonneg (by norm_num) _)
      _ = δ * ((9 / 8 * (8 / 9) : ℝ) ^ r) := by
          rw [mul_pow]
          ring
      _ = δ := by norm_num

private theorem shadowMedianRounds_le (M : ℕ) (δ : ℝ) :
    (shadowMedianRounds M δ : ℝ) ≤ 9 * max 0 (Real.log ((M : ℝ) / δ)) + 1 := by
  set x : ℝ := Real.log ((M : ℝ) / δ) / Real.log (9 / 8)
  have hbound : max 0 x ≤ 9 * max 0 (Real.log ((M : ℝ) / δ)) :=
    max_le (by positivity) <|
      calc x ≤ max 0 (Real.log ((M : ℝ) / δ)) / Real.log (9 / 8) :=
            div_le_div_of_nonneg_right (le_max_right _ _) log_nine_eighths_pos.le
        _ ≤ max 0 (Real.log ((M : ℝ) / δ)) / (1 / 9) :=
            div_le_div_of_nonneg_left (le_max_left _ _) (by norm_num) one_ninth_le_log_nine_eighths
        _ = 9 * max 0 (Real.log ((M : ℝ) / δ)) := by ring
  rw [shadowMedianRounds_eq, Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith [le_max_left (0 : ℝ) (Real.log ((M : ℝ) / δ))]) ?_
  by_cases hx : 0 ≤ x
  · linarith [Nat.ceil_lt_add_one hx, le_max_right (0 : ℝ) x]
  · rw [Nat.ceil_eq_zero.mpr (le_of_lt (not_le.mp hx)), Nat.cast_zero]
    linarith [le_max_left (0 : ℝ) (Real.log ((M : ℝ) / δ))]

private theorem hkp_medianOfMeans_prob_le {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : β → α → ℝ) {V ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hvar : ∀ j : β, PMF.variance p (g j) ≤ V) :
    ((medianOfMeansPMF p (shadowMedianRounds (Fintype.card β) δ)
        (shadowBatchSize V ε)).toOuterMeasure
      {ω | ∃ j : β, ε < |medianOfMeans (g j) ω - PMF.expect p (g j)|}).toReal ≤ δ := by
  have h3V : 3 * V ≤ (shadowBatchSize V ε : ℝ) * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε)).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right 1 _)))
  exact (pmf_medianOfMeans_simultaneous_le p g
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_shadowBatchSize V ε)) hε.le
    (fun j => by linarith [hvar j])).trans (mul_eight_ninths_pow_shadowMedianRounds_le hδ)

/-- Total copy-count budget `2 * r * K ≤ 84 * V * log(M / δ) / ε ^ 2` for the oblivious
schedule `r = shadowMedianRounds M δ`, `K = shadowBatchSize V ε` when `ε ^ 2 ≤ V` and
`2 * δ ≤ M`. -/
theorem two_mul_shadowMedianRounds_mul_shadowBatchSize_le {M : ℕ} {V ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hregV : ε ^ 2 ≤ V) (hregM : 2 * δ ≤ (M : ℝ)) :
    (2 * shadowMedianRounds M δ * shadowBatchSize V ε : ℝ) ≤
      84 * V * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  have hlog : (0.6931471803 : ℝ) < Real.log ((M : ℝ) / δ) :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr hregM))
  have hVε : 1 ≤ V / ε ^ 2 := (one_le_div (sq_pos_of_pos hε)).mpr hregV
  have hdiv : 3 * V / ε ^ 2 = 3 * (V / ε ^ 2) := by ring
  have h1 : (shadowMedianRounds M δ : ℝ) ≤ (21 / 2 : ℝ) * Real.log ((M : ℝ) / δ) := by
    have := shadowMedianRounds_le M δ
    rw [max_eq_right (by linarith)] at this
    linarith
  have h2 : (shadowBatchSize V ε : ℝ) ≤ 4 * (V / ε ^ 2) := by
    linarith [shadowBatchSize_le (le_trans (sq_nonneg ε) hregV) ε]
  have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
  calc (2 * shadowMedianRounds M δ * shadowBatchSize V ε : ℝ)
      ≤ 2 * (((21 / 2 : ℝ) * Real.log ((M : ℝ) / δ)) * (4 * (V / ε ^ 2))) := by linarith
    _ = 84 * V * Real.log ((M : ℝ) / δ) / ε ^ 2 := by ring

/-- Generic oblivious median-of-means simultaneous sample-complexity theorem for any collection
of `M` unbiased estimators with variance at most `V`. -/
theorem shadow_sampleComplexity_of_variance_le {α : Type*} [Fintype α] (p : PMF α)
    {M : ℕ} (g : Fin M → α → ℝ) (μ : Fin M → ℝ) {V ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hregV : ε ^ 2 ≤ V) (hregM : 2 * δ ≤ (M : ℝ))
    (hunbiased : ∀ m : Fin M, PMF.expect p (g m) = μ m)
    (hvar : ∀ m : Fin M, PMF.variance p (g m) ≤ V) :
    ((medianOfMeansPMF p (shadowMedianRounds M δ) (shadowBatchSize V ε)).toOuterMeasure
      {ω | ∃ m : Fin M, ε < |medianOfMeans (g m) ω - μ m|}).toReal ≤ δ ∧
      (2 * shadowMedianRounds M δ * shadowBatchSize V ε : ℝ) ≤
        84 * V * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  refine ⟨?_, two_mul_shadowMedianRounds_mul_shadowBatchSize_le hε hδ hregV hregM⟩
  have hprob := hkp_medianOfMeans_prob_le p g hε hδ hvar
  rw [Fintype.card_fin] at hprob
  simpa only [hunbiased] using hprob

/-- Exact concrete sample-complexity parameters for `M = 10^6` weight-`≤ 3` Pauli observables
at accuracy `ε = 1 / 20` (`0.05`) and failure probability `δ = 1 / 100` (`0.01`):
`K = 32400`, `r = 157`, and total copies `2 * r * K = 10173600`. -/
theorem hkp_pauli_witness_params :
    shadowBatchSize ((3 : ℝ) ^ 3) (1 / 20) = 32400 ∧
      shadowMedianRounds (10 ^ 6) (1 / 100) = 157 ∧
      2 * shadowMedianRounds (10 ^ 6) (1 / 100) * shadowBatchSize ((3 : ℝ) ^ 3) (1 / 20) =
        10173600 := by
  have hK : shadowBatchSize ((3 : ℝ) ^ 3) (1 / 20) = 32400 := by
    rw [shadowBatchSize_eq, show 3 * ((3 : ℝ) ^ 3) / (1 / 20 : ℝ) ^ 2 = (32400 : ℕ) by norm_num,
      Nat.ceil_natCast]
    norm_num
  have hr : shadowMedianRounds (10 ^ 6) (1 / 100) = 157 := by
    rw [shadowMedianRounds_eq, show (((10 ^ 6 : ℕ) : ℝ) / (1 / 100 : ℝ)) = (10 : ℝ) ^ 8 by norm_num]
    have hlow : (156 : ℝ) < Real.log ((10 : ℝ) ^ 8) / Real.log (9 / 8) := by
      rw [lt_div_iff₀ log_nine_eighths_pos, ← Nat.cast_ofNat (n := 156), ← Real.log_pow]
      exact Real.log_lt_log (pow_pos (by norm_num) _) (by norm_num)
    have hhigh : Real.log ((10 : ℝ) ^ 8) / Real.log (9 / 8) ≤ (157 : ℝ) := by
      rw [div_le_iff₀ log_nine_eighths_pos, ← Nat.cast_ofNat (n := 157), ← Real.log_pow]
      exact Real.log_le_log (by norm_num) (by norm_num)
    rw [(Nat.ceil_eq_iff (by norm_num : 157 ≠ 0)).mpr ⟨by simpa using hlow, hhigh⟩]
    norm_num
  exact ⟨hK, hr, by rw [hK, hr]⟩

/-- Concrete simultaneous sample-complexity witness at `M = 10^6`, `k = 3`, `ε = 1 / 20`,
`δ = 1 / 100`: `r = 157` (`314` groups) and `K = 32400` (`10,173,600` total copies) suffice
simultaneously for any `10^6` unbiased estimators with variance at most `3^3 = 27`. -/
theorem hkp_pauli_witness_million {α : Type*} [Fintype α] (p : PMF α)
    (g : Fin (10 ^ 6) → α → ℝ) (μ : Fin (10 ^ 6) → ℝ)
    (hunbiased : ∀ m : Fin (10 ^ 6), PMF.expect p (g m) = μ m)
    (hvar : ∀ m : Fin (10 ^ 6), PMF.variance p (g m) ≤ (3 : ℝ) ^ 3) :
    ((medianOfMeansPMF p 157 32400).toOuterMeasure
      {ω | ∃ m : Fin (10 ^ 6), (1 / 20 : ℝ) < |medianOfMeans (g m) ω - μ m|}).toReal ≤
      1 / 100 := by
  have ⟨hK, hr, _⟩ := hkp_pauli_witness_params
  have hprob := hkp_medianOfMeans_prob_le p g (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (0 : ℝ) < 1 / 100) hvar
  rw [Fintype.card_fin, hr, hK] at hprob
  simpa only [hunbiased] using hprob

end MedianOfMeans

/-! ### End-to-end quantum simultaneous sample-complexity guarantees -/

/-- **Simultaneous Classical Shadow Sample Complexity (Pauli Observables)**
([Huang, Kueng, and Preskill][HuangKuengPreskill2020], Theorem 1, Eqs. (S13)–(S14), p. 13, and
Lemma 3, Eq. (S50), p. 26; local single-qubit randomized Pauli ensemble, registered under
`huang-kueng-preskill-classical-shadows`):
for any `ι`-qubit quantum state `ρ` and any `M` weight-`≤ k` Pauli observables `w`, randomized
Pauli classical shadows (`shadowPMF ρ hρ`) with median-of-means estimation at the oblivious
schedule `r = shadowMedianRounds M δ`, `K = shadowBatchSize ((3 : ℝ) ^ k) ε` simultaneously
estimate all `M` expectation values `tr(P_{w m} ρ).re` to additive error `≤ ε` with failure
probability `≤ δ` using at most `84 * 3 ^ k * log(M / δ) / ε ^ 2` copies of `ρ`, independent of
`ρ`, `w`, and `Fintype.card ι`. Uses `2 * r` median groups with `(8 / 9) ^ r` decay (`max 1`
guarded schedule functions) under the explicit regime `0 < ε ≤ 1`, `0 < δ`, and `2 * δ ≤ M`. -/
theorem pauliShadow_sampleComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {M k : ℕ} (w : Fin M → (ι → Option PauliBasis))
    (hw : ∀ m : Fin M, pauliWeight (w m) ≤ k)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hMδ : 2 * δ ≤ (M : ℝ)) :
    ((medianOfMeansPMF (shadowPMF ρ hρ) (shadowMedianRounds M δ)
        (shadowBatchSize ((3 : ℝ) ^ k) ε)).toOuterMeasure
      {ω | ∃ m : Fin M,
        ε < |medianOfMeans (pauliShadowEstimator (w m)) ω -
          (pauliWordMatrix (w m) * ρ).trace.re|}).toReal ≤ δ ∧
      (2 * shadowMedianRounds M δ * shadowBatchSize ((3 : ℝ) ^ k) ε : ℝ) ≤
        84 * (3 : ℝ) ^ k * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  refine shadow_sampleComplexity_of_variance_le (shadowPMF ρ hρ)
    (fun m => pauliShadowEstimator (w m)) (fun m => (pauliWordMatrix (w m) * ρ).trace.re)
    hε hδ (le_trans (by nlinarith) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)))
    hMδ (fun m => expect_pauliShadowEstimator ρ hρ (w m)) fun m =>
      (pauliShadow_var_le ρ hρ (w m)).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (hw m))

/-- **Simultaneous Classical Shadow Sample Complexity (`k`-Local Hermitian Observables)**
([Huang, Kueng, and Preskill][HuangKuengPreskill2020], Theorem 1, Eqs. (S13)–(S14), p. 13, and
Proposition 3, Eq. (S51), p. 26, proof pp. 26–27; local single-qubit randomized Pauli ensemble,
registered under `huang-kueng-preskill-classical-shadows`):
for any `ι`-qubit quantum state `ρ` and any `M` `k`-local Hermitian observables `O m` with
spectral norm `‖Matrix.toEuclideanCLM (𝕜 := ℂ) (O m)‖ ≤ B`, randomized Pauli classical shadows
with median-of-means estimation at the oblivious schedule `r = shadowMedianRounds M δ`,
`K = shadowBatchSize ((4 : ℝ) ^ k * B ^ 2) ε` simultaneously estimate all `M` expectation values
`tr(O m * ρ).re` to additive error `≤ ε` with failure probability `≤ δ` using at most
`84 * (4 ^ k * B ^ 2) * log(M / δ) / ε ^ 2` copies of `ρ`, independent of `ρ`, `O`, and
`Fintype.card ι`. Uses `2 * r` median groups with `(8 / 9) ^ r` decay (`max 1` guarded schedule
functions) under the explicit regime `0 < ε ≤ B`, `0 < δ`, and `2 * δ ≤ M`. -/
theorem localShadow_sampleComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    {M k : ℕ} (O : Fin M → Matrix (ι → Bool) (ι → Bool) ℂ)
    (hH : ∀ m : Fin M, (O m).IsHermitian) (hloc : ∀ m : Fin M, IsKLocal k (O m))
    {B ε δ : ℝ} (hB : ∀ m : Fin M, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (O m)‖ ≤ B)
    (hε : 0 < ε) (hεB : ε ≤ B) (hδ : 0 < δ) (hMδ : 2 * δ ≤ (M : ℝ)) :
    ((medianOfMeansPMF (shadowPMF ρ hρ) (shadowMedianRounds M δ)
        (shadowBatchSize ((4 : ℝ) ^ k * B ^ 2) ε)).toOuterMeasure
      {ω | ∃ m : Fin M,
        ε < |medianOfMeans (shadowEstimator (O m)) ω - (O m * ρ).trace.re|}).toReal ≤ δ ∧
      (2 * shadowMedianRounds M δ * shadowBatchSize ((4 : ℝ) ^ k * B ^ 2) ε : ℝ) ≤
        84 * ((4 : ℝ) ^ k * B ^ 2) * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  have hregV : ε ^ 2 ≤ (4 : ℝ) ^ k * B ^ 2 := by
    nlinarith [sq_le_sq' (by linarith) hεB, one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 4),
      sq_nonneg B]
  refine shadow_sampleComplexity_of_variance_le (shadowPMF ρ hρ)
    (fun m => shadowEstimator (O m)) (fun m => (O m * ρ).trace.re)
    hε hδ hregV hMδ (fun m => expect_shadowEstimator ρ hρ (O m)) fun m =>
      (localShadow_var_le_min_opNorm_sq ρ hρ (O m) (hH m) (hloc m)).trans
        (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hB m) 2)) (pow_nonneg (by norm_num) k))

/-- **Concrete Million-Observable Quantum Witness (`M = 10^6, k = 3, ε = 1/20, δ = 1/100`):**
for any `ι`-qubit quantum state `ρ` and any `10^6` Pauli observables of weight at most `3`,
`2 * 157 * 32400 = 10,173,600` classical shadow copies suffice for simultaneous additive accuracy
`1 / 20` with failure probability at most `1 / 100`. -/
theorem pauliShadow_sampleComplexity_million_witness {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (hρ : IsDensityMatrix ρ)
    (w : Fin (10 ^ 6) → (ι → Option PauliBasis))
    (hw : ∀ m : Fin (10 ^ 6), pauliWeight (w m) ≤ 3) :
    ((medianOfMeansPMF (shadowPMF ρ hρ) 157 32400).toOuterMeasure
      {ω | ∃ m : Fin (10 ^ 6),
        (1 / 20 : ℝ) < |medianOfMeans (pauliShadowEstimator (w m)) ω -
          (pauliWordMatrix (w m) * ρ).trace.re|}).toReal ≤ 1 / 100 :=
  hkp_pauli_witness_million (shadowPMF ρ hρ)
    (fun m => pauliShadowEstimator (w m)) (fun m => (pauliWordMatrix (w m) * ρ).trace.re)
    (fun m => expect_pauliShadowEstimator ρ hρ (w m)) fun m =>
      (pauliShadow_var_le ρ hρ (w m)).trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (hw m))

/-! ### General classical shadow sample complexity and projective 3-design specialization -/

section GeneralAndClifford

/-- Variance of any `ShadowEnsemble` observable estimator is bounded by the shadow norm squared
of `tracelessPart O` ([HuangKuengPreskill2020], Lemma 1, Eq. (S6), p. 11). -/
private theorem variance_shadowEnsemble_estimator_le {ι ω : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ω] (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (O : Matrix ι ι ℂ) :
    PMF.variance (E.toPOVM.measureDensity ρ hρ) (fun ub => (O * E.snapshot M_inv ub).trace.re) ≤
      E.shadowNormSq M_inv (tracelessPart O) := by
  have hprob (ub : ω × ι) :
      (E.toPOVM.measureDensity ρ hρ ub).toReal = E.toPOVM.densityProb ρ ub := by
    rw [POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (E.toPOVM.densityProb_nonneg hρ.posSemidef ub)]
  have hexp :
      PMF.expect (E.toPOVM.measureDensity ρ hρ) (fun ub => (O * E.snapshot M_inv ub).trace.re) =
        (O * ρ).trace.re := by
    simp only [PMF.expect, hprob]
    exact E.expect_estimator M_inv hinv O hρ
  simp only [PMF.variance, hexp, hprob]
  exact E.variance_estimator_le_shadowNormSq M_inv hinv O hρ

/-- **General Classical Shadow Sample Complexity** ([HuangKuengPreskill2020], Theorem 1,
Eqs. (S13)–(S14), p. 13): for any shadow ensemble `E` with channel left inverse `M_inv`, any
density matrix `ρ`, and any `M` observables `O m` with
`E.shadowNormSq M_inv (tracelessPart (O m)) ≤ V`, median-of-means estimation with oblivious schedule
`r = shadowMedianRounds M δ`, `K = shadowBatchSize V ε` simultaneously estimates all `M`
expectation values `Re Tr(O m * ρ)` within additive error `ε` with failure probability `≤ δ`
using at most `84 * V * log(M / δ) / ε ^ 2` copies of `ρ`. -/
theorem unitaryShadow_sampleComplexity {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω]
    (E : ShadowEnsemble ι ω) (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hinv : ∀ A, M_inv (E.channel A) = A) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    {M : ℕ} (O : Fin M → Matrix ι ι ℂ) {V ε δ : ℝ} (hV : ∀ m : Fin M,
      E.shadowNormSq M_inv (tracelessPart (O m)) ≤ V)
    (hε : 0 < ε) (hδ : 0 < δ) (hregV : ε ^ 2 ≤ V) (hMδ : 2 * δ ≤ (M : ℝ)) :
    ((medianOfMeansPMF (E.toPOVM.measureDensity ρ hρ) (shadowMedianRounds M δ)
        (shadowBatchSize V ε)).toOuterMeasure
      {x | ∃ m : Fin M,
        ε < |medianOfMeans (fun ub => (O m * E.snapshot M_inv ub).trace.re) x -
          (O m * ρ).trace.re|}).toReal ≤ δ ∧
      (2 * shadowMedianRounds M δ * shadowBatchSize V ε : ℝ) ≤
        84 * V * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  refine shadow_sampleComplexity_of_variance_le (E.toPOVM.measureDensity ρ hρ)
    (fun m ub => (O m * E.snapshot M_inv ub).trace.re) (fun m => (O m * ρ).trace.re)
    hε hδ hregV hMδ (fun m => ?_) fun m =>
      (variance_shadowEnsemble_estimator_le E M_inv hinv hρ (O m)).trans (hV m)
  simp only [PMF.expect, POVM.measureDensity_apply]
  have hre : ∑ ub : ω × ι,
      (ENNReal.ofReal (E.toPOVM.densityProb ρ ub)).toReal *
        (O m * E.snapshot M_inv ub).trace.re =
      ∑ ub : ω × ι, E.toPOVM.densityProb ρ ub * (O m * E.snapshot M_inv ub).trace.re :=
    Finset.sum_congr rfl fun ub _ => by
      rw [ENNReal.toReal_ofReal (E.toPOVM.densityProb_nonneg hρ.posSemidef ub)]
  exact hre.trans (E.expect_estimator M_inv hinv (O m) hρ)

/-- Tomographically-complete instantiation of `unitaryShadow_sampleComplexity`
([HuangKuengPreskill2020], Theorem 1, Eqs. (S13)–(S14), p. 13) using `E.channelInv hcomp`. -/
theorem unitaryShadow_sampleComplexity_of_tomographic {ι ω : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ω] (E : ShadowEnsemble ι ω)
    (hcomp : E.IsTomographicallyComplete) (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    {M : ℕ} (O : Fin M → Matrix ι ι ℂ) {V ε δ : ℝ}
    (hV : ∀ m : Fin M, E.shadowNormSq (E.channelInv hcomp) (tracelessPart (O m)) ≤ V)
    (hε : 0 < ε) (hδ : 0 < δ) (hregV : ε ^ 2 ≤ V) (hMδ : 2 * δ ≤ (M : ℝ)) :
    ((medianOfMeansPMF (E.toPOVM.measureDensity ρ hρ) (shadowMedianRounds M δ)
        (shadowBatchSize V ε)).toOuterMeasure
      {x | ∃ m : Fin M,
        ε < |medianOfMeans (fun ub => (O m * E.snapshot (E.channelInv hcomp) ub).trace.re) x -
          (O m * ρ).trace.re|}).toReal ≤ δ ∧
      (2 * shadowMedianRounds M δ * shadowBatchSize V ε : ℝ) ≤
        84 * V * Real.log ((M : ℝ) / δ) / ε ^ 2 :=
  unitaryShadow_sampleComplexity E (E.channelInv hcomp) (E.channelInv_comp hcomp) ρ hρ O hV hε hδ
    hregV hMδ

/-- **Projective 3-Design / Global Clifford Shadow Sample Complexity** ([HuangKuengPreskill2020],
Theorem 1 & Proposition 1, Eq. (S39), pp. 13, 24): for any projective 3-design `D`, any state `ρ`,
and any `M` Hermitian observables `O m` satisfying `Tr((tracelessPart (O m))²) ≤ B`, median-of-means
estimation with `r = shadowMedianRounds M δ`, `K = shadowBatchSize (3 * B) ε` simultaneously
estimates all `M` expectations within additive error `ε` with failure probability `≤ δ` using
at most `252 * B * log(M / δ) / ε ^ 2` copies of `ρ` (independent of dimension `Fintype.card ι`). -/
theorem projective3Design_sampleComplexity {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty ι] (D : Projective3Design ι α)
    (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ)
    {M : ℕ} (O : Fin M → Matrix ι ι ℂ) (hO : ∀ m : Fin M, (O m).IsHermitian)
    {B ε δ : ℝ} (hB : ∀ m : Fin M, (tracelessPart (O m) * tracelessPart (O m)).trace.re ≤ B)
    (hε : 0 < ε) (hδ : 0 < δ) (hregB : ε ^ 2 ≤ 3 * B) (hMδ : 2 * δ ≤ (M : ℝ)) :
    ((medianOfMeansPMF (D.toPOVM.measureDensity ρ hρ) (shadowMedianRounds M δ)
        (shadowBatchSize (3 * B) ε)).toOuterMeasure
      {x | ∃ m : Fin M,
        ε < |medianOfMeans (fun a => (O m * D.snapshot a).trace.re) x -
          (O m * ρ).trace.re|}).toReal ≤ δ ∧
      (2 * shadowMedianRounds M δ * shadowBatchSize (3 * B) ε : ℝ) ≤
        252 * B * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  have hmain := shadow_sampleComplexity_of_variance_le (D.toPOVM.measureDensity ρ hρ)
    (fun m a => (O m * D.snapshot a).trace.re) (fun m => (O m * ρ).trace.re)
    hε hδ hregB hMδ
    (fun m => by
      have hprob (a : α) : (D.toPOVM.measureDensity ρ hρ a).toReal = D.toPOVM.densityProb ρ a := by
        rw [POVM.measureDensity_apply,
          ENNReal.toReal_ofReal (D.toPOVM.densityProb_nonneg hρ.posSemidef a)]
      simp only [PMF.expect, hprob]
      exact D.expect_estimator_eq hρ)
    (fun m => by
      let g := fun a => (O m * D.snapshot a).trace.re
      let μ := (O m * ρ).trace.re
      have hprob (a : α) : (D.toPOVM.measureDensity ρ hρ a).toReal = D.toPOVM.densityProb ρ a := by
        rw [POVM.measureDensity_apply,
          ENNReal.toReal_ofReal (D.toPOVM.densityProb_nonneg hρ.posSemidef a)]
      have hexp : PMF.expect (D.toPOVM.measureDensity ρ hρ) g = μ := by
        simp only [PMF.expect, hprob]
        exact D.expect_estimator_eq hρ
      have hvar_eq : PMF.variance (D.toPOVM.measureDensity ρ hρ) g =
          ∑ a : α, D.toPOVM.densityProb ρ a * (g a - μ) ^ 2 := by
        simp only [PMF.variance, hexp, hprob]
      rw [hvar_eq]
      exact (D.variance_estimator_le hρ (hO m)).trans
        (mul_le_mul_of_nonneg_left (hB m) (by norm_num)))
  refine ⟨hmain.1, hmain.2.trans_eq (by ring)⟩

end GeneralAndClifford

/-! ### Local single-qubit Pauli ShadowEnsemble bridge (HKP Lemma 3 & Proposition 3) -/

section PauliShadowEnsembleBridge

open Matrix

/-- Single-qubit basis-change unitary whose rows equal `(pauliEigenvec b s)†`, so measuring in the
computational basis after applying `pauliMeasurementUnitary b` performs Pauli basis measurement
`b`. -/
noncomputable def pauliMeasurementUnitary (b : PauliBasis) : Matrix Bool Bool ℂ :=
  Matrix.of fun s c => star ((pauliEigenvec b s).ofLp c)

/-- Every `pauliMeasurementUnitary b` belongs to `Matrix.unitaryGroup Bool ℂ`. -/
theorem pauliMeasurementUnitary_mem (b : PauliBasis) :
    pauliMeasurementUnitary b ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  have hrow (s : Bool) :
      star (pauliMeasurementUnitary b s i) * pauliMeasurementUnitary b s j =
        pureState (pauliEigenvec b s) i j := by
    simp only [pauliMeasurementUnitary, Matrix.of_apply, star_star, pureState_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hrow, ← Matrix.sum_apply,
    sum_pureState_pauliEigenvec]

/-- Single-qubit projector conjugation `(U_b)† |s⟩⟨s| U_b = |ψ_{b,s}⟩⟨ψ_{b,s}|`. -/
theorem pauliMeasurementUnitary_conj_single (b : PauliBasis) (s : Bool) :
    (pauliMeasurementUnitary b)ᴴ * Matrix.single s s (1 : ℂ) * pauliMeasurementUnitary b =
      pureState (pauliEigenvec b s) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    pauliMeasurementUnitary, Matrix.of_apply, star_star, pureState_apply]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun k _ hks => by simp [hks.symm]]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun k _ hks => by simp [hks.symm]]
  simp

private theorem conjTranspose_qubitTensor {ι : Type*} [Fintype ι] (A : ι → Matrix Bool Bool ℂ) :
    (qubitTensor A)ᴴ = qubitTensor (fun i => (A i)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, qubitTensor_apply, star_prod]

/-- Multi-qubit randomized local Pauli measurement ensemble as a `ShadowEnsemble`. -/
noncomputable def pauliShadowEnsemble (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ShadowEnsemble (ι → Bool) (ι → PauliBasis) where
  weight _ := ((3 : ℝ) ^ Fintype.card ι)⁻¹
  unitary b := qubitTensor fun i => pauliMeasurementUnitary (b i)
  weight_nonneg _ := by positivity
  sum_weight := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_pauliBasis,
      nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  unitary_mem b := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_qubitTensor,
      qubitTensor_mul]
    have h1 : ∀ i : ι, (pauliMeasurementUnitary (b i))ᴴ * pauliMeasurementUnitary (b i) = 1 :=
      fun i => by
        have hm := Matrix.mem_unitaryGroup_iff'.mp (pauliMeasurementUnitary_mem (b i))
        rwa [Matrix.star_eq_conjTranspose] at hm
    simp only [h1, qubitTensor_one]

private theorem single_eq_qubitTensor_single {ι : Type*} [Fintype ι] (s : ι → Bool) :
    Matrix.single s s (1 : ℂ) = qubitTensor (fun i => Matrix.single (s i) (s i) (1 : ℂ)) := by
  classical
  ext x y
  simp only [Matrix.single_apply, qubitTensor_apply]
  by_cases h : s = x ∧ s = y
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right fun h' => absurd h' h]
    by_cases hx : s = x
    · have hy : s ≠ y := fun hsy => h ⟨hx, hsy⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

private theorem pauliShadowEnsemble_conj_single_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → PauliBasis) (s : ι → Bool) :
    ((pauliShadowEnsemble ι).unitary b)ᴴ * Matrix.single s s (1 : ℂ) *
        (pauliShadowEnsemble ι).unitary b =
      qubitTensor fun i => pureState (pauliEigenvec (b i) (s i)) := by
  change (qubitTensor fun i => pauliMeasurementUnitary (b i))ᴴ * Matrix.single s s (1 : ℂ) *
      (qubitTensor fun i => pauliMeasurementUnitary (b i)) = _
  rw [conjTranspose_qubitTensor, single_eq_qubitTensor_single, qubitTensor_mul, qubitTensor_mul]
  simp_rw [pauliMeasurementUnitary_conj_single]

/-- `pauliShadowEnsemble` induces the exact POVM `pauliShadowPOVM ι` under
`ShadowOutcome.equivProd`. -/
theorem pauliShadowEnsemble_toPOVM_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → PauliBasis) (s : ι → Bool) :
    (pauliShadowEnsemble ι).toPOVM.effect (b, s) = (pauliShadowPOVM ι).effect ⟨b, s⟩ := by
  rw [ShadowEnsemble.toPOVM_effect, pauliShadowPOVM_effect, pauliShadowEnsemble_conj_single_eq]
  dsimp only [pauliShadowEnsemble]
  congr 1
  push_cast
  rfl

/-- Outcome probabilities of `(pauliShadowEnsemble ι).toPOVM` agree with `pauliShadowPOVM`. -/
theorem pauliShadowEnsemble_densityProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → Bool) (ι → Bool) ℂ) (b : ι → PauliBasis) (s : ι → Bool) :
    (pauliShadowEnsemble ι).toPOVM.densityProb ρ (b, s) =
      (pauliShadowPOVM ι).densityProb ρ ⟨b, s⟩ := by
  rw [POVM.densityProb, POVM.densityProb, pauliShadowEnsemble_toPOVM_effect]

/-- The local Pauli `ShadowEnsemble` is tomographically complete. -/
theorem pauliShadowEnsemble_isTomographicallyComplete (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (pauliShadowEnsemble ι).IsTomographicallyComplete := by
  intro ρ σ hρ hσ heq
  have hpmf (o : ShadowOutcome ι) :
      (shadowPMF ρ hρ o).toReal = (shadowPMF σ hσ o).toReal := by
    rcases o with ⟨b, s⟩
    have h1 := pauliShadowEnsemble_densityProb_eq ρ b s
    have h2 := pauliShadowEnsemble_densityProb_eq σ b s
    rw [heq b s] at h1
    have h3 := h1.symm.trans h2
    simp only [POVM.densityProb] at h3
    rwa [shadowPMF_toReal, shadowPMF_toReal]
  calc ρ = ∑ o : ShadowOutcome ι, (shadowPMF ρ hρ o).toReal • shadowSnapshot o :=
        (expect_shadowSnapshot ρ hρ).symm
    _ = ∑ o : ShadowOutcome ι, (shadowPMF σ hσ o).toReal • shadowSnapshot o :=
        Finset.sum_congr rfl fun o _ => by rw [hpmf o]
    _ = σ := expect_shadowSnapshot σ hσ

/-- Closed-form tensor-product inverse `pauliShadowInvLinear` (`B ↦ ⨂_i M₁⁻¹ (B)`), expressed in
the orthogonal Pauli word basis ([HuangKuengPreskill2020], §5.C, p. 25). -/
noncomputable def pauliShadowInvLinear (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → Bool) (ι → Bool) ℂ →ₗ[ℂ] Matrix (ι → Bool) (ι → Bool) ℂ where
  toFun B := ((2 : ℂ) ^ Fintype.card ι)⁻¹ •
    ∑ w : ι → Option PauliBasis,
      ((3 : ℂ) ^ pauliWeight w * (pauliWordMatrix w * B).trace) • pauliWordMatrix w
  map_add' A B := by
    simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_add, Matrix.trace_add, mul_add, add_smul, smul_add]
  map_smul' c A := by
    simp_rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_smul]
    congr 1
    ring

/-- Action of `pauliShadowInvLinear` on Pauli strings: `M⁻¹(P_w) = 3^{|w|} P_w`. -/
theorem pauliShadowInvLinear_pauliWordMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Option PauliBasis) :
    pauliShadowInvLinear ι (pauliWordMatrix w) = (3 : ℂ) ^ pauliWeight w • pauliWordMatrix w := by
  change ((2 : ℂ) ^ Fintype.card ι)⁻¹ • ∑ v : ι → Option PauliBasis,
    ((3 : ℂ) ^ pauliWeight v * (pauliWordMatrix v * pauliWordMatrix w).trace) •
      pauliWordMatrix v = _
  simp_rw [trace_pauliWordMatrix_mul]
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w) fun v _ hvw => by simp [hvw]]
  simp only [↓reduceIte, smul_smul]
  rw [← mul_assoc, mul_right_comm,
    inv_mul_cancel₀ (by positivity : ((2 : ℂ) ^ Fintype.card ι) ≠ 0), one_mul]

/-- Action of `(pauliShadowEnsemble ι).channel` on Pauli strings: `M(P_w) = 3^{-|w|} P_w`. -/
theorem pauliShadowEnsemble_channel_pauliWordMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → Option PauliBasis) :
    (pauliShadowEnsemble ι).channel (pauliWordMatrix w) =
      ((3 : ℂ)⁻¹ ^ pauliWeight w) • pauliWordMatrix w := by
  rw [ShadowEnsemble.channel_apply]
  have hterm (b : ι → PauliBasis) (s : ι → Bool) :
      (((pauliShadowEnsemble ι).unitary b * pauliWordMatrix w *
          ((pauliShadowEnsemble ι).unitary b)ᴴ) s s) •
          (((pauliShadowEnsemble ι).unitary b)ᴴ * Matrix.single s s (1 : ℂ) *
            (pauliShadowEnsemble ι).unitary b) =
        qubitTensor fun i =>
          (pureState (pauliEigenvec (b i) (s i)) * pauliOpMatrix (w i)).trace •
            pureState (pauliEigenvec (b i) (s i)) := by
    have hm : ((pauliShadowEnsemble ι).unitary b * pauliWordMatrix w *
          ((pauliShadowEnsemble ι).unitary b)ᴴ) s s =
        ∏ i : ι, (pureState (pauliEigenvec (b i) (s i)) * pauliOpMatrix (w i)).trace := by
      have h1 : (Matrix.single s s (1 : ℂ) * ((pauliShadowEnsemble ι).unitary b *
            pauliWordMatrix w * ((pauliShadowEnsemble ι).unitary b)ᴴ)).trace =
          ((((pauliShadowEnsemble ι).unitary b)ᴴ * Matrix.single s s (1 : ℂ) *
            (pauliShadowEnsemble ι).unitary b) * pauliWordMatrix w).trace := by
        rw [← Matrix.mul_assoc (Matrix.single s s (1 : ℂ)),
          Matrix.trace_mul_comm _ ((pauliShadowEnsemble ι).unitary b)ᴴ]
        simp only [Matrix.mul_assoc]
      simpa only [Matrix.trace_single_mul, one_smul, pauliShadowEnsemble_conj_single_eq,
        pauliWordMatrix_def, trace_qubitTensor_mul] using h1
    rw [hm, pauliShadowEnsemble_conj_single_eq, qubitTensor_smul]
  have hinner (i : ι) :
      ∑ p : PauliBasis × Bool, (3 : ℂ)⁻¹ • ((pureState (pauliEigenvec p.1 p.2) *
          pauliOpMatrix (w i)).trace • pureState (pauliEigenvec p.1 p.2)) =
        (if (w i).isSome then (3 : ℂ)⁻¹ else 1) • pauliOpMatrix (w i) := by
    rw [(Finset.sum_congr rfl fun x _ => by
        simp only [smul_smul, pauliSixStateDesign_state, Fintype.card_bool,
          pauliSixStateDesign_weight, Complex.ofReal_inv, Complex.ofReal_ofNat, Nat.cast_ofNat]
        congr 1
        ring).trans (pauliSixStateDesign.channel_eq (pauliOpMatrix (w i))),
      depolShadowChannel, Fintype.card_bool, show ((2 : ℕ) : ℂ) + 1 = 3 by norm_num]
    cases w i with
    | none =>
      simp only [pauliOpMatrix_none, Matrix.trace_one, Fintype.card_bool, Nat.cast_ofNat,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, one_smul]
      ext a b
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    | some c =>
      simp only [pauliOpMatrix_some, trace_pauliBasisMatrix, zero_smul, add_zero,
        Option.isSome_some, ↓reduceIte]
  change ∑ b : ι → PauliBasis, ((((3 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) • ∑ s : ι → Bool, _ = _
  simp_rw [hterm, show ((((3 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) = ((3 : ℂ)⁻¹) ^ Fintype.card ι by
    simp, Finset.smul_sum, ← Fintype.sum_prod_type']
  let F : ι → PauliBasis × Bool → Matrix Bool Bool ℂ := fun i p => (3 : ℂ)⁻¹ •
    ((pureState (pauliEigenvec p.1 p.2) * pauliOpMatrix (w i)).trace •
      pureState (pauliEigenvec p.1 p.2))
  rw [Fintype.sum_equiv ((ShadowOutcome.equivProd ι).symm.trans (ShadowOutcome.equivFunProd ι))
      _ (fun f => qubitTensor fun i => F i (f i)) (fun ⟨b, s⟩ => by
      simp only [F, Equiv.trans_apply, ShadowOutcome.equivProd_symm_apply,
        ShadowOutcome.equivFunProd_apply, qubitTensor_smul, Finset.prod_const, Finset.card_univ]),
    sum_qubitTensor_eq_qubitTensor_sum F, show (fun i => ∑ p : PauliBasis × Bool, F i p) =
      fun i => (if (w i).isSome then (3 : ℂ)⁻¹ else 1) • pauliOpMatrix (w i) from funext hinner,
    qubitTensor_smul, pauliWordMatrix_def, pauliWeight_def, ← Finset.prod_const]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, show (Finset.univ.filter fun i : ι =>
      (w i).isSome = true) = pauliSupport w by
    ext i
    simp [mem_pauliSupport]]

/-- Left-inverse identity `pauliShadowInvLinear ι ((pauliShadowEnsemble ι).channel A) = A` on all
`ι`-qubit matrices ([HuangKuengPreskill2020], §5.C, p. 25). -/
theorem pauliShadowInvLinear_comp_channel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι → Bool) (ι → Bool) ℂ) :
    pauliShadowInvLinear ι ((pauliShadowEnsemble ι).channel A) = A := by
  conv_lhs => rw [eq_sum_pauliWordMatrix A]
  rw [map_smul, map_smul, map_sum, map_sum]
  have hterm (w : ι → Option PauliBasis) :
      pauliShadowInvLinear ι ((pauliShadowEnsemble ι).channel
          ((pauliWordMatrix w * A).trace • pauliWordMatrix w)) =
        (pauliWordMatrix w * A).trace • pauliWordMatrix w := by
    rw [map_smul, map_smul, pauliShadowEnsemble_channel_pauliWordMatrix, map_smul,
      pauliShadowInvLinear_pauliWordMatrix, smul_smul, smul_smul, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0), one_pow, mul_one]
  simp_rw [hterm]
  exact (eq_sum_pauliWordMatrix A).symm

/-- Snapshots of `pauliShadowEnsemble` under `pauliShadowInvLinear` agree with `shadowSnapshot`. -/
theorem pauliShadowEnsemble_snapshot_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → PauliBasis) (s : ι → Bool) :
    (pauliShadowEnsemble ι).snapshot (pauliShadowInvLinear ι) (b, s) = shadowSnapshot ⟨b, s⟩ := by
  rw [ShadowEnsemble.snapshot_apply, pauliShadowEnsemble_conj_single_eq]
  change ((2 : ℂ) ^ Fintype.card ι)⁻¹ • ∑ w : ι → Option PauliBasis,
    ((3 : ℂ) ^ pauliWeight w *
      (pauliWordMatrix w * qubitTensor (fun i => pureState (pauliEigenvec (b i) (s i)))).trace) •
      pauliWordMatrix w = _
  have hcoeff (w : ι → Option PauliBasis) :
      (3 : ℂ) ^ pauliWeight w *
        (pauliWordMatrix w * qubitTensor (fun i => pureState (pauliEigenvec (b i) (s i)))).trace =
        (pauliWordMatrix w * shadowSnapshot ⟨b, s⟩).trace := by
    rw [pauliWordMatrix_def, shadowSnapshot_def, trace_qubitTensor_mul, trace_qubitTensor_mul,
      pauliWeight_def, ← Finset.prod_const]
    have hprod : (∏ _i ∈ pauliSupport w, (3 : ℂ)) =
        ∏ i : ι, if (w i).isSome then (3 : ℂ) else 1 := by
      have hfilt : (Finset.univ.filter fun i : ι => (w i).isSome = true) = pauliSupport w := by
        ext i; simp [mem_pauliSupport]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt]
    rw [hprod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hw : w i with
    | none =>
      simp [(isDensityMatrix_pureState (norm_pauliEigenvec (b i) (s i))).trace_eq_one,
        trace_singleQubitSnapshot]
    | some c =>
      simp only [Option.isSome_some, ↓reduceIte, pauliOpMatrix_some,
        trace_pauliBasisMatrix_mul_singleQubitSnapshot]
      have hsub : (pauliBasisMatrix c * pureState (pauliEigenvec (b i) (s i))).trace =
          if c = b i then (if s i then (-1 : ℂ) else 1) else 0 := by
        rw [pureState_pauliEigenvec, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
          Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add, trace_pauliBasisMatrix, zero_add,
          Matrix.trace_smul, trace_pauliBasisMatrix_mul]
        by_cases hc : c = b i <;> cases hsi : s i <;> simp [hc]
      rw [hsub]
      by_cases hc : c = b i <;> cases hsi : s i <;> simp [hc]
  simp_rw [hcoeff]
  exact (eq_sum_pauliWordMatrix (shadowSnapshot ⟨b, s⟩)).symm

private theorem pauliShadowEnsemble_secondMoment_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Matrix (ι → Bool) (ι → Bool) ℂ} (hσ : IsDensityMatrix σ)
    (O : Matrix (ι → Bool) (ι → Bool) ℂ) :
    (∑ ub : (ι → PauliBasis) × (ι → Bool), (pauliShadowEnsemble ι).toPOVM.densityProb σ ub *
        ((O * (pauliShadowEnsemble ι).snapshot (pauliShadowInvLinear ι) ub).trace.re) ^ 2) =
      PMF.expect (shadowPMF σ hσ) (fun o => (shadowEstimator O o) ^ 2) := by
  rw [PMF.expect]
  refine Fintype.sum_equiv (ShadowOutcome.equivProd ι).symm _ _ fun o => ?_
  rcases o with ⟨b, s⟩
  have hp : (pauliShadowEnsemble ι).toPOVM.densityProb σ (b, s) =
      (shadowPMF σ hσ ⟨b, s⟩).toReal := by
    rw [pauliShadowEnsemble_densityProb_eq, shadowPMF_toReal]
    rfl
  rw [ShadowOutcome.equivProd_symm_apply, hp, pauliShadowEnsemble_snapshot_eq, shadowEstimator_def]

/-- **Pauli Shadow Norm Bound** ([HuangKuengPreskill2020], Lemma 3, Eq. (S50), p. 26):
for any weight-`≤ k` Pauli observable `P_w`,
`‖tracelessPart (pauliWordMatrix w)‖_shadow^2 ≤ 3 ^ k` under `pauliShadowEnsemble`. -/
theorem pauliShadowEnsemble_shadowNormSq_pauliWord_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (w : ι → Option PauliBasis) (hw : pauliWeight w ≤ k) :
    (pauliShadowEnsemble ι).shadowNormSq (pauliShadowInvLinear ι)
        (tracelessPart (pauliWordMatrix w)) ≤ (3 : ℝ) ^ k := by
  refine (pauliShadowEnsemble ι).shadowNormSq_le_of_forall (pauliShadowInvLinear ι) _
    (by positivity) fun σ hσ => ?_
  rw [pauliShadowEnsemble_secondMoment_eq hσ]
  by_cases hzero : ∀ i, w i = none
  · have hP1 : pauliWordMatrix w = 1 := by
      rw [pauliWordMatrix_def, show (fun i => pauliOpMatrix (w i)) = fun _ => 1 from
        funext fun i => by simp [hzero i], qubitTensor_one]
    have htr0 : tracelessPart (pauliWordMatrix w) = 0 := by
      have hd : (Fintype.card (ι → Bool) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hP1, tracelessPart_eq, Matrix.trace_one, inv_mul_cancel₀ hd, one_smul, sub_self]
    simp only [htr0, shadowEstimator_def, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero,
      PMF.expect]
    positivity
  · push Not at hzero
    rcases hzero with ⟨i₀, hi₀⟩
    obtain ⟨c₀, hc₀⟩ := Option.ne_none_iff_exists'.mp hi₀
    have htrw : (pauliWordMatrix w).trace = 0 := by
      rw [pauliWordMatrix_def, trace_qubitTensor]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hc₀])
    have htp : tracelessPart (pauliWordMatrix w) = pauliWordMatrix w := by
      rw [tracelessPart_eq, htrw, mul_zero, zero_smul, sub_zero]
    rw [htp]
    simp_rw [shadowEstimator_pauliWordMatrix_eq]
    rw [pauliShadow_secondMoment_eq σ hσ w]
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hw

/-- **`k`-Local Shadow Norm Bound** ([HuangKuengPreskill2020], Proposition 3, Eq. (S51), p. 26):
for any `k`-local Hermitian observable `O`,
`‖tracelessPart O‖_shadow^2 ≤ 4 ^ k * min ‖O₀‖_∞² ‖O‖_∞²` under `pauliShadowEnsemble`. -/
theorem pauliShadowEnsemble_shadowNormSq_local_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (O : Matrix (ι → Bool) (ι → Bool) ℂ) (hO : O.IsHermitian) (hloc : IsKLocal k O) :
    (pauliShadowEnsemble ι).shadowNormSq (pauliShadowInvLinear ι) (tracelessPart O) ≤
      (4 : ℝ) ^ k *
        min (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart O)‖ ^ 2)
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ ^ 2) := by
  refine (pauliShadowEnsemble ι).shadowNormSq_le_of_forall (pauliShadowInvLinear ι) _
    (by positivity) fun σ hσ => ?_
  rw [pauliShadowEnsemble_secondMoment_eq hσ]
  have h1 := localShadow_secondMoment_traceless_le_hs σ hσ O hO hloc
  rw [mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (normalized_hs_tracelessPart_le_min_opNorm_sq hO)
    (by positivity))

end PauliShadowEnsembleBridge

end

end Cslib.Quantum
