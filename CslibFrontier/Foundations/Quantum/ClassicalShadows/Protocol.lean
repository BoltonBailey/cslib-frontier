/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.ClassicalShadows.SingleQubit
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Tensor Products and Randomized Pauli Classical Shadows

Multi-qubit tensor algebra (`qubitTensor`) and the randomized local Pauli classical shadow
protocol of [Huang, Kueng, and Preskill][HuangKuengPreskill2020], including general tensor-frame
inversion and exact unbiasedness of snapshots and linear estimators.

## Main definitions

* `Cslib.Quantum.qubitTensor`: tensor product of single-qubit operators on `ι → Bool`.
* `Cslib.Quantum.ShadowOutcome`, `Cslib.Quantum.pauliShadowPOVM`, `Cslib.Quantum.shadowPMF`:
  measurement outcomes, randomized Pauli POVM, and Born-rule distribution.
* `Cslib.Quantum.shadowSnapshot`, `Cslib.Quantum.shadowEstimator`: inverted classical shadow
  snapshot and linear observable estimator.

## Main results

* `Cslib.Quantum.qubitTensor_mul`, `Cslib.Quantum.trace_qubitTensor`,
  `Cslib.Quantum.sum_qubitTensor_trace_mul_smul_eq`: tensor-product algebra and frame inversion.
* `Cslib.Quantum.shadowPMF_toReal`, `Cslib.Quantum.expect_shadowSnapshot`: Born-rule mass and exact
  snapshot unbiasedness.

## References

* [H.-Y. Huang, R. Kueng, and J. Preskill, *Predicting many properties of a quantum system from
  very few measurements*][HuangKuengPreskill2020].
-/

set_option autoImplicit false

open scoped ComplexOrder

namespace Cslib.Quantum

public section

/-! ### Multi-qubit tensor products (`qubitTensor`) -/

section QubitTensor

variable {ι : Type*} [Fintype ι]

/-- Tensor product of a family `A : ι → Matrix Bool Bool ℂ` of single-qubit operators acting on
the `|ι|`-qubit computational basis `ι → Bool`. -/
def qubitTensor (A : ι → Matrix Bool Bool ℂ) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

/-- Entrywise specification of `qubitTensor`. -/
@[simp]
theorem qubitTensor_apply (A : ι → Matrix Bool Bool ℂ) (x y : ι → Bool) :
    qubitTensor A x y = ∏ i, A i (x i) (y i) := by rfl

/-- Tensor product of identity matrices is the identity matrix. -/
@[simp]
theorem qubitTensor_one :
    qubitTensor (fun _ : ι => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [qubitTensor_apply, Matrix.one_apply]
  by_cases h : x = y
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Tensor product pulls out per-qubit scalar factors as their product. -/
theorem qubitTensor_smul (c : ι → ℂ) (A : ι → Matrix Bool Bool ℂ) :
    qubitTensor (fun i => c i • A i) = (∏ i, c i) • qubitTensor A := by
  ext x y
  simp only [qubitTensor_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Multiplication of tensor-product operators is componentwise multiplication. -/
theorem qubitTensor_mul [DecidableEq ι] (A B : ι → Matrix Bool Bool ℂ) :
    qubitTensor A * qubitTensor B = qubitTensor (fun i => A i * B i) := by
  ext x z
  simp only [Matrix.mul_apply, qubitTensor_apply]
  trans ∑ y : ι → Bool, ∏ i, A i (x i) (y i) * B i (y i) (z i)
  · exact Finset.sum_congr rfl fun y _ => Finset.prod_mul_distrib.symm
  · exact (Fintype.prod_sum fun i b => A i (x i) b * B i b (z i)).symm

/-- Tensor product of Hermitian single-qubit matrices is Hermitian. -/
theorem isHermitian_qubitTensor {A : ι → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).IsHermitian) : (qubitTensor A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, qubitTensor_apply, star_prod]
  exact Finset.prod_congr rfl fun i _ => congr_fun (congr_fun (hA i).eq (x i)) (y i)

/-- Trace of a tensor product equals the product of the single-qubit traces. -/
theorem trace_qubitTensor [DecidableEq ι] (A : ι → Matrix Bool Bool ℂ) :
    (qubitTensor A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, qubitTensor_apply]
  exact (Fintype.prod_sum fun i b => A i b b).symm

/-- Trace of a product of two tensor products factors across qubits. -/
theorem trace_qubitTensor_mul [DecidableEq ι] (A B : ι → Matrix Bool Bool ℂ) :
    (qubitTensor A * qubitTensor B).trace = ∏ i, (A i * B i).trace := by
  rw [qubitTensor_mul, trace_qubitTensor]

private theorem posSemidef_qubitTensor_pureState (ψ : ι → EuclideanSpace ℂ Bool) :
    (qubitTensor (fun i => pureState (ψ i))).PosSemidef := by
  let φ : EuclideanSpace ℂ (ι → Bool) := WithLp.toLp 2 fun x => ∏ i, (ψ i).ofLp (x i)
  have heq : qubitTensor (fun i => pureState (ψ i)) = pureState φ := by
    ext x y
    simp only [qubitTensor_apply, pureState_apply, φ, Finset.prod_mul_distrib, star_prod]
  exact heq ▸ posSemidef_pureState φ

/-- Multilinearity of `qubitTensor` with respect to finite sums over dependent families. -/
theorem sum_qubitTensor_eq_qubitTensor_sum [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (A : (i : ι) → κ i → Matrix Bool Bool ℂ) :
    ∑ f : (i : ι) → κ i, qubitTensor (fun i => A i (f i)) =
      qubitTensor (fun i => ∑ k : κ i, A i k) := by
  ext x y
  simp only [Matrix.sum_apply, qubitTensor_apply]
  exact (Fintype.prod_sum fun i k => A i k (x i) (y i)).symm

/-- Multi-qubit tensor-frame inversion: any single-qubit dual frame `(B, C)` with scalar `c`
satisfying `c * ∑ k, B k u v * C k x y = δ_{v,x} δ_{u,y}` reconstructs every `ι`-qubit matrix
`A` via `∑ f, (c^{|ι|} tr((⨂_i B (f i)) A)) • (⨂_i C (f i)) = A`. -/
theorem sum_qubitTensor_trace_mul_smul_eq [DecidableEq ι] {κ : Type*} [Fintype κ]
    (c : ℂ) (B C : κ → Matrix Bool Bool ℂ)
    (hker : ∀ u v x y : Bool, c * ∑ k : κ, B k u v * C k x y = if v = x ∧ u = y then 1 else 0)
    (A : Matrix (ι → Bool) (ι → Bool) ℂ) :
    ∑ f : ι → κ,
        (c ^ Fintype.card ι * (qubitTensor (fun i => B (f i)) * A).trace) •
          qubitTensor (fun i => C (f i)) = A := by
  let Bf (f : ι → κ) := qubitTensor fun i => B (f i)
  let Cf (f : ι → κ) := qubitTensor fun i => C (f i)
  have hkerN (u v x y : ι → Bool) :
      ∑ f : ι → κ, c ^ Fintype.card ι * Bf f u v * Cf f x y =
        if v = x ∧ u = y then 1 else 0 := by
    calc ∑ f : ι → κ, c ^ Fintype.card ι * Bf f u v * Cf f x y
        = ∏ i : ι, c * ∑ k : κ, B k (u i) (v i) * C k (x i) (y i) := by
          simp_rw [Finset.mul_sum]
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [Bf, Cf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            qubitTensor_apply, mul_assoc]
      _ = ∏ i : ι, if v i = x i ∧ u i = y i then (1 : ℂ) else 0 := by simp_rw [hker]
      _ = if v = x ∧ u = y then 1 else 0 := by
          by_cases h : v = x ∧ u = y
          · rw [ite_eq_left h]
            exact Finset.prod_eq_one fun i _ => ite_eq_left ⟨congr_fun h.1 i, congr_fun h.2 i⟩
          · rw [ite_eq_right h]
            have ⟨i, hi⟩ : ∃ i, ¬ (v i = x i ∧ u i = y i) := by
              by_contra hall
              push Not at hall
              exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  ext x y
  rw [Matrix.sum_apply]
  calc ∑ f : ι → κ, ((c ^ Fintype.card ι * (Bf f * A).trace) • Cf f) x y
      = ∑ u : ι → Bool, ∑ v : ι → Bool,
          (∑ f : ι → κ, c ^ Fintype.card ι * Bf f u v * Cf f x y) * A v u := by
        sum_ring [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = ∑ u : ι → Bool, ∑ v : ι → Bool, (if v = x ∧ u = y then (1 : ℂ) else 0) * A v u := by
        simp_rw [hkerN]
    _ = A x y := by
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ y) fun u _ hu =>
          Finset.sum_eq_zero fun v _ => ite_eq_right fun h => hu h.2]
        rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) fun v _ hv =>
          ite_eq_right fun h => hv h.1]
        simp

end QubitTensor

/-! ### `n`-qubit randomized Pauli shadows and exact unbiasedness -/

section ClassicalShadow

/-- Classical outcome of a single randomized Pauli shadow round on `ι` qubits: a choice of
single-qubit Pauli measurement basis per qubit together with the observed binary outcomes. -/
@[ext]
structure ShadowOutcome (ι : Type*) where
  /-- Single-qubit Pauli measurement basis chosen on each qubit. -/
  basis : ι → PauliBasis
  /-- Binary measurement outcome (`false` for `+1`, `true` for `-1`) on each qubit. -/
  bits : ι → Bool

/-- Equivalence between `ShadowOutcome ι` and pairs of basis and bit-string assignments. -/
def ShadowOutcome.equivProd (ι : Type*) : ShadowOutcome ι ≃ (ι → PauliBasis) × (ι → Bool) where
  toFun o := (o.basis, o.bits)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `ShadowOutcome.equivProd`. -/
@[simp]
theorem ShadowOutcome.equivProd_apply {ι : Type*} (o : ShadowOutcome ι) :
    ShadowOutcome.equivProd ι o = (o.basis, o.bits) := by rfl

/-- Evaluation of `(ShadowOutcome.equivProd ι).symm`. -/
@[simp]
theorem ShadowOutcome.equivProd_symm_apply {ι : Type*} (p : (ι → PauliBasis) × (ι → Bool)) :
    (ShadowOutcome.equivProd ι).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Equivalence between `ShadowOutcome ι` and per-qubit basis/bit assignments
`ι → PauliBasis × Bool`. -/
def ShadowOutcome.equivFunProd (ι : Type*) : ShadowOutcome ι ≃ (ι → PauliBasis × Bool) where
  toFun o i := (o.basis i, o.bits i)
  invFun f := ⟨fun i => (f i).1, fun i => (f i).2⟩
  left_inv
    | ⟨_, _⟩ => rfl
  right_inv _ := rfl

/-- Evaluation of `ShadowOutcome.equivFunProd`. -/
theorem ShadowOutcome.equivFunProd_apply {ι : Type*} (o : ShadowOutcome ι) (i : ι) :
    ShadowOutcome.equivFunProd ι o i = (o.basis i, o.bits i) := by rfl

instance (ι : Type*) [Fintype ι] : DecidableEq (ShadowOutcome ι) :=
  (ShadowOutcome.equivProd ι).decidableEq

instance (ι : Type*) [Fintype ι] [DecidableEq ι] : Fintype (ShadowOutcome ι) :=
  Fintype.ofEquiv _ (ShadowOutcome.equivProd ι).symm

variable {ι : Type*} [Fintype ι]

private noncomputable def pauliShadowProj (b : ι → PauliBasis) (s : ι → Bool) :
    Matrix (ι → Bool) (ι → Bool) ℂ :=
  qubitTensor fun i => pureState (pauliEigenvec (b i) (s i))

private theorem sum_pauliShadowProj [DecidableEq ι] :
    ∑ o : ShadowOutcome ι, pauliShadowProj o.basis o.bits =
      ((3 : ℂ) ^ Fintype.card ι) • 1 := by
  have hbits (b : ι → PauliBasis) : ∑ s : ι → Bool, pauliShadowProj b s = 1 := by
    simp_rw [pauliShadowProj]
    rw [sum_qubitTensor_eq_qubitTensor_sum
      (A := fun i s => pureState (pauliEigenvec (b i) s))]
    simp only [sum_pureState_pauliEigenvec, qubitTensor_one]
  rw [Fintype.sum_equiv (ShadowOutcome.equivProd ι) (fun o => pauliShadowProj o.basis o.bits)
    (fun p => pauliShadowProj p.1 p.2) (fun _ => rfl), Fintype.sum_prod_type]
  simp only [hbits, Finset.sum_const, Finset.card_univ, Fintype.card_fun, card_pauliBasis,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]

/-- The randomized Pauli shadow measurement POVM on `ι` qubits, with effects
`E_{b, s} = 3^{-|ι|} ⨂_i |s_i, b_i⟩⟨s_i, b_i|`. -/
noncomputable def pauliShadowPOVM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    POVM (ShadowOutcome ι) (ι → Bool) where
  effect o := ((3 : ℂ) ^ Fintype.card ι)⁻¹ • pauliShadowProj o.basis o.bits
  posSemidef o := by
    have hsmul : ((3 : ℂ) ^ Fintype.card ι)⁻¹ • pauliShadowProj o.basis o.bits =
        (((3 : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) • pauliShadowProj o.basis o.bits := by
      ext x y
      simp only [Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_ofNat, smul_eq_mul]
    rw [hsmul]
    exact (posSemidef_qubitTensor_pureState fun i => pauliEigenvec (o.basis i) (o.bits i)).smul
      (by positivity)
  sum_effect := by
    rw [← Finset.smul_sum, sum_pauliShadowProj, smul_smul,
      inv_mul_cancel₀ (by positivity : ((3 : ℂ) ^ Fintype.card ι) ≠ 0), one_smul]

/-- Effect specification of `pauliShadowPOVM`. -/
@[simp]
theorem pauliShadowPOVM_effect [DecidableEq ι] (o : ShadowOutcome ι) :
    (pauliShadowPOVM ι).effect o =
      ((3 : ℂ) ^ Fintype.card ι)⁻¹ •
        qubitTensor (fun i => pureState (pauliEigenvec (o.basis i) (o.bits i))) := by rfl

/-- The Born-rule probability distribution over randomized Pauli shadow outcomes for a density
matrix `ρ`, defined via `Cslib.Quantum.POVM.measureDensity`. -/
noncomputable def shadowPMF [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) : PMF (ShadowOutcome ι) :=
  (pauliShadowPOVM ι).measureDensity ρ hρ

/-- Exact real probability mass of an outcome under `shadowPMF`. -/
theorem shadowPMF_toReal [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (o : ShadowOutcome ι) :
    (shadowPMF ρ hρ o).toReal = ((pauliShadowPOVM ι).effect o * ρ).trace.re := by
  rw [shadowPMF, POVM.measureDensity_apply,
    ENNReal.toReal_ofReal ((pauliShadowPOVM ι).densityProb_nonneg hρ.posSemidef o)]
  rfl

/-- Inverted `ι`-qubit classical shadow snapshot `ρ̂(b, s) = ⨂_i (3 |s_i, b_i⟩⟨s_i, b_i| - I)`. -/
noncomputable def shadowSnapshot (o : ShadowOutcome ι) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  qubitTensor fun i => singleQubitSnapshot (o.basis i) (o.bits i)

/-- Specification equation for `shadowSnapshot`. -/
theorem shadowSnapshot_def (b : ι → PauliBasis) (s : ι → Bool) :
    shadowSnapshot ⟨b, s⟩ = qubitTensor fun i => singleQubitSnapshot (b i) (s i) := by rfl

/-- Every multi-qubit Pauli shadow snapshot has trace `1`. -/
@[simp]
theorem trace_shadowSnapshot [DecidableEq ι] (o : ShadowOutcome ι) :
    (shadowSnapshot o).trace = 1 := by
  rw [shadowSnapshot, trace_qubitTensor]
  exact Finset.prod_eq_one fun i _ => trace_singleQubitSnapshot (o.basis i) (o.bits i)

/-- Real linear estimator `tr(O ρ̂).re` for an observable `O` on a classical shadow outcome `o`. -/
noncomputable def shadowEstimator [DecidableEq ι] (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (o : ShadowOutcome ι) : ℝ :=
  (O * shadowSnapshot o).trace.re

/-- Specification equation for `shadowEstimator`. -/
theorem shadowEstimator_def [DecidableEq ι] (O : Matrix (ι → Bool) (ι → Bool) ℂ)
    (o : ShadowOutcome ι) :
    shadowEstimator O o = (O * shadowSnapshot o).trace.re := by rfl

private theorem sum_pureState_mul_singleQubitSnapshot_entry (u v x y : Bool) :
    (3 : ℂ)⁻¹ *
      ∑ p : PauliBasis × Bool,
        pureState (pauliEigenvec p.1 p.2) u v * singleQubitSnapshot p.1 p.2 x y =
      if v = x ∧ u = y then 1 else 0 := by
  rw [Fintype.sum_prod_type, sum_pauliBasis]
  simp only [Fintype.sum_bool, pureState_pauliEigenvec, singleQubitSnapshot_pauli]
  cases u <;> cases v <;> cases x <;> cases y <;>
    simp only [pauliBasisMatrix_X, pauliBasisMatrix_Y, pauliBasisMatrix_Z,
      pauliX_apply, pauliY_apply, pauliZ_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.not_false, Bool.not_true, and_self, and_false, false_and] <;>
    first | ring1 | linear_combination (-1 / 2 : ℂ) * Complex.I_sq |
      linear_combination (1 / 2 : ℂ) * Complex.I_sq

/-- **Exact Unbiasedness** ([Huang, Kueng, and Preskill][HuangKuengPreskill2020]): the expectation
of the randomized Pauli classical shadow snapshot `ρ̂` over `shadowPMF ρ hρ` equals `ρ`
identically. -/
theorem expect_shadowSnapshot [DecidableEq ι] (ρ : Matrix (ι → Bool) (ι → Bool) ℂ)
    (hρ : IsDensityMatrix ρ) :
    ∑ o : ShadowOutcome ι, (shadowPMF ρ hρ o).toReal • shadowSnapshot o = ρ := by
  let P (p : PauliBasis × Bool) := pureState (pauliEigenvec p.1 p.2)
  let S (p : PauliBasis × Bool) := singleQubitSnapshot p.1 p.2
  have hcast (o : ShadowOutcome ι) :
      (shadowPMF ρ hρ o).toReal • shadowSnapshot o =
        (((3 : ℂ)⁻¹) ^ Fintype.card ι * (pauliShadowProj o.basis o.bits * ρ).trace) •
          shadowSnapshot o := by
    have hp : ((shadowPMF ρ hρ o).toReal : ℂ) =
        ((3 : ℂ)⁻¹) ^ Fintype.card ι * (pauliShadowProj o.basis o.bits * ρ).trace := by
      have hre : (((pauliShadowPOVM ι).effect o * ρ).trace.re : ℂ) =
          ((pauliShadowPOVM ι).effect o * ρ).trace :=
        Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul
          ((pauliShadowPOVM ι).posSemidef o).isHermitian hρ.posSemidef.isHermitian
      rw [shadowPMF_toReal, hre, pauliShadowPOVM_effect, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, inv_pow]
      rfl
    rw [← hp]
    ext x y
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  simp_rw [hcast]
  refine (Fintype.sum_equiv (ShadowOutcome.equivFunProd ι) _
    (fun f : ι → PauliBasis × Bool =>
      ((3 : ℂ)⁻¹ ^ Fintype.card ι * (qubitTensor (fun i => P (f i)) * ρ).trace) •
        qubitTensor (fun i => S (f i)))
    (fun _ => rfl)).trans ?_
  exact sum_qubitTensor_trace_mul_smul_eq (3 : ℂ)⁻¹ P S
    sum_pureState_mul_singleQubitSnapshot_entry ρ

end ClassicalShadow

end

end Cslib.Quantum
