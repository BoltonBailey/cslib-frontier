/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.Information.MinEntropy
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Crypto.Quantum.Information.QuantumLHL
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumMarginal
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BB84 States and Renner Composable QKD Post-Processing Security

This module formalizes two components of quantum key distribution:

1. **Single-round BB84 states and QBER baselines** (Bennett and Brassard 1984, *Quantum
   Cryptography: Public Key Distribution and Coin Tossing*, Proc. IEEE Int. Conf. on Computers,
   Systems and Signal Processing, Bangalore, vol. 1, Section II, printed pp. 175–176 /
   `arXiv:2003.06557v1` PDF pp. 2–3, and Section III, printed pp. 176–178 / `arXiv:2003.06557v1`
   PDF pp. 3–5): the conjugate `Z`/`X` bases, states `|0⟩, |1⟩, |+⟩, |-⟩`, projective basis
   measurements `bb84POVM`, honest noiseless sifted QBER (`0`), and naive intercept-resend
   eavesdropping sifted QBER (`1 / 4`, printed p. 177 / PDF p. 4).
2. **Renner's protocol-independent composable QKD post-processing framework** (Renner 2005,
   *Security of Quantum Key Distribution*, PhD thesis, ETH Zurich, `arXiv:quant-ph/0512258v2`,
   Section 6.1.3, Definition 6.1.2 and Remark 6.1.3, printed p. 91 / PDF p. 93, and Section 6.4,
   Fig. 6.3 and Lemma 6.4.1, printed pp. 97-99 / PDF pp. 99-101):
   composable correctness/secrecy composition (`qkd_composable_of_correct_secret`) and classical
   post-processing (error correction + privacy amplification) composable security
   (`qkd_postProcessing_composable_security`) for normalized post-EC states conditioned on not
   aborting, taking an explicit pre-EC smooth min-entropy bound `H_min^ε(X_A | E) ≥ h` and EC
   correctness `IsQKDCorrect pAB ε_cor` as premises.

The finite-key BB84 parameter-estimation bridge from empirical QBER to pre-EC smooth min-entropy
(needed for an end-to-end `bb84_composable_security` theorem) is tracked in issue #18291.

## Main definitions

* `Cslib.Crypto.Quantum.Information.Basis`,
  `Cslib.Crypto.Quantum.Information.bb84Vec`,
  `Cslib.Crypto.Quantum.Information.bb84State`,
  `Cslib.Crypto.Quantum.Information.bb84POVM`: BB84 `Z`/`X` bases, states `|0⟩, |1⟩, |+⟩, |-⟩`,
  density matrices, and projective basis measurements.
* `Cslib.Crypto.Quantum.Information.honestBitErrorProb`,
  `Cslib.Crypto.Quantum.Information.honestSiftedQBER`,
  `Cslib.Crypto.Quantum.Information.interceptResendState`,
  `Cslib.Crypto.Quantum.Information.interceptResendBitErrorProb`,
  `Cslib.Crypto.Quantum.Information.interceptResendSiftedQBER`: honest noiseless BB84 baseline
  and Eve's intercept-resend eavesdropping attack.
* `Cslib.Crypto.Quantum.Information.qkdRealState`,
  `Cslib.Crypto.Quantum.Information.qkdIdealState`,
  `Cslib.Crypto.Quantum.Information.qkdDisagreementProb`,
  `Cslib.Crypto.Quantum.Information.IsQKDCorrect`,
  `Cslib.Crypto.Quantum.Information.IsQKDSecret`,
  `Cslib.Crypto.Quantum.Information.IsQKDComposableSecure`: Renner's composable correctness,
  secrecy, and trace-distance QKD security definitions.
* `Cslib.Crypto.Quantum.Information.paKeyPMF`,
  `Cslib.Crypto.Quantum.Information.paEveState`: post-error-correction and
  post-privacy-amplification key distribution and Eve's joint quantum–classical state
  (including EC leakage and hash seed).

## Main results

* `Cslib.Crypto.Quantum.Information.bb84POVM_densityProb_bb84State`: exact Born probabilities
  for BB84 prepare-and-measure rounds (`1`/`0` in matching bases, `1/2` in conjugate bases).
* `Cslib.Crypto.Quantum.Information.bb84_honest_qber_eq_zero`: positive baseline showing that
  honest noiseless BB84 achieves `QBER = 0`.
* `Cslib.Crypto.Quantum.Information.bb84_interceptResend_qber_eq_quarter`: negative attack
  witness showing that Eve's naive intercept-resend attack induces exact `QBER = 1 / 4`.
* `Cslib.Crypto.Quantum.Information.qkd_composable_of_correct_secret`: Renner's composable
  security composition (`ε_cor`-correctness + `ε_sec`-secrecy implies `(ε_cor + ε_sec)`-composable
  security).
* `Cslib.Crypto.Quantum.Information.qkd_postProcessing_composable_security`: Renner's
  protocol-independent QKD post-processing (error correction + privacy amplification) composable
  security theorem for normalized post-EC states conditioned on not aborting, combining EC
  correctness `IsQKDCorrect pAB ε_cor`, an assumed pre-EC smooth min-entropy bound
  `H_min^ε(X_A | E) ≥ h`, the EC leakage chain rule (`leakEC` bits), and the smooth Quantum
  Leftover Hash Lemma to obtain composable security error
  `≤ ε_cor + 2 * ε + (1 / 2) * √(2 ^ (m + leakEC - h))` (see #18291 for finite-key BB84 QBER
  parameter estimation).

## References

* [C. H. Bennett, G. Brassard,
  *Quantum Cryptography: Public Key Distribution and Coin Tossing*][BennettBrassard1984],
  Proc. IEEE Int. Conf. on Computers, Systems and Signal Processing, Bangalore, Dec. 1984, vol. 1,
  pp. 175-179 (verified in `arXiv:2003.06557v1` scan, Section II, printed pp. 175-176 / PDF pp. 2-3,
  and Section III, printed pp. 176-178 / PDF pp. 3-5).
* [R. Renner, *Security of Quantum Key Distribution*][Renner2005], PhD thesis, ETH Zurich,
  Diss. ETH No. 16242, 2005 (`arXiv:quant-ph/0512258v2`), Section 6.1.3 (Definition 6.1.2 and
  Remark 6.1.3, printed p. 91 / PDF p. 93; section begins on printed p. 90 / PDF p. 92) and
  Section 6.4 (Fig. 6.3 and Lemma 6.4.1, printed pp. 97-99 / PDF pp. 99-101).
* [J. L. Carter, M. N. Wegman, *Universal Classes of Hash Functions*][CarterWegman1979]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Crypto.Quantum.Information

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### BB84 bases, states, and projective measurements -/

section BB84States

/-- The two conjugate single-qubit measurement bases of BB84: computational (`Z`) and Hadamard
(`X`). -/
inductive Basis : Type
  /-- The computational basis `{|0⟩, |1⟩}`. -/
  | Z
  /-- The Hadamard basis `{|+⟩, |-⟩}`. -/
  | X
  deriving DecidableEq, Repr

instance : Fintype Basis where
  elems := {.Z, .X}
  complete b := by cases b <;> simp

/-- `Basis` has cardinality `2`. -/
@[simp, scoped grind =]
theorem card_basis : Fintype.card Basis = 2 := by
  change ({.Z, .X} : Finset Basis).card = 2
  exact Finset.card_pair (by decide)

/-- Sum over `Basis` expands into the `Z` and `X` terms. -/
private theorem sum_basis {M : Type*} [AddCommMonoid M] (f : Basis → M) :
    ∑ b : Basis, f b = f .Z + f .X := by
  change ∑ b ∈ ({.Z, .X} : Finset Basis), f b = f .Z + f .X
  exact Finset.sum_pair (by decide)

/-- The four BB84 pure state vectors in `ℂ^2`: `|0⟩, |1⟩` in basis `Z` and `|+⟩, |-⟩` in basis
`X`. -/
@[expose] noncomputable def bb84Vec : Basis → Bool → EuclideanSpace ℂ (Fin 2)
  | .Z, false => ket (0 : Fin 2)
  | .Z, true => ket (1 : Fin 2)
  | .X, false => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : Fin 2) + ket (1 : Fin 2))
  | .X, true => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (0 : Fin 2) - ket (1 : Fin 2))

private theorem bb84Vec_ofLp (b : Basis) (x : Bool) (i : Fin 2) :
    (bb84Vec b x).ofLp i =
      match b, x, i with
      | .Z, false, 0 => 1
      | .Z, false, 1 => 0
      | .Z, true, 0 => 0
      | .Z, true, 1 => 1
      | .X, false, 0 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | .X, false, 1 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | .X, true, 0 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | .X, true, 1 => -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  cases b <;> cases x <;>
    (revert i
     simp only [Fin.forall_fin_two, bb84Vec, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_sub,
       Pi.smul_apply, Pi.add_apply, Pi.sub_apply, ket_apply, h01, h01.symm, ite_true, ite_false,
       add_zero, zero_add, sub_zero, zero_sub, smul_eq_mul, mul_one, mul_neg, and_self])

private theorem norm_inv_sqrt_two_sq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Every BB84 state vector has unit norm. -/
@[simp, scoped grind =]
theorem norm_bb84Vec (b : Basis) (x : Bool) : ‖bb84Vec b x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  cases b <;> cases x <;>
    simp only [bb84Vec_ofLp, norm_one, norm_zero, norm_neg, norm_inv_sqrt_two_sq] <;>
    norm_num

/-- The density matrix `|ψ_{b, x}⟩⟨ψ_{b, x}|` of a BB84 state. -/
@[expose] noncomputable def bb84State (b : Basis) (x : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  pureState (bb84Vec b x)

/-- Every BB84 state is a valid density matrix. -/
theorem isDensityMatrix_bb84State (b : Basis) (x : Bool) : IsDensityMatrix (bb84State b x) :=
  isDensityMatrix_pureState (norm_bb84Vec b x)

private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rfl

/-- The two BB84 projectors in basis `b` sum to the `2 × 2` identity matrix. -/
private theorem bb84State_sum_eq_one (b : Basis) : ∑ x : Bool, bb84State b x = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Fintype.sum_bool]
  ext i j
  revert i j
  cases b
  · simp only [Fin.forall_fin_two, bb84State, pureState_apply, bb84Vec_ofLp, Matrix.add_apply,
      Matrix.one_apply, h01, h01.symm, ite_true, ite_false, Complex.star_def]
    norm_num
  · simp only [Fin.forall_fin_two, bb84State, pureState_apply, bb84Vec_ofLp, Matrix.add_apply,
      Matrix.one_apply, h01, h01.symm, ite_true, ite_false, Complex.star_def, map_neg,
      Complex.conj_ofReal, mul_neg, neg_mul, neg_neg, inv_sqrt_two_mul_self]
    norm_num

/-- The projective single-qubit BB84 measurement in basis `b`. -/
noncomputable def bb84POVM (b : Basis) : POVM Bool (Fin 2) where
  effect x := bb84State b x
  posSemidef x := posSemidef_pureState (bb84Vec b x)
  sum_effect := bb84State_sum_eq_one b

/-- The effect operator of `bb84POVM b` on outcome `x` is the projector `bb84State b x`. -/
@[simp] theorem bb84POVM_effect (b : Basis) (x : Bool) :
    (bb84POVM b).effect x = bb84State b x := by rfl

private theorem re_trace_pureState_mul (u v : EuclideanSpace ℂ (Fin 2)) :
    (pureState u * pureState v).trace.re =
      ‖star (u.ofLp 0) * v.ofLp 0 + star (u.ofLp 1) * v.ofLp 1‖ ^ 2 := by
  have htr : (pureState u * pureState v).trace =
      (star (u.ofLp 0) * v.ofLp 0 + star (u.ofLp 1) * v.ofLp 1) *
        star (star (u.ofLp 0) * v.ofLp 0 + star (u.ofLp 1) * v.ofLp 1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, Fin.sum_univ_two,
      star_add, star_mul', star_star]
    ring
  rw [htr, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact Born outcome probabilities for measuring a BB84 state `bb84State b x` in basis `b'`:
deterministic (`1` if `x = y`, `0` otherwise) in matching bases and uniform (`1 / 2`) in
conjugate bases. -/
@[simp, scoped grind =]
theorem bb84POVM_densityProb_bb84State (b b' : Basis) (x y : Bool) :
    (bb84POVM b').densityProb (bb84State b x) y =
      if b = b' then (if x = y then 1 else 0) else 1 / 2 := by
  unfold bb84POVM POVM.densityProb bb84State
  rw [re_trace_pureState_mul]
  have htwo : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [inv_sqrt_two_mul_self]
    norm_num
  cases b <;> cases b' <;> cases x <;> cases y <;>
    simp only [bb84Vec_ofLp, star_zero, star_one, star_neg, Complex.star_def, Complex.conj_ofReal,
      mul_zero, zero_mul, mul_one, one_mul, mul_neg, neg_mul, neg_neg, add_zero, zero_add,
      htwo, norm_zero, norm_one, norm_neg, norm_inv_sqrt_two_sq, ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq] <;>
    norm_num

end BB84States

/-! ### Honest BB84 baseline and intercept-resend negative witness -/

section QBERAndInterceptResend

/-- Single-round bit error probability in honest noiseless BB84 when Alice sends `bb84State bA x`
and Bob measures in basis `bB`. -/
@[expose] noncomputable def honestBitErrorProb (bA bB : Basis) (x : Bool) : ℝ :=
  (bb84POVM bB).densityProb (bb84State bA x) (!x)

/-- On every matching-basis round, honest noiseless BB84 has zero bit error probability. -/
@[simp, scoped grind =]
theorem honestBitErrorProb_same_basis (b : Basis) (x : Bool) :
    honestBitErrorProb b b x = 0 := by
  unfold honestBitErrorProb
  rw [bb84POVM_densityProb_bb84State]
  have hne : x ≠ !x := by cases x <;> decide
  simp only [ite_true, hne, ite_false]

/-- Average sifted QBER of honest noiseless BB84 over uniform `(b, x) ∈ Basis × Bool`. -/
@[expose] noncomputable def honestSiftedQBER : ℝ :=
  (1 / 4 : ℝ) * ∑ b : Basis, ∑ x : Bool, honestBitErrorProb b b x

/-- **Honest noiseless BB84 baseline**: the sifted QBER is identically `0`. -/
theorem bb84_honest_qber_eq_zero : honestSiftedQBER = 0 := by
  unfold honestSiftedQBER
  simp only [honestBitErrorProb_same_basis, Finset.sum_const_zero, mul_zero]

/-- **Eve's intercept-resend state**: Eve chooses a uniform independent basis `bE ∈ {Z, X}`,
measures Alice's qubit `bb84State bA x` with `bb84POVM bE`, and resends the post-measurement
state `bb84State bE y` to Bob. -/
@[expose] noncomputable def interceptResendState (bA : Basis) (x : Bool) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • ∑ bE : Basis, ∑ y : Bool,
    ((bb84POVM bE).densityProb (bb84State bA x) y) • bb84State bE y

/-- Eve's intercept-resend channel produces a valid density matrix on every BB84 input. -/
theorem isDensityMatrix_interceptResendState (bA : Basis) (x : Bool) :
    IsDensityMatrix (interceptResendState bA x) := by
  refine ⟨(Matrix.posSemidef_sum _ fun bE _ => Matrix.posSemidef_sum _ fun y _ =>
    (isDensityMatrix_bb84State bE y).posSemidef.smul
      ((bb84POVM bE).densityProb_nonneg (isDensityMatrix_bb84State bA x).posSemidef y)).smul
      (by norm_num), ?_⟩
  simp only [interceptResendState, Matrix.trace_smul, Matrix.trace_sum,
    (isDensityMatrix_bb84State _ _).trace_eq_one, Complex.real_smul, mul_one]
  have hinner (bE : Basis) :
      ∑ y : Bool, (((bb84POVM bE).densityProb (bb84State bA x) y : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, (bb84POVM bE).sum_densityProb,
      (isDensityMatrix_bb84State bA x).trace_eq_one, Complex.one_re, Complex.ofReal_one]
  rw [Finset.sum_congr rfl fun bE _ => hinner bE, sum_basis]
  norm_num

/-- Single-round bit error probability when Bob measures `interceptResendState bA x` in basis
`bB`. -/
@[expose] noncomputable def interceptResendBitErrorProb (bA bB : Basis) (x : Bool) : ℝ :=
  (bb84POVM bB).densityProb (interceptResendState bA x) (!x)

/-- Under Eve's intercept-resend attack, every matching-basis round incurs exact bit error
probability `1 / 4`. -/
@[simp, scoped grind =]
theorem interceptResendBitErrorProb_same_basis (b : Basis) (x : Bool) :
    interceptResendBitErrorProb b b x = 1 / 4 := by
  unfold interceptResendBitErrorProb interceptResendState
  rw [POVM.densityProb_smul, sum_basis, POVM.densityProb_add]
  simp only [Fintype.sum_bool, POVM.densityProb_add, POVM.densityProb_smul,
    bb84POVM_densityProb_bb84State]
  cases b <;> cases x <;> norm_num

/-- Average sifted QBER under Eve's naive intercept-resend attack over uniform
`(b, x) ∈ Basis × Bool`. -/
@[expose] noncomputable def interceptResendSiftedQBER : ℝ :=
  (1 / 4 : ℝ) * ∑ b : Basis, ∑ x : Bool, interceptResendBitErrorProb b b x

/-- **Intercept-resend negative eavesdropping witness**: Eve's naive intercept-resend attack
induces an exact sifted QBER of `1 / 4`. -/
theorem bb84_interceptResend_qber_eq_quarter : interceptResendSiftedQBER = 1 / 4 := by
  unfold interceptResendSiftedQBER
  rw [sum_basis]
  simp only [Fintype.sum_bool, interceptResendBitErrorProb_same_basis]
  norm_num

end QBERAndInterceptResend

/-! ### Renner composable QKD security and composition -/

section ComposableQKD

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- The real tripartite QKD state `ρ_{E, K_A, K_B}` for joint key distribution `q : PMF (K × K)`
and conditional Eve states `ρ : K × K → Matrix ι ι ℂ`. -/
@[expose] noncomputable def qkdRealState (q : PMF (K × K)) (ρ : K × K → Matrix ι ι ℂ) :
    Matrix (ι × (K × K)) (ι × (K × K)) ℂ :=
  classicalQuantumState q ρ

/-- The diagonal-key tripartite state `ρ_{E, K_A, K_A}` where Bob holds an identical copy of
Alice's key `K_A`. -/
private noncomputable def diagKeyState (qA : PMF K) (ρA : K → Matrix ι ι ℂ) :
    Matrix (ι × (K × K)) (ι × (K × K)) ℂ :=
  Matrix.blockDiagonal fun ab : K × K => if ab.1 = ab.2 then (qA ab.1).toReal • ρA ab.1 else 0

/-- The ideal tripartite QKD state `ρ_E ⊗ τ_{K=K}`: a uniformly random shared key identical for
Alice and Bob and completely independent of Eve's reduced state `ρ_E`. -/
noncomputable def qkdIdealState [Nonempty K] (q : PMF (K × K))
    (ρ : K × K → Matrix ι ι ℂ) : Matrix (ι × (K × K)) (ι × (K × K)) ℂ :=
  diagKeyState (PMF.uniformOfFintype K) (fun _ => partialTraceRight (classicalQuantumState q ρ))

omit [Fintype ι] [DecidableEq ι] in
/-- Explicit block-diagonal characterization of `qkdIdealState`: diagonal key blocks carry the
uniform key weight times Eve's reduced state `ρ_E`, and off-diagonal blocks vanish. -/
theorem qkdIdealState_eq_blockDiagonal [Nonempty K] (q : PMF (K × K))
    (ρ : K × K → Matrix ι ι ℂ) :
    qkdIdealState q ρ =
      Matrix.blockDiagonal fun ab : K × K =>
        if ab.1 = ab.2 then
          (PMF.uniformOfFintype K ab.1).toReal •
            partialTraceRight (classicalQuantumState q ρ)
        else 0 := by rfl

/-- Probability that Alice's key and Bob's key disagree: `Pr[K_A ≠ K_B]`. -/
@[expose] noncomputable def qkdDisagreementProb (q : PMF (K × K)) : ℝ :=
  ∑ ab : K × K, if ab.1 ≠ ab.2 then (q ab).toReal else 0

/-- **ε-Correctness** of a QKD protocol (Renner 2005, Section 6.1.3, Remark 6.1.3, printed p. 91 /
`arXiv:quant-ph/0512258v2` PDF p. 93): Alice and Bob output different keys with probability at most
`ε_cor`. -/
@[expose] def IsQKDCorrect (q : PMF (K × K)) (ε_cor : ℝ) : Prop :=
  qkdDisagreementProb q ≤ ε_cor

/-- **ε-Secrecy** of a QKD protocol (Renner 2005, Section 6.1.3, Remark 6.1.3, printed p. 91 /
`arXiv:quant-ph/0512258v2` PDF p. 93): Alice's key is within trace distance `ε_sec` of a uniform
key independent of Eve's system. -/
@[expose] def IsQKDSecret [Nonempty K] (q : PMF (K × K)) (ρ : K × K → Matrix ι ι ℂ)
    (ε_sec : ℝ) : Prop :=
  traceDistance (classicalQuantumState (q.map Prod.fst) (quantumMarginalGiven q ρ))
    (classicalQuantumState (PMF.uniformOfFintype K)
      (fun _ => partialTraceRight (classicalQuantumState q ρ))) ≤ ε_sec

/-- **ε-Composable QKD Security** (Renner 2005, Section 6.1.3, Definition 6.1.2, printed p. 91 /
`arXiv:quant-ph/0512258v2` PDF p. 93): the joint state of Alice's key, Bob's key, and Eve's
register is within trace distance `ε` of the ideal state `ρ_E ⊗ τ_{K=K}`. -/
@[expose] def IsQKDComposableSecure [Nonempty K] (q : PMF (K × K)) (ρ : K × K → Matrix ι ι ℂ)
    (ε : ℝ) : Prop :=
  traceDistance (qkdRealState q ρ) (qkdIdealState q ρ) ≤ ε

/-- Exact trace distance between the real QKD state `ρ_{E, K_A, K_B}` and the hybrid state
`ρ_{E, K_A, K_A}` equals the key disagreement probability `Pr[K_A ≠ K_B]`. -/
private theorem traceDistance_qkdRealState_diagKeyState (q : PMF (K × K)) {ρ : K × K → Matrix ι ι ℂ}
    (hρ : ∀ ab, IsDensityMatrix (ρ ab)) :
    traceDistance (qkdRealState q ρ) (diagKeyState (q.map Prod.fst) (quantumMarginalGiven q ρ)) =
      qkdDisagreementProb q := by
  rw [qkdRealState, classicalQuantumState, diagKeyState, traceDistance_blockDiagonal,
    qkdDisagreementProb, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hrow (a : K) :
      ∑ b : K, traceDistance ((q (a, b)).toReal • ρ (a, b))
          (if a = b then ((q.map Prod.fst) a).toReal • quantumMarginalGiven q ρ a else 0) =
        ∑ b : K, if a ≠ b then (q (a, b)).toReal else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hdiag :
        traceDistance ((q (a, a)).toReal • ρ (a, a))
            (if a = a then ((q.map Prod.fst) a).toReal • quantumMarginalGiven q ρ a else 0) =
          (1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase a, (q (a, b)).toReal := by
      simp only [ite_true]
      rw [smul_quantumMarginalGiven q ρ a,
        ← Finset.add_sum_erase Finset.univ (fun b => (q (a, b)).toReal • ρ (a, b))
          (Finset.mem_univ a)]
      unfold traceDistance
      have hsub : (q (a, a)).toReal • ρ (a, a) -
          ((q (a, a)).toReal • ρ (a, a) + ∑ b ∈ Finset.univ.erase a, (q (a, b)).toReal • ρ (a, b)) =
          -(∑ b ∈ Finset.univ.erase a, (q (a, b)).toReal • ρ (a, b)) := by abel
      rw [hsub, Matrix.traceNorm_neg]
      have hpsd : (∑ b ∈ Finset.univ.erase a, (q (a, b)).toReal • ρ (a, b)).PosSemidef :=
        Matrix.posSemidef_sum _ fun b _ => (hρ (a, b)).posSemidef.smul ENNReal.toReal_nonneg
      rw [hpsd.traceNorm_eq_trace_re, Matrix.trace_sum, Complex.re_sum]
      have htr (b : K) : ((q (a, b)).toReal • ρ (a, b)).trace.re = (q (a, b)).toReal := by
        simp only [Matrix.trace_smul, (hρ (a, b)).trace_eq_one, Complex.real_smul, mul_one,
          Complex.ofReal_re]
      rw [Finset.sum_congr rfl fun b _ => htr b]
      ring
    have hoff :
        ∑ b ∈ Finset.univ.erase a,
          traceDistance ((q (a, b)).toReal • ρ (a, b))
            (if a = b then ((q.map Prod.fst) a).toReal • quantumMarginalGiven q ρ a else 0) =
          (1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase a, (q (a, b)).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      simp only [hab, ite_false]
      unfold traceDistance
      rw [sub_zero]
      have hpsd : ((q (a, b)).toReal • ρ (a, b)).PosSemidef :=
        (hρ (a, b)).posSemidef.smul ENNReal.toReal_nonneg
      rw [hpsd.traceNorm_eq_trace_re, Matrix.trace_smul, (hρ (a, b)).trace_eq_one,
        Complex.real_smul, mul_one, Complex.ofReal_re]
      ring
    have hrhs : (∑ b : K, if a ≠ b then (q (a, b)).toReal else 0) =
        ∑ b ∈ Finset.univ.erase a, (q (a, b)).toReal := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      simp only [hab, not_false_eq_true, ite_true]
    rw [hdiag, hoff, hrhs]
    ring
  exact Finset.sum_congr rfl fun a _ => hrow a

/-- Exact trace distance between the hybrid diagonal state `ρ_{E, K_A, K_A}` and the ideal QKD
state equals the secrecy trace distance on `(E, K_A)`. -/
private theorem traceDistance_diagKeyState_qkdIdealState [Nonempty K] (q : PMF (K × K))
    (ρ : K × K → Matrix ι ι ℂ) :
    traceDistance (diagKeyState (q.map Prod.fst) (quantumMarginalGiven q ρ)) (qkdIdealState q ρ) =
      traceDistance (classicalQuantumState (q.map Prod.fst) (quantumMarginalGiven q ρ))
        (classicalQuantumState (PMF.uniformOfFintype K)
          (fun _ => partialTraceRight (classicalQuantumState q ρ))) := by
  rw [diagKeyState, qkdIdealState, diagKeyState, traceDistance_blockDiagonal,
    traceDistance_classicalQuantumState, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a
    (fun b _ hba => by simp only [Ne.symm hba, ite_false, traceDistance_self]) (by simp)]
  simp only [ite_true]

/-- **Renner's composable QKD security composition** (Renner 2005, Section 6.1.3, Remark 6.1.3,
printed p. 91 / `arXiv:quant-ph/0512258v2` PDF p. 93):
`ε_cor`-correctness and `ε_sec`-secrecy together imply `(ε_cor + ε_sec)`-composable security. -/
theorem qkd_composable_of_correct_secret [Nonempty K] (q : PMF (K × K))
    {ρ : K × K → Matrix ι ι ℂ} (hρ : ∀ ab, IsDensityMatrix (ρ ab)) {ε_cor ε_sec : ℝ}
    (hcor : IsQKDCorrect q ε_cor) (hsec : IsQKDSecret q ρ ε_sec) :
    IsQKDComposableSecure q ρ (ε_cor + ε_sec) := by
  unfold IsQKDComposableSecure
  have htri := traceDistance_triangle (qkdRealState q ρ)
    (diagKeyState (q.map Prod.fst) (quantumMarginalGiven q ρ)) (qkdIdealState q ρ)
  rw [traceDistance_qkdRealState_diagKeyState q hρ,
    traceDistance_diagKeyState_qkdIdealState q ρ] at htri
  exact htri.trans (add_le_add hcor hsec)

end ComposableQKD

/-! ### Error correction leakage, privacy amplification, and QKD post-processing security -/

section QKDPostProcessing

variable {ι S X Y : Type*}

/-- Joint distribution of the independent hash seed and the post-error-correction key pair
`(X_A, X_B)`. -/
private noncomputable def paSeedKeyPMF (seed : PMF S) (pAB : PMF (X × X)) :
    PMF (S × (X × X)) :=
  seed.bind fun s => pAB.map fun ab => (s, ab)

private theorem paSeedKeyPMF_apply (seed : PMF S) (pAB : PMF (X × X)) (s : S) (ab : X × X) :
    paSeedKeyPMF seed pAB (s, ab) = seed s * pAB ab :=
  Cslib.Probability.PMF.bind_map_prodMk_apply seed (fun _ => pAB) (s, ab)

/-- Joint distribution of Alice's and Bob's final keys `(K_A, K_B) = (H s X_A, H s X_B)` after
privacy amplification with independent seed `s ~ seed`. -/
noncomputable def paKeyPMF (seed : PMF S) (H : S → X → Y) (pAB : PMF (X × X)) :
    PMF (Y × Y) :=
  (paSeedKeyPMF seed pAB).map fun (s, (xA, xB)) => (H s xA, H s xB)

/-- Distributional characterization of `paKeyPMF`: draw `s ~ seed` and `(xA, xB) ~ pAB`
independently, then apply `H s` to both components. -/
theorem paKeyPMF_eq_bind (seed : PMF S) (H : S → X → Y) (pAB : PMF (X × X)) :
    paKeyPMF seed H pAB =
      seed.bind fun s => pAB.map fun (xA, xB) => (H s xA, H s xB) := by
  rw [paKeyPMF, paSeedKeyPMF, PMF.map_bind]
  congr 1
  funext s
  rw [PMF.map_comp]
  rfl

/-- Eve's pre-privacy-amplification state augmented with the classical error-correction leakage
`ecLeak x_A : Fin (2 ^ leakEC)` and the public privacy-amplification hash seed `s : S`. -/
private noncomputable def paRawEveState [DecidableEq S] {leakEC : ℕ}
    (ecLeak : X → Fin (2 ^ leakEC)) (ρ : X × X → Matrix ι ι ℂ) :
    S × (X × X) → Matrix ((ι × Fin (2 ^ leakEC)) × S) ((ι × Fin (2 ^ leakEC)) × S) ℂ
  | (s, (xA, xB)) => (ρ (xA, xB) ⊗ₖ pureState (ket (ecLeak xA))) ⊗ₖ pureState (ket s)

/-- Eve's conditional quantum–classical state given the final key pair `(K_A, K_B)` after error
correction (leaking `leakEC` bits) and privacy amplification with seed `s ~ seed`. -/
noncomputable def paEveState [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    {leakEC : ℕ} (seed : PMF S) (H : S → X → Y)
    (ecLeak : X → Fin (2 ^ leakEC)) (pAB : PMF (X × X)) (ρ : X × X → Matrix ι ι ℂ) :
    Y × Y → Matrix ((ι × Fin (2 ^ leakEC)) × S) ((ι × Fin (2 ^ leakEC)) × S) ℂ :=
  quantumMarginalGivenMap (paSeedKeyPMF seed pAB) (paRawEveState ecLeak ρ)
    fun (s, (xA, xB)) => (H s xA, H s xB)

/-- Blockwise characterization of `paEveState`: multiplying by the final key-pair probability sums
the weighted EC-leaked and seed-tagged states over all `(s, xA, xB)` hashing to `kab`. -/
theorem smul_paEveState [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X]
    [DecidableEq Y] {leakEC : ℕ} (seed : PMF S) (H : S → X → Y)
    (ecLeak : X → Fin (2 ^ leakEC)) (pAB : PMF (X × X)) (ρ : X × X → Matrix ι ι ℂ)
    (kab : Y × Y) :
    (paKeyPMF seed H pAB kab).toReal • paEveState seed H ecLeak pAB ρ kab =
      ∑ s : S, ∑ ab : X × X,
        if (H s ab.1, H s ab.2) = kab then
          ((seed s).toReal * (pAB ab).toReal) •
            ((ρ ab ⊗ₖ pureState (ket (ecLeak ab.1))) ⊗ₖ pureState (ket s))
        else 0 := by
  unfold paKeyPMF paEveState
  rw [smul_quantumMarginalGivenMap, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun ⟨xA, xB⟩ _ => ?_
  simp only [paRawEveState, paSeedKeyPMF_apply, ENNReal.toReal_mul]

/-- `paEveState` consists of valid density matrices. -/
theorem isDensityMatrix_paEveState [Fintype ι] [Fintype S] [DecidableEq S] [Fintype X]
    [DecidableEq X] {leakEC : ℕ} (seed : PMF S) (H : S → X → Y)
    (ecLeak : X → Fin (2 ^ leakEC)) (pAB : PMF (X × X)) {ρ : X × X → Matrix ι ι ℂ}
    (hρ : ∀ ab, IsDensityMatrix (ρ ab)) (kab : Y × Y) :
    IsDensityMatrix (paEveState seed H ecLeak pAB ρ kab) := by
  unfold paEveState
  refine isDensityMatrix_quantumMarginalGivenMap (paSeedKeyPMF seed pAB) ?_ _ kab
  rintro ⟨s, ⟨xA, xB⟩⟩
  exact ((hρ (xA, xB)).kronecker (isDensityMatrix_pureState (norm_ket _))).kronecker
    (isDensityMatrix_pureState (norm_ket _))

/-- Privacy amplification preserves correctness: if `Pr[X_A ≠ X_B] ≤ ε_cor`, then
`Pr[H s X_A ≠ H s X_B] ≤ ε_cor`. -/
private theorem isQKDCorrect_paKeyPMF [Finite S] [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (seed : PMF S) (H : S → X → Y) (pAB : PMF (X × X)) {ε_cor : ℝ}
    (hcor : IsQKDCorrect pAB ε_cor) :
    IsQKDCorrect (paKeyPMF seed H pAB) ε_cor := by
  let _ := Fintype.ofFinite S
  have hscoreY : qkdDisagreementProb (paKeyPMF seed H pAB) =
      ∑ ab : Y × Y, (paKeyPMF seed H pAB ab).toReal * (if ab.1 ≠ ab.2 then 1 else 0) :=
    Finset.sum_congr rfl fun ab _ => by split_ifs <;> simp
  rw [IsQKDCorrect, hscoreY, paKeyPMF_eq_bind, Cslib.Probability.PMF.sum_bind_mul]
  calc ∑ s : S, (seed s).toReal *
        ∑ kab : Y × Y, ((pAB.map fun (xA, xB) => (H s xA, H s xB)) kab).toReal *
          (if kab.1 ≠ kab.2 then (1 : ℝ) else 0)
      = ∑ s : S, (seed s).toReal *
          ∑ ab : X × X, (pAB ab).toReal * (if H s ab.1 ≠ H s ab.2 then 1 else 0) := by
        simp_rw [Cslib.Probability.PMF.sum_map_mul]
    _ ≤ ∑ s : S, (seed s).toReal * qkdDisagreementProb pAB := by
        refine Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        unfold qkdDisagreementProb
        refine Finset.sum_le_sum fun ab _ => ?_
        split_ifs with h1 h2
        · simp
        · exact False.elim (h1 (congrArg (H s) (not_ne_iff.mp h2)))
        · simp [ENNReal.toReal_nonneg]
        · simp
    _ = qkdDisagreementProb pAB := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal seed, one_mul]
    _ ≤ ε_cor := hcor

private theorem kronecker_pureState_ket {α β : Type*} [DecidableEq β]
    (M : Matrix α α ℂ) (s : β) :
    M ⊗ₖ pureState (ket s) = Matrix.blockDiagonal fun s' : β => if s' = s then M else 0 := by
  ext ⟨i, s₁⟩ ⟨j, s₂⟩
  by_cases h12 : s₁ = s₂
  · subst h12
    by_cases h1 : s₁ = s <;>
      simp [kroneckerMap_apply, pureState_apply, ket_apply, Matrix.blockDiagonal_apply, h1]
  · by_cases h1 : s₁ = s <;> by_cases h2 : s₂ = s <;>
      simp [kroneckerMap_apply, pureState_apply, ket_apply, Matrix.blockDiagonal_apply, h1, h2,
        h12, Ne.symm]

private theorem blockDiagonal_blockDiagonal_submatrix_prodAssoc {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ] (B : β → γ → Matrix α α ℂ) :
    (Matrix.blockDiagonal fun y : γ => Matrix.blockDiagonal fun s : β => B s y).submatrix
      (Equiv.prodAssoc α β γ).symm (Equiv.prodAssoc α β γ).symm =
      Matrix.blockDiagonal fun sy : β × γ => B sy.1 sy.2 := by
  ext ⟨a, ⟨s, y⟩⟩ ⟨a', ⟨s', y'⟩⟩
  by_cases hy : y = y' <;> by_cases hs : s = s' <;>
    simp [Equiv.prodAssoc_symm_apply, Matrix.blockDiagonal_apply, hy, hs]

/-- Summing `paRawEveState` over any filter `P s x_A` yields a seed-indexed block-diagonal matrix
of EC-leaked marginal states. -/
private theorem sum_paRawEveState_filter_eq_blockDiagonal [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] {leakEC : ℕ} (seed : PMF S) (ecLeak : X → Fin (2 ^ leakEC))
    (pAB : PMF (X × X)) (ρ : X × X → Matrix ι ι ℂ) (P : S → X → Prop)
    [∀ s, DecidablePred (P s)] :
    ∑ sab ∈ Finset.univ.filter (fun z : S × (X × X) => P z.1 z.2.1),
      (paSeedKeyPMF seed pAB sab).toReal • paRawEveState ecLeak ρ sab =
      Matrix.blockDiagonal fun s : S =>
        (seed s).toReal • ∑ xA ∈ Finset.univ.filter (P s),
          ((pAB.map Prod.fst) xA).toReal •
            leakState ecLeak (quantumMarginalGiven pAB ρ) xA := by
  have hsum_s (s : S) :
      ∑ ab : X × X, (if P s ab.1 then
        (paSeedKeyPMF seed pAB (s, ab)).toReal • paRawEveState ecLeak ρ (s, ab) else 0) =
      ((seed s).toReal • ∑ xA ∈ Finset.univ.filter (P s),
        ((pAB.map Prod.fst) xA).toReal •
          leakState ecLeak (quantumMarginalGiven pAB ρ) xA) ⊗ₖ pureState (ket s) := by
    rw [Fintype.sum_prod_type]
    ext ⟨⟨i, t⟩, s₁⟩ ⟨⟨j, t'⟩, s₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, paRawEveState, paSeedKeyPMF_apply,
      ENNReal.toReal_mul, leakState, kroneckerMap_apply, Complex.real_smul, Finset.sum_filter,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xA _ => ?_
    have hmarg := congrFun (congrFun (smul_quantumMarginalGiven pAB ρ xA) i) j
    simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul] at hmarg
    by_cases hP : P s xA
    · simp only [hP, ite_true, Matrix.smul_apply, kroneckerMap_apply, Complex.real_smul]
      rw [← mul_assoc (((pAB.map Prod.fst) xA).toReal : ℂ), hmarg, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun xB _ => ?_
      push_cast
      ring
    · simp [hP]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [hsum_s, kronecker_pureState_ket]
  ext ⟨a, s₁⟩ ⟨b, s₂⟩
  simp only [Matrix.sum_apply, Matrix.blockDiagonal_apply]
  by_cases hs : s₁ = s₂
  · subst hs
    simp only [ite_true, apply_ite (fun M : Matrix _ _ ℂ => M a b), Matrix.zero_apply,
      Finset.sum_ite_eq, Finset.mem_univ]
  · simp [hs]

/-- Reindexing Alice's post-PA state `(E × T × S) × Y` by `Equiv.prodAssoc` recovers
`hashedCQState` on the leaked state
`(pAB.map Prod.fst, leakState ecLeak (quantumMarginalGiven pAB ρ))`. -/
private theorem paAliceState_submatrix_eq_hashedCQState [Fintype S] [DecidableEq S] [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] {leakEC : ℕ} (seed : PMF S)
    (H : S → X → Y) (ecLeak : X → Fin (2 ^ leakEC)) (pAB : PMF (X × X))
    (ρ : X × X → Matrix ι ι ℂ) :
    (classicalQuantumState ((paKeyPMF seed H pAB).map Prod.fst)
      (quantumMarginalGiven (paKeyPMF seed H pAB) (paEveState seed H ecLeak pAB ρ))).submatrix
        (Equiv.prodAssoc (ι × Fin (2 ^ leakEC)) S Y).symm
        (Equiv.prodAssoc (ι × Fin (2 ^ leakEC)) S Y).symm =
      hashedCQState seed H (pAB.map Prod.fst) (leakState ecLeak (quantumMarginalGiven pAB ρ)) := by
  let J := paSeedKeyPMF seed pAB
  let ρETS := paRawEveState (S := S) ecLeak ρ
  let keyPair : S × (X × X) → Y × Y := fun (s, (xA, xB)) => (H s xA, H s xB)
  have hcq : classicalQuantumState ((paKeyPMF seed H pAB).map Prod.fst)
      (quantumMarginalGiven (paKeyPMF seed H pAB) (paEveState seed H ecLeak pAB ρ)) =
      classicalQuantumMarginal J ρETS (Prod.fst ∘ keyPair) := by
    rw [← classicalQuantumMarginal_comp_of_eq J ρETS keyPair (paKeyPMF seed H pAB)
      (paEveState seed H ecLeak pAB ρ) Prod.fst
      (classicalQuantumMarginal_eq_state (Y := Y × Y) J ρETS keyPair).symm,
      classicalQuantumState, classicalQuantumMarginal]
    congr 1
    funext k
    rw [smul_quantumMarginalGiven, Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single k (fun a _ ha => Finset.sum_eq_zero fun _ _ => by simp [ha]) (by simp)]
    exact Finset.sum_congr rfl fun _ _ => by simp
  rw [hcq, classicalQuantumMarginal, hashedCQState,
    ← blockDiagonal_blockDiagonal_submatrix_prodAssoc (fun s y =>
      hashedBlock seed H (pAB.map Prod.fst)
        (leakState ecLeak (quantumMarginalGiven pAB ρ)) (s, y))]
  congr 1
  congr 1
  funext y
  exact sum_paRawEveState_filter_eq_blockDiagonal seed ecLeak pAB ρ (fun s xA => H s xA = y)

/-- Reindexing the ideal Alice+Eve state recovers `idealHashedCQState`. -/
private theorem paIdealState_submatrix_eq_idealHashedCQState [Fintype S] [DecidableEq S]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] {leakEC : ℕ}
    (seed : PMF S) (H : S → X → Y) (ecLeak : X → Fin (2 ^ leakEC)) (pAB : PMF (X × X))
    (ρ : X × X → Matrix ι ι ℂ) :
    (classicalQuantumState (PMF.uniformOfFintype Y)
      (fun _ => partialTraceRight
        (classicalQuantumState (paKeyPMF seed H pAB) (paEveState seed H ecLeak pAB ρ)))).submatrix
        (Equiv.prodAssoc (ι × Fin (2 ^ leakEC)) S Y).symm
        (Equiv.prodAssoc (ι × Fin (2 ^ leakEC)) S Y).symm =
      idealHashedCQState (Y := Y) seed (pAB.map Prod.fst)
        (leakState ecLeak (quantumMarginalGiven pAB ρ)) := by
  let J := paSeedKeyPMF seed pAB
  let ρETS := paRawEveState (S := S) ecLeak ρ
  let keyPair : S × (X × X) → Y × Y := fun (s, (xA, xB)) => (H s xA, H s xB)
  have hmarg : partialTraceRight
      (classicalQuantumState (paKeyPMF seed H pAB) (paEveState seed H ecLeak pAB ρ)) =
      Matrix.blockDiagonal fun s : S =>
        (seed s).toReal • partialTraceRight (classicalQuantumState (pAB.map Prod.fst)
          (leakState ecLeak (quantumMarginalGiven pAB ρ))) := by
    unfold paKeyPMF paEveState
    rw [← classicalQuantumMarginal_eq_state (Y := Y × Y) J ρETS keyPair,
      partialTraceRight_classicalQuantumMarginal, partialTraceRight_classicalQuantumState]
    simpa only [Finset.filter_true, partialTraceRight_classicalQuantumState] using
      sum_paRawEveState_filter_eq_blockDiagonal seed ecLeak pAB ρ (fun _ _ => True)
  rw [hmarg, classicalQuantumState, idealHashedCQState,
    ← blockDiagonal_blockDiagonal_submatrix_prodAssoc (fun s y =>
      idealHashedBlock (Y := Y) seed (pAB.map Prod.fst)
        (leakState ecLeak (quantumMarginalGiven pAB ρ)) (s, y))]
  congr 1
  congr 1
  funext y
  rw [← Matrix.blockDiagonal_smul]
  congr 1
  funext s
  simp only [idealHashedBlock, Pi.smul_apply, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_smul, mul_comm]

/-- **Renner's Composable QKD Post-Processing Security Theorem** (Renner 2005, Section 6.4,
Fig. 6.3 and Lemma 6.4.1, printed pp. 97-99 / `arXiv:quant-ph/0512258v2` PDF pp. 99-101):
formalizes Renner's protocol-independent classical post-processing (error correction +
privacy amplification) composable security reduction for normalized post-EC states conditioned on
not aborting. Combining error-correction correctness `IsQKDCorrect pAB ε_cor`, an assumed pre-EC
smooth min-entropy lower bound `h ≤ H_min^ε(X_A | E)`, classical EC leakage of `leakEC` bits
(`ecLeak : X → Fin (2 ^ leakEC)`), and privacy amplification with a two-universal hash family
`H : S → X → Y` (`|Y| = 2 ^ m`) yields composable QKD security with total trace-distance error at
most `ε_cor + 2 * ε + (1 / 2) * √(2 ^ (m + leakEC - h))`.

The finite-key BB84 parameter-estimation bridge from empirical QBER to `hent` (for end-to-end
BB84 security) is tracked in issue #18291. -/
theorem qkd_postProcessing_composable_security [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {m leakEC : ℕ} (hY : Fintype.card Y = 2 ^ m)
    {seed : PMF S} {H : S → X → Y} (hH : IsTwoUniversal seed H)
    (ecLeak : X → Fin (2 ^ leakEC)) (pAB : PMF (X × X)) {ρ : X × X → Matrix ι ι ℂ}
    (hρ : ∀ ab, IsDensityMatrix (ρ ab)) {ε_cor ε h : ℝ} (hε : 0 ≤ ε)
    (hcor : IsQKDCorrect pAB ε_cor)
    (hent : h ≤ smoothMinEntropy ε (pAB.map Prod.fst) (quantumMarginalGiven pAB ρ)) :
    IsQKDComposableSecure (paKeyPMF seed H pAB) (paEveState seed H ecLeak pAB ρ)
      (ε_cor + 2 * ε + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((m : ℝ) + (leakEC : ℝ) - h))) := by
  have hmarg_dm := isDensityMatrix_quantumMarginalGiven pAB hρ
  have hchain : h - (leakEC : ℝ) ≤
      smoothMinEntropy ε (pAB.map Prod.fst) (leakState ecLeak (quantumMarginalGiven pAB ρ)) := by
    have hc := smoothMinEntropy_leakage_ge hε (pAB.map Prod.fst) hmarg_dm ecLeak
    have hlog : Real.logb 2 (Fintype.card (Fin (2 ^ leakEC)) : ℝ) = (leakEC : ℝ) := by
      rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    linarith
  have hlhl := quantumLeftoverHashLemma_smooth_of_card_eq_two_pow hY hε hH (pAB.map Prod.fst)
    (isDensityMatrix_leakState ecLeak hmarg_dm)
  have hsec_pa : IsQKDSecret (paKeyPMF seed H pAB) (paEveState seed H ecLeak pAB ρ)
      (2 * ε + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((m : ℝ) + (leakEC : ℝ) - h))) := by
    unfold IsQKDSecret
    rw [← traceDistance_submatrix_equiv (Equiv.prodAssoc (ι × Fin (2 ^ leakEC)) S Y).symm,
      paAliceState_submatrix_eq_hashedCQState, paIdealState_submatrix_eq_idealHashedCQState]
    have hsq := Real.sqrt_le_sqrt
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith :
        (m : ℝ) - smoothMinEntropy ε (pAB.map Prod.fst)
          (leakState ecLeak (quantumMarginalGiven pAB ρ)) ≤ (m : ℝ) + (leakEC : ℝ) - h))
    linarith
  have hcomp := qkd_composable_of_correct_secret (paKeyPMF seed H pAB)
    (isDensityMatrix_paEveState seed H ecLeak pAB hρ) (isQKDCorrect_paKeyPMF seed H pAB hcor)
    hsec_pa
  unfold IsQKDComposableSecure at hcomp ⊢
  linarith

end QKDPostProcessing

/-! ### Inline negative and non-vacuity witnesses -/

/-- Negative correctness witness: a deterministic disagreeing key pair fails `IsQKDCorrect` at
tolerance `1 / 2`. -/
private example : ¬ IsQKDCorrect (PMF.pure (false, true)) (1 / 2) := by
  unfold IsQKDCorrect qkdDisagreementProb
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, PMF.pure_apply, Prod.mk.injEq,
    Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ite_true, ite_false,
    ne_eq, not_true_eq_false, not_false_eq_true, ENNReal.toReal_one, ENNReal.toReal_zero]
  norm_num

/-- Non-vacuity witness: instantiating `qkd_postProcessing_composable_security` with the concrete
two-universal affine hash family `affineHash` over `ZMod 2` (`10` raw bits, `2` bits of EC leakage,
`2`-bit final key, zero error-correction failure) yields a non-trivial composable security bound
`≤ 1 / 16 < 1`. -/
private example :
    let X := Fin 10 → ZMod 2
    let S := Matrix (Fin 2) (Fin 10) (ZMod 2) × (Fin 2 → ZMod 2)
    let seed : PMF S := PMF.uniformOfFintype S
    let pAB : PMF (X × X) := (PMF.uniformOfFintype X).map fun x => (x, x)
    let ρ : X × X → Matrix (Fin 2) (Fin 2) ℂ := fun _ => pureState (ket (0 : Fin 2))
    let ecLeak : X → Fin (2 ^ 2) := fun _ => 0
    IsQKDComposableSecure (paKeyPMF seed affineHash pAB)
      (paEveState seed affineHash ecLeak pAB ρ) (1 / 16) := by
  intro X S seed pAB ρ ecLeak
  let Y := Fin 2 → ZMod 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH : IsTwoUniversal seed
      (affineHash : S → X → Y) :=
    (isPairwiseIndependentHash_affineHash (F := ZMod 2) (m := Fin 2) (n := Fin 10)).isTwoUniversal
  have hcardY : Fintype.card Y = 2 ^ 2 := by
    simp only [Y, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardX : Fintype.card X = 2 ^ 10 := by
    simp only [X, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hρ : ∀ ab, IsDensityMatrix (ρ ab) :=
    fun _ => isDensityMatrix_pureState (norm_ket (0 : Fin 2))
  have hcor : IsQKDCorrect pAB 0 := by
    unfold IsQKDCorrect qkdDisagreementProb
    have hzero : ∀ ab : X × X, (if ab.1 ≠ ab.2 then (pAB ab).toReal else 0) = 0 := fun ⟨a, b⟩ => by
      by_cases hab : a = b
      · subst hab
        simp only [ne_eq, not_true_eq_false, ite_false]
      · simp only [hab, ne_eq, not_false_eq_true, ite_true, pAB, PMF.map_apply]
        rw [tsum_eq_zero_iff.mpr fun x => by
          have hne : (a, b) ≠ (x, x) := fun h =>
            hab ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
          simp only [hne, ite_false], ENNReal.toReal_zero]
    rw [Finset.sum_eq_zero fun ab _ => hzero ab]
  have hf : pAB.map Prod.fst = PMF.uniformOfFintype X := by
    simp only [pAB, PMF.map_comp]
    exact PMF.map_id _
  have hmarg : quantumMarginalGiven pAB ρ = fun _ => pureState (ket (0 : Fin 2)) := by
    funext x
    rw [quantumMarginalGiven, partialTraceRight_classicalQuantumState]
    simp only [ρ, ← Finset.sum_smul, Cslib.Probability.PMF.sum_toReal, one_smul]
  have hent : (10 : ℝ) ≤ smoothMinEntropy 0 (pAB.map Prod.fst) (quantumMarginalGiven pAB ρ) := by
    rw [smoothMinEntropy_zero _ (isDensityMatrix_quantumMarginalGiven pAB hρ), hf, hmarg,
      condMinEntropy_const _ (isDensityMatrix_pureState (norm_ket (0 : Fin 2))),
      Cslib.Probability.PMF.minEntropy_uniformOfFintype, hcardX, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  have hsec := qkd_postProcessing_composable_security (m := 2) (leakEC := 2) hcardY hH ecLeak pAB
    hρ le_rfl hcor hent
  have heval : (0 : ℝ) + 2 * 0 + (1 / 2 : ℝ) *
      Real.sqrt ((2 : ℝ) ^ (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 10)) = 1 / 16 := by
    have hpow : (2 : ℝ) ^ (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 10) = (1 / 8 : ℝ) ^ 2 := by
      have : ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 10 = ((-6 : ℤ) : ℝ) := by norm_num
      rw [this, Real.rpow_intCast]
      norm_num
    rw [hpow, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  rwa [heval] at hsec

end Cslib.Crypto.Quantum.Information
