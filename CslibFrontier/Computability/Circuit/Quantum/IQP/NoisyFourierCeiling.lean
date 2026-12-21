/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.NoisyCircuit
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePart
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Probability.PMF.Simplex
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Walsh–Fourier damping and low-degree classical ceilings for noisy IQP circuits

Under independent single-qubit depolarizing noise of rate `γ ∈ [0, 1]` before computational-basis
readout (`depolLayerDensity (3 * γ / 4)` in `Cslib.Quantum.NoisyCircuit`), the computational-basis
diagonal evolves by the Boolean noise operator `Cslib.BitString.noiseOp (1 - γ)`
(`depolLayerDensity_diagProb_eq_noiseOp`), so high-weight Fourier modes decay exponentially in their
size `#S`:

`fourierCoeff p̃ S = (1 - γ) ^ #S · fourierCoeff p S`.

Truncating the Fourier expansion at degree `k` (`Cslib.BitString.lowDegreePart k`, supported on
the `∑_{j = 0}^k C(n, j)` subsets of size at most `k`, cf. `Cslib.BitString.card_filter_weight_le`)
incurs an `ℓ₂` tail bounded via Parseval (`Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq`) by
`(1 - γ) ^ (2 * (k + 1))` times the ideal second moment (`noiseOp_lowDegree_l2_tail_le`), and an
`ℓ₁` error bounded by `√B · (1 - γ) ^ (k + 1)` whenever the ideal distribution satisfies the
collision-probability bound `∑_x p(x)² ≤ B · 2⁻ⁿ` (`noiseOp_lowDegree_l1_le`). Projecting the
unit-sum low-degree truncation onto the probability simplex via `Cslib.Probability.PMF.projectToPMF`
incurs zero factor-of-2 loss (`Cslib.Probability.PMF.dist_projectToPMF_le_half_of_sum_eq_one`),
yielding genuine `PMF (BitString n)` statistical distance and `Cslib.Probability.CloseTo` ceilings
at degree `k ≥ ln(1 / ε) / γ` in the anti-concentrated regime `B ≤ 4`
([BremnerMontanaroShepherd2017]).

## Main definitions

* `Cslib.Quantum.IQP.diagProb`, `Cslib.Quantum.IQP.idealOutputProb`,
  `Cslib.Quantum.IQP.noisyReadoutProb`, `Cslib.Quantum.IQP.fullNoisyOutputProb`:
  computational-basis diagonal probabilities of density matrices, ideal circuit output
  probabilities, single-layer depolarized readout probabilities, and all-layer noisy circuit
  output probabilities from `Cslib.Quantum.NoisyCircuit`.
* `Cslib.Quantum.IQP.noisyReadoutPMF`, `Cslib.Quantum.IQP.fullNoisyOutputPMF`:
  the noisy circuit output `PMF`s constructed via `Cslib.Probability.PMF.ofRealWeights`.

## Main results

* `Cslib.Quantum.IQP.depolLayerDensity_one_eq_standard`,
  `Cslib.Quantum.IQP.depolLayerDensity_diagProb_eq_noiseOp`,
  `Cslib.Quantum.IQP.depolLayerDensity_fourierCoeff_eq_damped`,
  `Cslib.Quantum.IQP.noisyIQP_fourierCoeff_eq_damped`,
  `Cslib.Quantum.IQP.noisyCircuit_fourierCoeff_eq_damped`:
  exact single-qubit depolarizing equivalence, `Cslib.BitString.noiseOp (1 - γ)` diagonal
  evolution, and Fourier damping `(1 - γ) ^ #S` for canonical `depolLayerDensity (3 * γ / 4)` and
  full all-layer `noisyMeasureProb`.
* `Cslib.Quantum.IQP.noiseOp_lowDegree_l2_tail_le`,
  `Cslib.Quantum.IQP.noiseOp_lowDegree_l1_le`:
  general `ℓ₂` and `ℓ₁` degree-`k` truncation bounds for `Cslib.BitString.noiseOp (1 - γ)`
  ([BremnerMontanaroShepherd2017]; [ODonnell2014], Chapters 1–2).
* `Cslib.Quantum.IQP.noisyIQP_lowDegree_pmf_dist_le`,
  `Cslib.Quantum.IQP.noisyIQP_lowDegree_pmf_closeTo`,
  `Cslib.Quantum.IQP.noisyIQP_ensemble_lowDegree_pmf_dist_le`,
  `Cslib.Quantum.IQP.noisyIQP_ensemble_lowDegree_pmf_dist_le_eps`,
  `Cslib.Quantum.IQP.noisyCircuit_lowDegree_pmf_closeTo`:
  single-circuit, ensemble-averaged, and full all-layer genuine `PMF` low-degree truncation
  ceilings ([BremnerMontanaroShepherd2017]).

## Scope

* This module formalizes the analytic Walsh–Fourier damping and statistical-distance approximation
  bounds paired with the low-degree Fourier support cardinality
  `Cslib.BitString.card_filter_weight_le`; algorithmic realization by a concrete classical Turing
  machine sampler is outside the scope of this file.
* The all-layer bound `noisyCircuit_lowDegree_pmf_closeTo` is parameterized directly by the
  pre-readout `noisyCircuitBodyDensity` collision probability, keeping it valid for arbitrary
  layered circuits without assuming noise monotonicity through intermediate gates.

## References

* [M. J. Bremner, A. Montanaro, D. J. Shepherd, *Average-case complexity versus approximate
  simulation of commuting quantum computations*][BremnerMontanaroShepherd2016]
* [M. J. Bremner, A. Montanaro, D. J. Shepherd, *Achieving quantum supremacy with sparse and
  noisy commuting quantum computations*][BremnerMontanaroShepherd2017]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Chapters 1–2
-/

public section

namespace Cslib.Quantum.IQP

open Matrix Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Section 1: Canonical `NoisyCircuit` depolarizing bridge to `Cslib.BitString.noiseOp` -/

/-- Computational-basis diagonal probability `(ρ x x).re` of a density matrix `ρ`. -/
@[expose] def diagProb {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : BitString n) : ℝ :=
  (ρ x x).re

/-- Ideal computational-basis output probability `|⟨x|C|0ⁿ⟩|²` of a quantum circuit `C`. -/
@[expose] noncomputable def idealOutputProb {n : ℕ} (C : Circuit n) (x : BitString n) : ℝ :=
  measureProb (Circuit.run C (fun _ => false)) {x}

/-- Output probability of `C` on `|0ⁿ⟩` after one layer of independent single-qubit depolarizing
noise at rate `γ` (implemented via canonical `depolLayerDensity (3 * γ / 4)`). -/
@[expose] noncomputable def noisyReadoutProb {n : ℕ} (C : Circuit n) (γ : ℝ)
    (x : BitString n) : ℝ :=
  (depolLayerDensity (3 * γ / 4) (pureState (Circuit.run C (fun _ => false))) x x).re

/-- Output probability of a full all-layer noisy layered circuit `L` on initial state `ψ` at
single-qubit depolarizing rate `γ` (canonical `noisyMeasureProb L ψ (3 * γ / 4)`). -/
@[expose] noncomputable def fullNoisyOutputProb {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (γ : ℝ) (x : BitString n) : ℝ :=
  noisyMeasureProb L ψ (3 * γ / 4) {x}

private theorem pauliLayer_conj_apply {n : ℕ} (p : Fin n → PauliError)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y z : BitString n) :
    ((Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
      (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) y z =
      (∏ q : Fin n, if (p q).z && (y + fun q => (p q).x) q then (-1 : ℂ) else 1) *
      (∏ q : Fin n, if (p q).z && (z + fun q => (p q).x) q then (-1 : ℂ) else 1) *
      ρ (y + fun q => (p q).x) (z + fun q => (p q).x) := by
  have hU (w a : BitString n) :
      (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) w a =
        if a = w + fun q => (p q).x then
          ∏ q : Fin n, if (p q).z && a q then (-1 : ℂ) else 1
        else 0 := by
    rw [pauliLayer_matrix_apply]
    refine if_congr (by
      simp only [funext_iff, Pi.add_apply, Bool.add_eq_xor]
      exact forall_congr' fun q => by cases w q <;> cases a q <;> cases (p q).x <;> decide)
      rfl rfl
  have hstar (w : BitString n) :
      star (∏ q : Fin n, if (p q).z && w q then (-1 : ℂ) else 1) =
        ∏ q : Fin n, if (p q).z && w q then (-1 : ℂ) else 1 := by
    rw [star_prod]
    exact Finset.prod_congr rfl fun q _ => by split_ifs <;> simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hU, ite_mul, zero_mul, mul_ite,
    mul_zero, star_ite, star_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hstar]
  ring

/-- **Exact `Cslib.BitString.noiseOp` bridge for `depolLayerDensity (3 * γ / 4)`**:
setting `lam = 3 * γ / 4` implements the standard single-qubit depolarizing channel
`ρ ↦ (1 - γ) ρ + γ (I / 2)`, whose computational-basis diagonal evolves by the canonical Boolean
noise operator `Cslib.BitString.noiseOp (1 - γ)`. -/
theorem depolLayerDensity_diagProb_eq_noiseOp {n : ℕ} (γ : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    diagProb (depolLayerDensity (3 * γ / 4) ρ) =
      BitString.noiseOp (1 - γ) (diagProb ρ) := by
  funext y
  have hdiag (p : Fin n → PauliError) :
      ((Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * ρ *
        (Circuit.matrix (pauliLayer p) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) y y =
        ρ (y + fun q => (p q).x) (y + fun q => (p q).x) := by
    rw [pauliLayer_conj_apply, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun q _ => by split_ifs <;> norm_num, one_mul]
  let eqv : (BitString n × BitString n) ≃ (Fin n → PauliError) :=
    ⟨fun ez q => ⟨ez.1 q, ez.2 q⟩, fun p => (fun q => (p q).x, fun q => (p q).z),
      fun _ => rfl, fun _ => rfl⟩
  simp only [diagProb, depolLayerDensity, BitString.noiseOp, BitString.bernoulliAverage,
    show (1 - (1 - γ)) / 2 = γ / 2 by ring, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    hdiag, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [eqv, Equiv.coe_fn_mk, ← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum fun (q : Fin n) (bz : Bool) => depolWeight (3 * γ / 4) ⟨e q, bz⟩]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Fintype.sum_bool]
  cases e q <;>
    simp only [depolWeight, PauliError.mk.injEq, Bool.true_eq_false, Bool.false_eq_true,
      and_false, false_and, and_self, ↓reduceIte] <;>
    ring

/-- **Exact single-qubit depolarizing channel identity**: on a single qubit (`n = 1`), setting
`lam = 3 * γ / 4` in `depolLayerDensity` yields the standard depolarizing channel
`ρ ↦ (1 - γ) ρ + (γ / 2) (tr ρ) I` (hence `(1 - γ) ρ + γ (I / 2)` on density matrices). -/
theorem depolLayerDensity_one_eq_standard (γ : ℝ)
    (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    depolLayerDensity (3 * γ / 4) ρ =
      ((1 - γ : ℝ) : ℂ) • ρ +
        ((γ / 2 : ℝ) : ℂ) • (ρ.trace • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  ext y z
  have hfun (w : Fin 1 → Bool) : w = fun _ => w 0 := funext fun q => congrArg w (Fin.eq_zero q)
  let eqv : (Bool × Bool) ≃ (Fin 1 → PauliError) :=
    ⟨fun e _ => ⟨e.1, e.2⟩, fun p => ((p 0).x, (p 0).z), fun _ => rfl,
      fun p => funext fun q => by rw [Fin.eq_zero q]⟩
  have htrace : ρ.trace = ρ (fun _ => true) (fun _ => true) +
      ρ (fun _ => false) (fun _ => false) :=
    (Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm _ _ fun _ => rfl).symm.trans
      (Fintype.sum_bool _)
  have hadd (a b : Bool) : ((fun _ : Fin 1 => a) + fun _ : Fin 1 => b) = fun _ => a ^^ b :=
    funext fun _ => Bool.add_eq_xor _ _
  simp only [depolLayerDensity, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, pauliLayer_conj_apply]
  rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type, htrace, hfun y, hfun z]
  cases y 0 <;> cases z 0 <;>
    simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_one, Fintype.sum_bool, depolWeight, hadd,
      PauliError.mk.injEq, funext_iff, forall_const, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true,
      Bool.true_eq_false, and_false, false_and, and_self, ↓reduceIte, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
    ring

/-- **Exact Fourier damping of `depolLayerDensity (3 * γ / 4)`**: each Fourier coefficient of the
computational-basis diagonal is multiplied by `(1 - γ) ^ #S`. -/
theorem depolLayerDensity_fourierCoeff_eq_damped {n : ℕ} (γ : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (S : Finset (Fin n)) :
    BitString.fourierCoeff (diagProb (depolLayerDensity (3 * γ / 4) ρ)) S =
      (1 - γ) ^ #S * BitString.fourierCoeff (diagProb ρ) S := by
  rw [depolLayerDensity_diagProb_eq_noiseOp, BitString.fourierCoeff_noiseOp]

private theorem noisyReadoutProb_eq_noiseOp {n : ℕ} (C : Circuit n) (γ : ℝ) :
    noisyReadoutProb C γ = BitString.noiseOp (1 - γ) (idealOutputProb C) := by
  have hideal : idealOutputProb C = diagProb (pureState (Circuit.run C (fun _ => false))) := by
    funext x
    simp only [idealOutputProb, diagProb, measureProb, Finset.sum_singleton, pureState_apply,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hideal]
  exact depolLayerDensity_diagProb_eq_noiseOp γ (pureState (Circuit.run C (fun _ => false)))

theorem idealOutputProb_nonneg {n : ℕ} (C : Circuit n) (x : BitString n) :
    0 ≤ idealOutputProb C x :=
  measureProb_nonneg _ _

theorem sum_idealOutputProb {n : ℕ} (C : Circuit n) :
    ∑ x : BitString n, idealOutputProb C x = 1 := by
  simpa only [idealOutputProb, measureProb, Finset.sum_singleton, Circuit.norm_run, one_pow] using
    measureProb_univ (Circuit.run C (fun _ => false))

theorem noisyReadoutProb_nonneg {n : ℕ} (C : Circuit n) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (x : BitString n) : 0 ≤ noisyReadoutProb C γ x := by
  rw [noisyReadoutProb_eq_noiseOp]
  exact BitString.noiseOp_nonneg (by linarith) (by linarith) (idealOutputProb_nonneg C) x

theorem sum_noisyReadoutProb {n : ℕ} (C : Circuit n) (γ : ℝ) :
    ∑ x : BitString n, noisyReadoutProb C γ x = 1 := by
  have h0 : BitString.fourierCoeff (noisyReadoutProb C γ) ∅ =
      BitString.fourierCoeff (idealOutputProb C) ∅ := by
    rw [noisyReadoutProb_eq_noiseOp, BitString.fourierCoeff_noiseOp]
    simp
  simp only [BitString.fourierCoeff_empty, Fintype.expect_eq_sum_div_card, BitString.card,
    Nat.cast_pow, Nat.cast_ofNat] at h0
  exact ((div_left_inj₀ (by positivity)).mp h0).trans (sum_idealOutputProb C)

/-- **Exact Fourier damping for noisy readout of any circuit `C`**
([BremnerMontanaroShepherd2017]):
`fourierCoeff (noisyReadoutProb C γ) S = (1 - γ) ^ #S * fourierCoeff (idealOutputProb C) S`. -/
theorem noisyIQP_fourierCoeff_eq_damped {n : ℕ} (C : Circuit n) (γ : ℝ) (S : Finset (Fin n)) :
    BitString.fourierCoeff (noisyReadoutProb C γ) S =
      (1 - γ) ^ #S * BitString.fourierCoeff (idealOutputProb C) S := by
  rw [noisyReadoutProb_eq_noiseOp, BitString.fourierCoeff_noiseOp]

private theorem fullNoisyOutputProb_eq_noiseOp {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (γ : ℝ) :
    fullNoisyOutputProb L ψ γ =
      BitString.noiseOp (1 - γ)
        (diagProb (noisyCircuitBodyDensity L (pureState ψ) (3 * γ / 4))) := by
  rw [← depolLayerDensity_diagProb_eq_noiseOp]
  funext x
  simp only [fullNoisyOutputProb, diagProb, noisyMeasureProb_eq_density_trace, Finset.sum_singleton,
    noisyCircuitDensity]

theorem fullNoisyOutputProb_nonneg {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : BitString n) :
    0 ≤ fullNoisyOutputProb L ψ γ x :=
  noisyMeasureProb_nonneg L ψ (by linarith) (by linarith) {x}

theorem sum_fullNoisyOutputProb {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ x : BitString n, fullNoisyOutputProb L ψ γ x = 1 := by
  have hdm := isDensityMatrix_noisyCircuitDensity L (lam := 3 * γ / 4) (by linarith) (by linarith)
    (isDensityMatrix_pureState hψ)
  have htr := congrArg Complex.re hdm.trace_eq_one
  simpa only [fullNoisyOutputProb, noisyMeasureProb_eq_density_trace, Finset.sum_singleton,
    Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re] using htr

/-- **Exact Fourier damping for full all-layer `NoisyCircuit` execution**:
the final readout depolarizing layer damps the pre-readout `noisyCircuitBodyDensity` Fourier
coefficients by `(1 - γ) ^ #S`. -/
theorem noisyCircuit_fourierCoeff_eq_damped {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    (γ : ℝ) (S : Finset (Fin n)) :
    BitString.fourierCoeff (fullNoisyOutputProb L ψ γ) S =
      (1 - γ) ^ #S *
        BitString.fourierCoeff (diagProb (noisyCircuitBodyDensity L (pureState ψ) (3 * γ / 4))) S :=
  by rw [fullNoisyOutputProb_eq_noiseOp, BitString.fourierCoeff_noiseOp]

/-! ### Section 2: General `noiseOp` low-degree `ℓ₂` and `ℓ₁` truncation bounds -/

/-- **General `ℓ₂` truncation tail bound for `Cslib.BitString.noiseOp (1 - γ)`**:
truncating `noiseOp (1 - γ) f` at degree `k` via `BitString.lowDegreePart k` incurs squared `L²`
error at most `(1 - γ) ^ (2 * (k + 1)) * 𝔼_x [f(x)²]` ([BremnerMontanaroShepherd2017];
[ODonnell2014]). -/
theorem noiseOp_lowDegree_l2_tail_le {n : ℕ} (f : BitString n → ℝ) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    𝔼 x : BitString n,
        (BitString.noiseOp (1 - γ) f x -
          BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x) ^ 2 ≤
      (1 - γ) ^ (2 * (k + 1)) * 𝔼 x : BitString n, f x ^ 2 := by
  rw [BitString.expect_sq_eq_sum_fourierCoeff_sq, BitString.expect_sq_eq_sum_fourierCoeff_sq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [BitString.fourierCoeff_sub, BitString.fourierCoeff_lowDegreePart,
    BitString.fourierCoeff_noiseOp]
  split_ifs with hS
  · rw [sub_self, zero_pow two_ne_zero]
    exact mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)
  · rw [sub_zero, mul_pow, ← pow_mul, mul_comm #S 2]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)) (sq_nonneg _)

/-- **General `ℓ₁` truncation bound for `Cslib.BitString.noiseOp (1 - γ)`**:
under the collision-probability bound `∑_x f(x)² ≤ B · 2⁻ⁿ`, the degree-`k` truncation
`BitString.lowDegreePart k (noiseOp (1 - γ) f)` incurs `ℓ₁` error at most
`√B · (1 - γ) ^ (k + 1)` ([BremnerMontanaroShepherd2017]). -/
theorem noiseOp_lowDegree_l1_le {n : ℕ} (f : BitString n → ℝ) {γ B : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcoll : ∑ x : BitString n, f x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n) (k : ℕ) :
    ∑ x : BitString n,
        |BitString.noiseOp (1 - γ) f x -
          BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x| ≤
      Real.sqrt B * (1 - γ) ^ (k + 1) := by
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hcoll) (by positivity)
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    rw [BitString.card, Nat.cast_pow, Nat.cast_ofNat]
  have hl2 : 𝔼 x : BitString n,
        |BitString.noiseOp (1 - γ) f x -
          BitString.lowDegreePart k (BitString.noiseOp (1 - γ) f) x| ^ 2 ≤
      B * ((1 - γ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ n) ^ 2 := by
    simp_rw [sq_abs]
    refine (noiseOp_lowDegree_l2_tail_le f hγ0 hγ1 k).trans ?_
    rw [Fintype.expect_eq_sum_div_card, hcard, div_eq_mul_inv, ← inv_pow]
    calc (1 - γ) ^ (2 * (k + 1)) * ((∑ x, f x ^ 2) * (2 : ℝ)⁻¹ ^ n)
        ≤ (1 - γ) ^ (2 * (k + 1)) * (B * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n) := by gcongr
      _ = B * ((1 - γ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ n) ^ 2 := by
          rw [mul_pow, mul_comm 2 (k + 1), pow_mul]
          ring
  have hexp := Real.expect_le_sqrt_of_expect_sq_le Finset.univ hl2
  rw [Real.sqrt_mul hB, Real.sqrt_sq (mul_nonneg (pow_nonneg (by linarith) _) (by positivity)),
    Fintype.expect_eq_sum_div_card, hcard, div_le_iff₀ (by positivity)] at hexp
  exact hexp.trans_eq (by simp [mul_assoc])

private theorem half_sqrt_mul_pow_le_eps_of_le_four {B γ ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB4 : B ≤ 4) (hε : 0 < ε)
    (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) ≤ ε := by
  have hB2 : Real.sqrt B / 2 ≤ 1 := by
    linarith [(Real.sqrt_le_iff (x := B)).mpr ⟨zero_le_two, by linarith⟩]
  have hlog : -γ * ((k + 1 : ℕ) : ℝ) ≤ Real.log ε := by
    have h1 := (div_le_iff₀ hγ0).mp hk
    rw [one_div, Real.log_inv] at h1
    push_cast
    nlinarith
  calc (Real.sqrt B / 2) * (1 - γ) ^ (k + 1)
      ≤ (Real.exp (-γ)) ^ (k + 1) :=
        (mul_le_mul_of_nonneg_right hB2 (pow_nonneg (by linarith) _)).trans <| by
          rw [one_mul]
          exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-γ)]) _
    _ = Real.exp (-γ * ((k + 1 : ℕ) : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
    _ ≤ ε := (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hε)

/-! ### Section 3: Genuine `PMF` low-degree ceilings via `Cslib.Probability.PMF.projectToPMF` -/

/-- The noisy readout output distribution of a circuit `C` at depolarizing rate `γ ∈ [0, 1]`,
packaged as a genuine `PMF (BitString n)` via `Cslib.Probability.PMF.ofRealWeights`. -/
noncomputable def noisyReadoutPMF {n : ℕ} (C : Circuit n) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF (BitString n) :=
  Cslib.Probability.PMF.ofRealWeights
    ⟨noisyReadoutProb_nonneg C hγ0 hγ1, sum_noisyReadoutProb C γ⟩

@[simp] theorem noisyReadoutPMF_apply_toReal {n : ℕ} (C : Circuit n) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : BitString n) :
    (noisyReadoutPMF C γ hγ0 hγ1 x).toReal = noisyReadoutProb C γ x :=
  Cslib.Probability.PMF.ofRealWeights_toReal _ x

/-- The full all-layer noisy circuit output distribution of a layered circuit `L` on unit state `ψ`
at depolarizing rate `γ ∈ [0, 1]`, packaged as a genuine `PMF (BitString n)` via
`Cslib.Probability.PMF.ofRealWeights`. -/
noncomputable def fullNoisyOutputPMF {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF (BitString n) :=
  Cslib.Probability.PMF.ofRealWeights
    ⟨fullNoisyOutputProb_nonneg L ψ hγ0 hγ1, sum_fullNoisyOutputProb L ψ hψ hγ0 hγ1⟩

@[simp] theorem fullNoisyOutputPMF_apply_toReal {n : ℕ} (L : List (List (PlacedGate n)))
    (ψ : Qubits n) (hψ : ‖ψ‖ = 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : BitString n) :
    (fullNoisyOutputPMF L ψ hψ γ hγ0 hγ1 x).toReal = fullNoisyOutputProb L ψ γ x :=
  Cslib.Probability.PMF.ofRealWeights_toReal _ x

private theorem dist_projectToPMF_lowDegreePart_le {n : ℕ} (P : PMF (BitString n))
    (f g : BitString n → ℝ) {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hg : g = BitString.noiseOp (1 - γ) f) (hP : ∀ x, (P x).toReal = g x)
    (hsum : ∑ x : BitString n, g x = 1)
    (hcoll : ∑ x : BitString n, f x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n) (k : ℕ) :
    dist P (Cslib.Probability.PMF.projectToPMF (BitString.lowDegreePart k g)) ≤
      (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) := by
  have hsum' : ∑ x : BitString n, BitString.lowDegreePart k g x = 1 := by
    have h0 : BitString.fourierCoeff (BitString.lowDegreePart k g) ∅ =
        BitString.fourierCoeff g ∅ := by
      simp only [BitString.fourierCoeff_lowDegreePart, Finset.card_empty, Nat.zero_le, ↓reduceIte]
    simp only [BitString.fourierCoeff_empty, Fintype.expect_eq_sum_div_card,
      BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h0
    exact ((div_left_inj₀ (by positivity)).mp h0).trans hsum
  have hproj := Cslib.Probability.PMF.dist_projectToPMF_le_half_of_sum_eq_one P _ hsum'
  simp_rw [hP] at hproj
  have hl1 := noiseOp_lowDegree_l1_le f hγ0 hγ1 hcoll k
  rw [← hg] at hl1
  linarith

/-- **Single-circuit `PMF` statistical-distance ceiling** ([BremnerMontanaroShepherd2017]):
under collision bound `∑_x idealOutputProb C x ^ 2 ≤ B · 2⁻ⁿ`, the simplex-projected
degree-`k` Fourier truncation (`BitString.lowDegreePart k`) is within statistical distance
`(√B / 2) · (1 - γ) ^ (k + 1)` of `noisyReadoutPMF C γ`. -/
theorem noisyIQP_lowDegree_pmf_dist_le {n : ℕ} (C : Circuit n) {γ B : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcoll : ∑ x : BitString n, idealOutputProb C x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n) (k : ℕ) :
    dist (noisyReadoutPMF C γ hγ0 hγ1)
      (Cslib.Probability.PMF.projectToPMF (BitString.lowDegreePart k (noisyReadoutProb C γ))) ≤
      (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) :=
  dist_projectToPMF_lowDegreePart_le _ _ _ hγ0 hγ1 (noisyReadoutProb_eq_noiseOp C γ)
    (noisyReadoutPMF_apply_toReal C γ hγ0 hγ1) (sum_noisyReadoutProb C γ) hcoll k

/-- **Single-circuit `PMF` `CloseTo` ceiling for noisy readout** ([BremnerMontanaroShepherd2017]):
under collision bound `B ≤ 4` and truncation degree `k ≥ ln(1 / ε) / γ`, the
simplex-projected degree-`k` Fourier truncation is `ε`-close (`Cslib.Probability.CloseTo`) to
`noisyReadoutPMF C γ`. -/
theorem noisyIQP_lowDegree_pmf_closeTo {n : ℕ} (C : Circuit n) {γ B ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB4 : B ≤ 4) (hε : 0 < ε)
    (hcoll : ∑ x : BitString n, idealOutputProb C x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n)
    (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    Cslib.Probability.CloseTo
      (noisyReadoutPMF C γ hγ0.le hγ1)
      (Cslib.Probability.PMF.projectToPMF (BitString.lowDegreePart k (noisyReadoutProb C γ)))
      (ENNReal.ofReal ε) :=
  Cslib.Probability.closeTo_of_dist_le_ofReal <|
    (noisyIQP_lowDegree_pmf_dist_le C hγ0.le hγ1 hcoll k).trans
      (half_sqrt_mul_pow_le_eps_of_le_four hγ0 hγ1 hB4 hε hk)

/-- **Ensemble-averaged `PMF` statistical-distance ceiling** ([BremnerMontanaroShepherd2017]):
for any finite circuit family `{C ω}_{ω ∈ Ω}` with average collision probability
`𝔼_ω ∑_x p_ω(x)² ≤ B · 2⁻ⁿ`, Jensen's inequality (`Fintype.expect_sqrt_le_sqrt_expect`) bounds the
average statistical distance to the degree-`k` simplex-projected Fourier truncation by
`(√B / 2) · (1 - γ) ^ (k + 1)`. -/
theorem noisyIQP_ensemble_lowDegree_pmf_dist_le {Ω : Type*} [Fintype Ω] {n : ℕ}
    (C : Ω → Circuit n) {γ B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hcoll : 𝔼 ω : Ω, ∑ x : BitString n, idealOutputProb (C ω) x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n)
    (k : ℕ) :
    𝔼 ω : Ω, dist (noisyReadoutPMF (C ω) γ hγ0 hγ1)
      (Cslib.Probability.PMF.projectToPMF
        (BitString.lowDegreePart k (noisyReadoutProb (C ω) γ))) ≤
      (Real.sqrt B / 2) * (1 - γ) ^ (k + 1) := by
  let Bω : Ω → ℝ := fun ω => (2 : ℝ) ^ n * ∑ x : BitString n, idealOutputProb (C ω) x ^ 2
  refine (Finset.expect_le_expect fun ω _ =>
    noisyIQP_lowDegree_pmf_dist_le (C ω) hγ0 hγ1 (B := Bω ω) (by simp [Bω, mul_right_comm]) k).trans
    ?_
  simp only [← Finset.expect_div, ← Finset.expect_mul]
  gcongr
  refine (Fintype.expect_sqrt_le_sqrt_expect Bω fun _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    (Real.sqrt_le_sqrt ?_)
  rw [← Finset.mul_expect]
  exact (mul_le_mul_of_nonneg_left hcoll (by positivity)).trans_eq (by simp [mul_left_comm])

/-- **Ensemble-averaged `PMF` ceiling in the anti-concentrated regime (`B ≤ 4`)**
([BremnerMontanaroShepherd2017]): degree `k ≥ ln(1 / ε) / γ` achieves expected
statistical distance at most `ε`. -/
theorem noisyIQP_ensemble_lowDegree_pmf_dist_le_eps {Ω : Type*} [Fintype Ω] {n : ℕ}
    (C : Ω → Circuit n) {γ B ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB4 : B ≤ 4) (hε : 0 < ε)
    (hcoll : 𝔼 ω : Ω, ∑ x : BitString n, idealOutputProb (C ω) x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n)
    (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    𝔼 ω : Ω, dist (noisyReadoutPMF (C ω) γ hγ0.le hγ1)
      (Cslib.Probability.PMF.projectToPMF
        (BitString.lowDegreePart k (noisyReadoutProb (C ω) γ))) ≤ ε :=
  (noisyIQP_ensemble_lowDegree_pmf_dist_le C hγ0.le hγ1 hcoll k).trans
    (half_sqrt_mul_pow_le_eps_of_le_four hγ0 hγ1 hB4 hε hk)

/-- **Full all-layer `NoisyCircuit` `PMF` `CloseTo` ceiling** ([BremnerMontanaroShepherd2017]):
for a layered circuit `L` on unit state `ψ` whose pre-readout `noisyCircuitBodyDensity`
satisfies collision bound `B ≤ 4`, degree `k ≥ ln(1 / ε) / γ` yields an `ε`-close simplex-projected
Fourier approximation to `fullNoisyOutputPMF L ψ hψ γ`. -/
theorem noisyCircuit_lowDegree_pmf_closeTo {n : ℕ} (L : List (List (PlacedGate n))) (ψ : Qubits n)
    (hψ : ‖ψ‖ = 1) {γ B ε : ℝ} {k : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hB4 : B ≤ 4) (hε : 0 < ε)
    (hcoll : ∑ x : BitString n,
      diagProb (noisyCircuitBodyDensity L (pureState ψ) (3 * γ / 4)) x ^ 2 ≤ B * (2 : ℝ)⁻¹ ^ n)
    (hk : Real.log (1 / ε) / γ ≤ (k : ℝ)) :
    Cslib.Probability.CloseTo
      (fullNoisyOutputPMF L ψ hψ γ hγ0.le hγ1)
      (Cslib.Probability.PMF.projectToPMF (BitString.lowDegreePart k (fullNoisyOutputProb L ψ γ)))
      (ENNReal.ofReal ε) :=
  Cslib.Probability.closeTo_of_dist_le_ofReal <|
    (dist_projectToPMF_lowDegreePart_le _ _ _ hγ0.le hγ1 (fullNoisyOutputProb_eq_noiseOp L ψ γ)
      (fullNoisyOutputPMF_apply_toReal L ψ hψ γ hγ0.le hγ1)
      (sum_fullNoisyOutputProb L ψ hψ hγ0.le hγ1) hcoll k).trans
      (half_sqrt_mul_pow_le_eps_of_le_four hγ0 hγ1 hB4 hε hk)

end Cslib.Quantum.IQP
