/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.QuantumRaz
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import CslibFrontier.Probability.Minimax.Fano
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise

/-!
# Nayak's bound for quantum random access codes

This module formalizes **Nayak's theorem** and **Nayak's bound for quantum random access codes**
from [Watrous][Watrous2018], Chapter 5, Section 5.3.3 (*Encoding classical information into
quantum states*, printed pp. 294-306 / PDF pp. 302-314; QRAC model printed pp. 301-302),
Theorem 5.53 (printed pp. 303-304, eqs. (5.290)-(5.299)) and Corollary 5.55 (printed pp. 305-306,
eqs. (5.306)-(5.312)).

* **Theorem 5.53 (`Cslib.Quantum.sum_mutualInfo_measureDensity_le_holevoInformation`,
  `Cslib.Quantum.sum_mutualInfo_measureDensity_le_logb_card`):** given finite coordinate alphabets
  `X i`, an independent product prior `pi q`, a density-matrix ensemble `ρ : (∀ i, X i) →
  Matrix ι ι ℂ`, and a decoding POVM `M i : POVM (Y i) ι` for each coordinate `i : Fin n`,
  the sum of the coordinatewise classical mutual informations `I(X_i; Z_i)` satisfies
  `∑ i, I(X_i; Z_i) ≤ χ(pi q, ρ) ≤ log₂ |ι|` (combining Holevo's theorem
  `Cslib.Quantum.mutualInfo_measureDensity_le_holevoInformation` with Quantum Raz's lemma
  `Cslib.Quantum.sum_mutualInformation_classicalQuantumMarginal_le_relativeEntropy`). Callers
  needing the average-state von Neumann entropy bound obtain `χ(pi q, ρ) ≤ S(ρ̄)` in one step
  from `Cslib.Quantum.holevoInformation_le_vonNeumannEntropy`.
* **Corollary 5.55 (`Cslib.Quantum.nayak_bound`, `Cslib.Quantum.nayak_qubits_bound`,
  `Cslib.Quantum.nayak_exact_qubits_bound`):** specializing Theorem 5.53 to a binary
  `Cslib.Quantum.QuantumRandomAccessCode` under the uniform prior and applying Fano's inequality
  (`Cslib.Probability.PMF.fano_binEntropy_testing_bound`), if every coordinate `i : Fin n` is
  recovered on average over uniformly random `x : Fin n → Bool` with probability at least
  `p ≥ 1 / 2`, then `n · (1 - h₂(p)) ≤ log₂ |ι|`, where
  `h₂(p) = Real.binEntropy p / Real.log 2` is binary Shannon entropy in bits. An `m`-qubit
  encoding (`|ι| ≤ 2 ^ m`) satisfies `n · (1 - h₂(p)) ≤ m`, and exact recovery (`p = 1`)
  forces `n ≤ m`.

The Corollary 5.55 bounds are stated under the per-coordinate uniform-average success hypothesis
`∀ i, p ≤ C.avgCoordSuccessProb i`, which is strictly weaker than worst-case recovery
`∀ x i, p ≤ C.coordSuccessProb x i` (bridged by
`Cslib.Quantum.QuantumRandomAccessCode.le_avgCoordSuccessProb`).

## Main definitions

* `Cslib.Quantum.QuantumRandomAccessCode`: an `n`-bit encoding into `ℂ^ι` with per-coordinate
  binary decoding POVMs.
* `Cslib.Quantum.QuantumRandomAccessCode.coordSuccessProb`,
  `Cslib.Quantum.QuantumRandomAccessCode.avgCoordSuccessProb`: coordinatewise recovery
  probabilities.

## Main results

* `Cslib.Quantum.sum_mutualInfo_measureDensity_le_holevoInformation`: **Nayak's theorem**
  ([Watrous][Watrous2018], Section 5.3.3, Theorem 5.53), `∑ i, I(X_i; Z_i) ≤ χ(pi q, ρ)`.
* `Cslib.Quantum.sum_mutualInfo_measureDensity_le_logb_card`: **Nayak's theorem** (dimension
  form, [Watrous][Watrous2018], Section 5.3.3, Theorem 5.53), `∑ i, I(X_i; Z_i) ≤ log₂ |ι|`.
* `Cslib.Quantum.nayak_bound`: **Nayak's bound** ([Watrous][Watrous2018], Section 5.3.3,
  Corollary 5.55), `n · (1 - h₂(p)) ≤ log₂ |ι|`.
* `Cslib.Quantum.nayak_qubits_bound`: **Nayak's `m`-qubit bound** ([Watrous][Watrous2018],
  Section 5.3.3, Corollary 5.55), `n · (1 - h₂(p)) ≤ m` whenever `|ι| ≤ 2 ^ m`.
* `Cslib.Quantum.nayak_exact_qubits_bound`: exact recovery (`p = 1`) into `m` qubits forces
  `n ≤ m` ([Watrous][Watrous2018], Section 5.3.3, Corollary 5.55).

## References

* [J. Watrous, *The Theory of Quantum Information*][Watrous2018], Chapter 5, Section 5.3.3
  (printed pp. 294-306 / PDF pp. 302-314; QRAC model printed pp. 301-302), Theorem 5.53 (printed
  pp. 303-304, eqs. (5.290)-(5.299); dimension form using eq. (5.277) on printed p. 300), and
  Corollary 5.55 (printed pp. 305-306, eqs. (5.306)-(5.312)).
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped ComplexOrder
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply pi pi_map_eval
  pi_uniformOfFintype mutualInfo mutualInfo_map_swap fano_binEntropy_testing_bound
  toOuterMeasure_toReal_compl map_apply_eq_of_unique map_apply_eq_zero_of_forall_ne)

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem bind_measureDensity_eval_eq_marginal {X : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {Y : Type*} [Fintype Y]
    (q : ∀ i, PMF (X i)) {ρ : (∀ i, X i) → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : POVM Y ι) (i : Fin n) :
    ((pi q).bind fun x => (M.measureDensity (ρ x) (hρ x)).map (x i, ·)) =
      (q i).bind fun a =>
        (M.measureDensity (quantumMarginalGivenMap (pi q) ρ (fun x => x i) a)
          (isDensityMatrix_quantumMarginalGivenMap (pi q) hρ (fun x => x i) a)).map (a, ·) := by
  classical
  ext ⟨a, y⟩
  let σ := quantumMarginalGivenMap (pi q) ρ (fun x => x i)
  have hσ (b : X i) : IsDensityMatrix (σ b) :=
    isDensityMatrix_quantumMarginalGivenMap (pi q) hρ (fun x => x i) b
  rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
  have hterm (b : X i) :
      ((M.measureDensity (σ b) (hσ b)).map (b, ·)) (a, y) =
        if b = a then ENNReal.ofReal (M.densityProb (σ a) y) else 0 := by
    split_ifs with hba
    · subst hba
      rw [map_apply_eq_of_unique _ rfl fun _ _ h => (Prod.mk.inj h).2, POVM.measureDensity_apply]
    · exact map_apply_eq_zero_of_forall_ne _ fun _ _ h => hba (Prod.mk.inj h).1
  have hsum_rhs :
      (∑ b : X i, (q i) b *
          ((M.measureDensity (quantumMarginalGivenMap (pi q) ρ (fun x => x i) b)
            (isDensityMatrix_quantumMarginalGivenMap (pi q) hρ (fun x => x i) b)).map
            (b, ·)) (a, y)) =
        (q i) a * ENNReal.ofReal (M.densityProb (σ a) y) := by
    rw [Finset.sum_congr rfl fun b _ => congrArg ((q i) b * ·) (hterm b),
      Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp only [↓reduceIte]
  rw [hsum_rhs]
  have hlhs :
      (∑ x : ∀ j, X j, (pi q) x * ((M.measureDensity (ρ x) (hρ x)).map (x i, ·)) (a, y)) =
        ENNReal.ofReal (∑ x ∈ Finset.univ.filter (fun x : ∀ j, X j => x i = a),
          ((pi q) x).toReal * M.densityProb (ρ x) y) := by
    have hxterm (x : ∀ j, X j) :
        (pi q) x * ((M.measureDensity (ρ x) (hρ x)).map (x i, ·)) (a, y) =
          if x i = a then ENNReal.ofReal (((pi q) x).toReal * M.densityProb (ρ x) y) else 0 := by
      split_ifs with hxi
      · rw [hxi, map_apply_eq_of_unique _ rfl fun _ _ h => (Prod.mk.inj h).2,
          POVM.measureDensity_apply, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ((pi q).apply_ne_top x)]
      · rw [map_apply_eq_zero_of_forall_ne _ fun _ _ h => hxi (Prod.mk.inj h).1, mul_zero]
    simp_rw [hxterm, ← Finset.sum_filter]
    exact (ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (M.densityProb_nonneg (hρ x).posSemidef y)).symm
  have hsum :
      (∑ x ∈ Finset.univ.filter (fun x : ∀ j, X j => x i = a),
        ((pi q) x).toReal * M.densityProb (ρ x) y) =
      ((pi q).map (fun x => x i) a).toReal * M.densityProb (σ a) y := by
    simp_rw [← M.densityProb_smul]
    rw [← POVM.densityProb_sum, ← smul_quantumMarginalGivenMap (pi q) ρ (fun x => x i) a,
      POVM.densityProb_smul]
  rw [hlhs, hsum, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    pi_map_eval, ENNReal.ofReal_toReal ((q i).apply_ne_top a)]

private theorem sum_holevoInformation_coordMarginal_le {X : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (q : ∀ i, PMF (X i)) {ρ : (∀ i, X i) → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    (∑ i : Fin n,
        holevoInformation (q i) (quantumMarginalGivenMap (pi q) ρ (fun x => x i))) ≤
      holevoInformation (pi q) ρ := by
  let σAvg := partialTraceRight (classicalQuantumState (pi q) ρ)
  have hσAvg : IsDensityMatrix σAvg :=
    (isDensityMatrix_classicalQuantumState (pi q) hρ).partialTraceRight
  have hraz := sum_mutualInformation_classicalQuantumMarginal_le_relativeEntropy
    X (pi q) hρ q hσAvg
  have hlhs :
      (∑ i : Fin n, mutualInformation (classicalQuantumMarginal (pi q) ρ (fun x => x i))) =
        ((Real.log 2 * ∑ i : Fin n,
          holevoInformation (q i) (quantumMarginalGivenMap (pi q) ρ (fun x => x i)) : ℝ) :
          WithTop ℝ) := by
    rw [Finset.mul_sum, WithTop.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hσi : ∀ a, IsDensityMatrix (quantumMarginalGivenMap (pi q) ρ (fun x => x i) a) :=
      isDensityMatrix_quantumMarginalGivenMap (pi q) hρ (fun x => x i)
    rw [classicalQuantumMarginal_eq_state (pi q) ρ (fun x => x i),
      pi_map_eval, mutualInformation_classicalQuantumState_eq_holevoInformation _ hσi]
  have hrhs :
      relativeEntropy (classicalQuantumState (pi q) ρ)
          (classicalQuantumState (pi q) (fun _ => σAvg)) =
        ((Real.log 2 * holevoInformation (pi q) ρ : ℝ) : WithTop ℝ) := by
    let : MeasurableSpace (∀ i, X i) := ⊤
    let : MeasurableSingletonClass (∀ i, X i) := ⟨fun _ => trivial⟩
    rw [relativeEntropy_classicalQuantumState (pi q) (pi q) hρ (fun _ => hσAvg),
      InformationTheory.klDiv_self, ite_eq_right (fun h => absurd h ENNReal.zero_ne_top),
      ENNReal.toReal_zero, WithTop.coe_zero, zero_add,
      ← mutualInformation_classicalQuantumState (pi q) hρ,
      mutualInformation_classicalQuantumState_eq_holevoInformation (pi q) hρ]
  rw [hlhs, hrhs, WithTop.coe_le_coe] at hraz
  exact le_of_mul_le_mul_left hraz (Real.log_pos one_lt_two)

/-- **Nayak's theorem (Holevo information form)** ([Watrous][Watrous2018], Chapter 5,
Section 5.3.3, Theorem 5.53, printed pp. 303–304, eqs. (5.290)–(5.299)): if `n` independent
classical symbols are drawn from a product distribution `pi q`, encoded into a density-matrix
ensemble `ρ`, and coordinate `i : Fin n` is decoded by a POVM `M i`, then the sum of the
coordinatewise mutual informations between `x i` and the measurement outcome is at most
`holevoInformation (pi q) ρ`. -/
theorem sum_mutualInfo_measureDensity_le_holevoInformation {X Y : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (q : ∀ i, PMF (X i)) {ρ : (∀ i, X i) → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : ∀ i, POVM (Y i) ι) :
    (∑ i : Fin n,
        mutualInfo ((pi q).bind fun x => ((M i).measureDensity (ρ x) (hρ x)).map (x i, ·))) ≤
      holevoInformation (pi q) ρ := by
  classical
  calc (∑ i : Fin n,
          mutualInfo ((pi q).bind fun x => ((M i).measureDensity (ρ x) (hρ x)).map (x i, ·)))
      = ∑ i : Fin n,
          mutualInfo ((q i).bind fun a =>
            ((M i).measureDensity (quantumMarginalGivenMap (pi q) ρ (fun x => x i) a)
              (isDensityMatrix_quantumMarginalGivenMap (pi q) hρ (fun x => x i) a)).map
              (a, ·)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [bind_measureDensity_eval_eq_marginal q hρ (M i) i]
    _ ≤ ∑ i : Fin n,
          holevoInformation (q i) (quantumMarginalGivenMap (pi q) ρ (fun x => x i)) :=
        Finset.sum_le_sum fun i _ => mutualInfo_measureDensity_le_holevoInformation (q i)
          (isDensityMatrix_quantumMarginalGivenMap (pi q) hρ (fun x => x i)) (M i)
    _ ≤ holevoInformation (pi q) ρ :=
        sum_holevoInformation_coordMarginal_le q hρ

/-- **Nayak's theorem (dimension form)** ([Watrous][Watrous2018], Chapter 5, Section 5.3.3,
Theorem 5.53, printed pp. 303–304, eqs. (5.290)–(5.299), with Holevo dimension bound eq. (5.277)):
under an independent product prior `pi q` and per-coordinate decoding POVMs `M i` on `ℂ^ι`, the sum
of the coordinatewise mutual informations is at most `log₂ |ι|`. -/
theorem sum_mutualInfo_measureDensity_le_logb_card {X Y : Fin n → Type*}
    [∀ i, Finite (X i)] [∀ i, Fintype (Y i)]
    (q : ∀ i, PMF (X i)) {ρ : (∀ i, X i) → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : ∀ i, POVM (Y i) ι) :
    (∑ i : Fin n,
        mutualInfo ((pi q).bind fun x => ((M i).measureDensity (ρ x) (hρ x)).map (x i, ·))) ≤
      Real.logb 2 (Fintype.card ι) := by
  let _ (i : Fin n) : Fintype (X i) := Fintype.ofFinite (X i)
  convert (sum_mutualInfo_measureDensity_le_holevoInformation q hρ M).trans
    (holevoInformation_le_logb_card (pi q) hρ)

/-- A **quantum random access code** encoding `n` classical bits into a finite-dimensional
quantum register `ℂ^ι`, equipped with a binary-outcome decoding POVM for each bit index. -/
structure QuantumRandomAccessCode (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The encoded quantum state for each `n`-bit string `x : Fin n → Bool`. -/
  encode : (Fin n → Bool) → Matrix ι ι ℂ
  /-- Every encoded state is a density matrix. -/
  isDensityMatrix : ∀ x, IsDensityMatrix (encode x)
  /-- The binary-outcome decoding POVM for coordinate `i : Fin n`. -/
  decode : Fin n → POVM Bool ι

namespace QuantumRandomAccessCode

/-- Probability that measuring `C.encode x` with `C.decode i` recovers the bit `x i`. -/
@[expose] noncomputable def coordSuccessProb (C : QuantumRandomAccessCode n ι)
    (x : Fin n → Bool) (i : Fin n) : ℝ :=
  (C.decode i).densityProb (C.encode x) (x i)

/-- Average probability over uniformly random `x : Fin n → Bool` of recovering bit `i`. -/
@[expose] noncomputable def avgCoordSuccessProb (C : QuantumRandomAccessCode n ι)
    (i : Fin n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, C.coordSuccessProb x i

theorem coordSuccessProb_nonneg (C : QuantumRandomAccessCode n ι)
    (x : Fin n → Bool) (i : Fin n) : 0 ≤ C.coordSuccessProb x i :=
  (C.decode i).densityProb_nonneg (C.isDensityMatrix x).posSemidef (x i)

theorem coordSuccessProb_le_one (C : QuantumRandomAccessCode n ι)
    (x : Fin n → Bool) (i : Fin n) : C.coordSuccessProb x i ≤ 1 := by
  have hsum : ∑ b : Bool, (C.decode i).densityProb (C.encode x) b = 1 := by
    rw [(C.decode i).sum_densityProb (C.encode x), (C.isDensityMatrix x).trace_eq_one,
      Complex.one_re]
  exact hsum ▸ Finset.single_le_sum
    (fun b _ => (C.decode i).densityProb_nonneg (C.isDensityMatrix x).posSemidef b)
    (Finset.mem_univ (x i))

theorem avgCoordSuccessProb_nonneg (C : QuantumRandomAccessCode n ι) (i : Fin n) :
    0 ≤ C.avgCoordSuccessProb i :=
  mul_nonneg (pow_nonneg (by norm_num) n)
    (Finset.sum_nonneg fun x _ => C.coordSuccessProb_nonneg x i)

theorem avgCoordSuccessProb_le_one (C : QuantumRandomAccessCode n ι) (i : Fin n) :
    C.avgCoordSuccessProb i ≤ 1 := by
  calc C.avgCoordSuccessProb i
      ≤ (2 : ℝ)⁻¹ ^ n * ∑ _x : Fin n → Bool, (1 : ℝ) := by
        unfold avgCoordSuccessProb
        gcongr with x
        exact C.coordSuccessProb_le_one x i
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        rw [inv_pow, inv_mul_cancel₀ (by positivity)]

/-- Worst-case recovery at coordinate `i` implies uniform-average recovery at coordinate `i`. -/
theorem le_avgCoordSuccessProb (C : QuantumRandomAccessCode n ι) (i : Fin n) {p : ℝ}
    (hp : ∀ x, p ≤ C.coordSuccessProb x i) : p ≤ C.avgCoordSuccessProb i := by
  calc p = (2 : ℝ)⁻¹ ^ n * ∑ _x : Fin n → Bool, p := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    _ ≤ C.avgCoordSuccessProb i := by
        unfold avgCoordSuccessProb
        gcongr with x
        exact hp x

end QuantumRandomAccessCode

private theorem uniformOfFintype_fun_bool_toReal (n : ℕ) (x : Fin n → Bool) :
    (uniformOfFintype (Fin n → Bool) x).toReal = (2 : ℝ)⁻¹ ^ n := by
  simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat,
    inv_pow]

private theorem map_eval_uniformOfFintype_bool (n : ℕ) (i : Fin n) :
    (uniformOfFintype (Fin n → Bool)).map (fun x => x i) = uniformOfFintype Bool := by
  rw [← pi_uniformOfFintype (α := fun _ : Fin n => Bool)]
  exact pi_map_eval _ i

private theorem densityProb_quantumMarginalGivenMap_coord (C : QuantumRandomAccessCode n ι)
    (i : Fin n) :
    (2 : ℝ)⁻¹ * ∑ b : Bool,
        (C.decode i).densityProb
          (quantumMarginalGivenMap (uniformOfFintype (Fin n → Bool)) C.encode
            (fun x => x i) b) b =
      C.avgCoordSuccessProb i := by
  let U := uniformOfFintype (Fin n → Bool)
  let σ := quantumMarginalGivenMap U C.encode (fun x => x i)
  have hmarg (b : Bool) : ((U.map (fun x => x i)) b).toReal = (2 : ℝ)⁻¹ := by
    rw [map_eval_uniformOfFintype_bool, uniformOfFintype_apply, Fintype.card_bool,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_ofNat]
  have hterm (b : Bool) :
      (2 : ℝ)⁻¹ * (C.decode i).densityProb (σ b) b =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = b),
          (2 : ℝ)⁻¹ ^ n * C.coordSuccessProb x i := by
    conv_lhs => rw [← hmarg b]
    rw [← POVM.densityProb_smul, smul_quantumMarginalGivenMap U C.encode (fun x => x i) b,
      POVM.densityProb_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxi : x i = b := (Finset.mem_filter.mp hx).2
    rw [POVM.densityProb_smul, uniformOfFintype_fun_bool_toReal,
      QuantumRandomAccessCode.coordSuccessProb, hxi]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ => hterm b, Fintype.sum_bool]
  have hfalse : Finset.univ.filter (fun x : Fin n → Bool => x i = false) =
      Finset.univ.filter (fun x : Fin n → Bool => ¬ x i = true) := by
    ext x; cases x i <;> simp
  rw [hfalse, Finset.sum_filter_add_sum_filter_not,
    QuantumRandomAccessCode.avgCoordSuccessProb, Finset.mul_sum]

private theorem mutualInfo_coord_ge_one_sub_binEntropy (C : QuantumRandomAccessCode n ι)
    (i : Fin n) {p : ℝ} (hp12 : 1 / 2 ≤ p) (hp_le : p ≤ C.avgCoordSuccessProb i) :
    1 - Real.binEntropy p / Real.log 2 ≤
      mutualInfo ((pi (fun _ : Fin n => uniformOfFintype Bool)).bind fun x =>
        ((C.decode i).measureDensity (C.encode x) (C.isDensityMatrix x)).map (x i, ·)) := by
  let U := uniformOfFintype (Fin n → Bool)
  let UBool := uniformOfFintype Bool
  let σ := quantumMarginalGivenMap U C.encode (fun x => x i)
  have hσ (b : Bool) : IsDensityMatrix (σ b) :=
    isDensityMatrix_quantumMarginalGivenMap U C.isDensityMatrix (fun x => x i) b
  let P (b : Bool) : PMF Bool := (C.decode i).measureDensity (σ b) (hσ b)
  have hfano := fano_binEntropy_testing_bound P id
  dsimp only at hfano
  simp only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
    id_eq] at hfano
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.logb_one, mul_zero, add_zero] at hfano
  have hswap :
      mutualInfo (UBool.bind fun b => (P b).map (·, b)) =
        mutualInfo (UBool.bind fun b => (P b).map (b, ·)) := by
    have hmap :
        (UBool.bind fun b => (P b).map (·, b)).map Prod.swap =
          UBool.bind fun b => (P b).map (b, ·) := by
      simp only [PMF.map_bind, PMF.map_comp]
      rfl
    rw [← hmap, mutualInfo_map_swap]
  have hbind_eq :
      ((pi fun _ : Fin n => UBool).bind fun x =>
          ((C.decode i).measureDensity (C.encode x) (C.isDensityMatrix x)).map (x i, ·)) =
        UBool.bind fun b => (P b).map (b, ·) := by
    rw [bind_measureDensity_eval_eq_marginal (fun _ : Fin n => UBool) C.isDensityMatrix
      (C.decode i) i]
    refine congrArg (PMF.bind UBool) (funext fun b => congrArg (PMF.map (b, ·)) ?_)
    ext y
    simp only [POVM.measureDensity_apply, P, σ, U, UBool, pi_uniformOfFintype]
  let Pe : ℝ := (2 : ℝ)⁻¹ * ∑ b : Bool, ((P b).toOuterMeasure {y : Bool | y ≠ b}).toReal
  have hPe_eq : Pe = 1 - C.avgCoordSuccessProb i := by
    have hcomp (b : Bool) :
        ((P b).toOuterMeasure {y : Bool | y ≠ b}).toReal =
          1 - (C.decode i).densityProb (σ b) b := by
      rw [show ({y : Bool | y ≠ b} : Set Bool) = {b}ᶜ from rfl, toOuterMeasure_toReal_compl,
        PMF.toOuterMeasure_apply_singleton, POVM.measureDensity_apply,
        ENNReal.toReal_ofReal ((C.decode i).densityProb_nonneg (hσ b).posSemidef b)]
    simp only [Pe, hcomp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, mul_one, mul_sub]
    rw [densityProb_quantumMarginalGivenMap_coord C i]
    ring
  have hp1 : p ≤ 1 := hp_le.trans (C.avgCoordSuccessProb_le_one i)
  have hPe0 : 0 ≤ Pe := by
    rw [hPe_eq]
    linarith [C.avgCoordSuccessProb_le_one i]
  have hPe_le : Pe ≤ 1 - p := by
    rw [hPe_eq]
    linarith
  have hmono : Real.binEntropy Pe ≤ Real.binEntropy (1 - p) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hPe0, by linarith⟩ ⟨by linarith, by linarith⟩ hPe_le
  have hsymm : Real.binEntropy (1 - p) = Real.binEntropy p := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel, add_comm]
  have hdiv : Real.binEntropy Pe / Real.log 2 ≤ Real.binEntropy p / Real.log 2 := by
    rw [← hsymm]
    exact div_le_div_of_nonneg_right hmono (Real.log_pos one_lt_two).le
  change 1 - mutualInfo (UBool.bind fun b => (P b).map (·, b)) ≤
      Real.binEntropy Pe / Real.log 2 at hfano
  rw [hbind_eq]
  linarith [hfano, hswap, hdiv]

/-- **Nayak's bound** ([Watrous][Watrous2018], Chapter 5, Section 5.3.3, Corollary 5.55,
printed pp. 305–306, eqs. (5.306)–(5.312)): any quantum random access code encoding `n` bits into
a quantum register `ℂ^ι` with uniform-average per-coordinate recovery probability at least
`p ≥ 1 / 2` satisfies `n · (1 - h₂(p)) ≤ log₂ |ι|`, where
`h₂(p) = Real.binEntropy p / Real.log 2`. Derived from
`Cslib.Quantum.sum_mutualInfo_measureDensity_le_logb_card` (Theorem 5.53) and Fano's
inequality. -/
theorem nayak_bound (C : QuantumRandomAccessCode n ι) {p : ℝ} (hp12 : 1 / 2 ≤ p)
    (hp : ∀ i : Fin n, p ≤ C.avgCoordSuccessProb i) :
    (n : ℝ) * (1 - Real.binEntropy p / Real.log 2) ≤ Real.logb 2 (Fintype.card ι) := by
  calc (n : ℝ) * (1 - Real.binEntropy p / Real.log 2)
      = ∑ _i : Fin n, (1 - Real.binEntropy p / Real.log 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin n,
          mutualInfo ((pi (fun _ : Fin n => uniformOfFintype Bool)).bind fun x =>
            ((C.decode i).measureDensity (C.encode x) (C.isDensityMatrix x)).map (x i, ·)) :=
        Finset.sum_le_sum fun i _ => mutualInfo_coord_ge_one_sub_binEntropy C i hp12 (hp i)
    _ ≤ Real.logb 2 (Fintype.card ι) :=
        sum_mutualInfo_measureDensity_le_logb_card (fun _ : Fin n => uniformOfFintype Bool)
          C.isDensityMatrix C.decode

/-- **Nayak's bound for `m` qubits** ([Watrous][Watrous2018], Chapter 5, Section 5.3.3,
Corollary 5.55, printed pp. 305–306, eqs. (5.306)–(5.312)): any quantum random access code encoding
`n` bits into an `m`-qubit register (`|ι| ≤ 2 ^ m`) with uniform-average per-coordinate recovery
probability at least `p ≥ 1 / 2` satisfies `n · (1 - h₂(p)) ≤ m`. -/
theorem nayak_qubits_bound (C : QuantumRandomAccessCode n ι) {m : ℕ}
    (hdim : Fintype.card ι ≤ 2 ^ m) {p : ℝ} (hp12 : 1 / 2 ≤ p)
    (hp : ∀ i : Fin n, p ≤ C.avgCoordSuccessProb i) :
    (n : ℝ) * (1 - Real.binEntropy p / Real.log 2) ≤ m := by
  have : Nonempty ι := nonempty_of_isDensityMatrix (C.isDensityMatrix fun _ => false)
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.logb 2 (Fintype.card ι) ≤ m := by
    calc Real.logb 2 (Fintype.card ι)
        ≤ Real.logb 2 ((2 : ℝ) ^ m) :=
          Real.logb_le_logb_of_le one_lt_two hpos (by exact_mod_cast hdim)
      _ = m := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  exact (nayak_bound C hp12 hp).trans hlog

/-- **Exact quantum random access codes cannot compress** ([Watrous][Watrous2018], Chapter 5,
Section 5.3.3, Corollary 5.55, printed pp. 305–306, eqs. (5.306)–(5.312)): if an `n`-bit quantum
random access code into `m` qubits (`|ι| ≤ 2 ^ m`) recovers every coordinate with probability `1`
on average, then `n ≤ m`. -/
theorem nayak_exact_qubits_bound (C : QuantumRandomAccessCode n ι) {m : ℕ}
    (hdim : Fintype.card ι ≤ 2 ^ m) (hp : ∀ i : Fin n, 1 ≤ C.avgCoordSuccessProb i) :
    n ≤ m := by
  have h := nayak_qubits_bound C hdim (by norm_num : (1 : ℝ) / 2 ≤ 1) hp
  rw [Real.binEntropy_one, zero_div, sub_zero, mul_one] at h
  exact_mod_cast h

end Cslib.Quantum
