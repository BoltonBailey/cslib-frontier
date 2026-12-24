/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM.Optimization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Conditional Min-Entropy, Guessing Probability, and Smoothing

This module formalizes **quantum conditional min-entropy** `H_min(X | E)_ρ`, its operational
equivalence with optimal POVM guessing probability, its data-processing inequality under CPTP
Kraus channels, its chain rule under classical side information and leakage, and **ε-smooth
conditional min-entropy** `H_min^ε(X | E)_ρ` over finite-dimensional classical–quantum states
`Cslib.Quantum.classicalQuantumState p ρ`.

Following Renner's operator-inequality formulation (Renner 2005, *Security of Quantum Key
Distribution*, PhD thesis, ETH Zurich, `arXiv:quant-ph/0512258v2`, Section 3.1.1, Definitions
3.1.1–3.1.2, printed pp. 35–36 / PDF pp. 37–38), `condMinEntropy p ρ` is defined
as `-log₂ (minEntropyFactor p ρ)`, where `minEntropyFactor p ρ` is the infimum of all `c > 0`
admitting a density matrix `σ` on `E` such that `ρ_{XE} ≤ c • (σ ⊗ 1_X)` (equivalently
`(p x).toReal • ρ x ≤ c • σ` for every `x : X`).

## Main definitions

* `Cslib.Crypto.Quantum.Information.condMinEntropy`: Renner's operator-inequality quantum
  conditional min-entropy `H_min(X | E)_ρ` in bits.
* `Cslib.Crypto.Quantum.Information.guessingProbOf`,
  `Cslib.Crypto.Quantum.Information.guessingProb`: guessing probability of a POVM and optimal
  guessing probability `p_guess(X | E)_ρ`.
* `Cslib.Crypto.Quantum.Information.leakState`,
  `Cslib.Crypto.Quantum.Information.classicalSideInfoState`: augmenting a classical–quantum state
  with deterministic classical leakage or correlated classical side information.
* `Cslib.Crypto.Quantum.Information.smoothMinEntropy`: ε-smooth quantum conditional min-entropy
  `H_min^ε(X | E)_ρ` over normalized classical–quantum states within trace distance `ε`.

## Main results

* `Cslib.Crypto.Quantum.Information.exists_witness_condMinEntropy`,
  `Cslib.Crypto.Quantum.Information.le_condMinEntropy_iff`,
  `Cslib.Crypto.Quantum.Information.le_condMinEntropy_iff_kronecker`: attainment of the optimal
  witness density matrix via POVM strong duality and exact characterization of min-entropy lower
  bounds.
* `Cslib.Crypto.Quantum.Information.guessingProb_eq_rpow_neg_condMinEntropy`,
  `Cslib.Crypto.Quantum.Information.condMinEntropy_eq_neg_logb_guessingProb`,
  `Cslib.Crypto.Quantum.Information.condMinEntropy_ket`: full strong duality
  `p_guess(X | E)_ρ = 2^{-H_min(X | E)_ρ}` (König, Renner, and Schaffner 2009, *The Operational
  Meaning of Min- and Max-Entropy*, IEEE Trans. Inf. Theory 55(9), verified in `arXiv:0807.1338v2`,
  Section I.C.1, Eqs. (17)–(18), printed/PDF p. 5, and Section III.A, Lemma 4 and Theorem 1,
  printed/PDF pp. 8–9), proved via
  `Cslib.Quantum.POVM.exists_optimal_trace_certificate`, and exact zero min-entropy for orthogonal
  basis states.
* `Cslib.Crypto.Quantum.Information.condMinEntropy_le_krausApply`,
  `Cslib.Crypto.Quantum.Information.smoothMinEntropy_le_krausApply`: data-processing inequality
  under arbitrary CPTP Kraus channels on `E`.
* `Cslib.Crypto.Quantum.Information.condMinEntropy_leakage_ge`,
  `Cslib.Crypto.Quantum.Information.condMinEntropy_classical_side_info_ge`,
  `Cslib.Crypto.Quantum.Information.smoothMinEntropy_leakage_ge`: chain rules showing that
  revealing a classical register `Z` reduces conditional (and smooth) min-entropy by at most
  `log₂ |Z|`.
* `Cslib.Crypto.Quantum.Information.condMinEntropy_le_smoothMinEntropy_of_traceDistance_le`,
  `Cslib.Crypto.Quantum.Information.condMinEntropy_le_smoothMinEntropy`,
  `Cslib.Crypto.Quantum.Information.smoothMinEntropy_mono`,
  `Cslib.Crypto.Quantum.Information.smoothMinEntropy_zero`: introduction, monotonicity, and
  zero-smoothing identity for `smoothMinEntropy`.

## References

* [R. Renner, *Security of Quantum Key Distribution*][Renner2005], PhD thesis, ETH Zurich,
  Diss. ETH No. 16242, 2005 (`arXiv:quant-ph/0512258v2`), Section 3.1.1 (Definitions 3.1.1-3.1.2,
  printed pp. 35-36 / PDF pp. 37-38) and Section 3.2.1 (Definitions 3.2.1-3.2.2 and
  Remarks 3.2.4-3.2.5, printed pp. 43-45 / PDF pp. 45-47).
* [R. König, R. Renner, C. Schaffner,
  *The Operational Meaning of Min- and Max-Entropy*][KonigRennerSchaffner2009],
  IEEE Trans. Inf. Theory 55(9), pp. 4337-4347, 2009 (verified in `arXiv:0807.1338v2`,
  Section I.C.1, Eqs. (17)-(18), printed/PDF p. 5, and Section III.A, Lemma 4 and Theorem 1,
  printed/PDF pp. 8-9).
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Crypto.Quantum.Information

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Block-diagonal and classical–quantum helpers -/

section TraceNormHelpers

variable {ι X Z : Type*}

/-- Tensoring two matrices on the right with the same computational basis projector `|z⟩⟨z|`
preserves trace distance. -/
private theorem traceDistance_kronecker_pureState_ket [Fintype ι] [DecidableEq ι]
    [Fintype Z] [DecidableEq Z] (A B : Matrix ι ι ℂ) (z : Z) :
    traceDistance (A ⊗ₖ pureState (ket z)) (B ⊗ₖ pureState (ket z)) = traceDistance A B := by
  have hbd (M : Matrix ι ι ℂ) :
      M ⊗ₖ pureState (ket z) = Matrix.blockDiagonal (fun z' : Z => if z' = z then M else 0) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    by_cases h12 : z₁ = z₂
    · subst h12
      by_cases h1 : z₁ = z <;>
        simp [kroneckerMap_apply, pureState_apply, ket_apply, Matrix.blockDiagonal_apply, h1]
    · by_cases h1 : z₁ = z <;> by_cases h2 : z₂ = z <;>
        simp [kroneckerMap_apply, pureState_apply, ket_apply, Matrix.blockDiagonal_apply, h1, h2,
          h12, Ne.symm]
  rw [hbd A, hbd B, traceDistance_blockDiagonal,
    Finset.sum_eq_single z (fun z' _ hz' => by simp [hz']) (by simp)]
  simp only [ite_true]

/-- Renner's global operator inequality `ρ_{XE} ≤ c • (σ ⊗ 1_X)` is equivalent to the blockwise
inequality `∀ x, (p x).toReal • ρ x ≤ c • σ`. -/
private theorem classicalQuantumState_le_kronecker_one_iff [Finite ι] [Finite X] [DecidableEq X]
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) (c : ℝ) (σ : Matrix ι ι ℂ) :
    classicalQuantumState p ρ ≤ c • (σ ⊗ₖ (1 : Matrix X X ℂ)) ↔
      ∀ x, (p x).toReal • ρ x ≤ c • σ := by
  have h1 : c • (σ ⊗ₖ (1 : Matrix X X ℂ)) = Matrix.blockDiagonal (fun _ : X => c • σ) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, Matrix.blockDiagonal_apply]
    by_cases h : x = y <;> simp [h]
  rw [classicalQuantumState, h1]
  constructor
  · intro hle x
    have hpsd : (Matrix.blockDiagonal (fun y : X => c • σ - (p y).toReal • ρ y)).PosSemidef := by
      have hsub_bd : Matrix.blockDiagonal (fun y : X => c • σ - (p y).toReal • ρ y) =
          Matrix.blockDiagonal (fun _ : X => c • σ) -
            Matrix.blockDiagonal (fun y : X => (p y).toReal • ρ y) :=
        Matrix.blockDiagonal_sub (fun _ : X => c • σ) (fun y : X => (p y).toReal • ρ y)
      rw [hsub_bd]
      exact Matrix.le_iff.mp hle
    rw [Matrix.le_iff]
    have hsub : c • σ - (p x).toReal • ρ x =
        (Matrix.blockDiagonal (fun y : X => c • σ - (p y).toReal • ρ y)).submatrix
          (fun i => (i, x)) (fun i => (i, x)) := by
      ext i j
      simp only [submatrix_apply, Matrix.blockDiagonal_apply_eq]
    rw [hsub]
    exact hpsd.submatrix _
  · intro h
    exact Matrix.blockDiagonal_mono h

end TraceNormHelpers

/-! ### Quantum conditional min-entropy -/

section CondMinEntropy

variable {ι X : Type*} [Fintype ι]

/-- The set of positive real factors `c` admitting a density matrix `σ` such that
`(p x).toReal • ρ x ≤ c • σ` for all `x` (equivalently `ρ_{XE} ≤ c • (σ ⊗ 1_X)`). -/
private def minEntropyWitnessSet (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Set ℝ :=
  {c : ℝ | 0 < c ∧ ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧ ∀ x, (p x).toReal • ρ x ≤ c • σ}

/-- The infimal factor `c = 2^{-H_min(X | E)_ρ}` in Renner's operator-inequality definition of
quantum conditional min-entropy. -/
private noncomputable def minEntropyFactor (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  sInf (minEntropyWitnessSet p ρ)

/-- **Quantum conditional min-entropy** `H_min(X | E)_ρ` (in bits) of the classical–quantum
state `classicalQuantumState p ρ`, defined via Renner's PSD operator inequality
`ρ_{XE} ≤ 2^{-λ} • (σ_E ⊗ 1_X)` over density matrices `σ_E` (Renner 2005, Section 3.1.1,
Definitions 3.1.1–3.1.2, printed pp. 35–36 / `arXiv:quant-ph/0512258v2` PDF pp. 37–38). -/
noncomputable def condMinEntropy (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  -Real.logb 2 (minEntropyFactor p ρ)

/-- Helper: trace comparison from a Loewner inequality. -/
private theorem re_trace_le_of_le {A B : Matrix ι ι ℂ} (h : A ≤ B) :
    A.trace.re ≤ B.trace.re := by
  have hnn : 0 ≤ (B - A).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rw [Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- For any classical–quantum state of density matrices, `1` belongs to `minEntropyWitnessSet`,
witnessed by the quantum marginal `∑ x, (p x).toReal • ρ x`. -/
private theorem one_mem_minEntropyWitnessSet [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    (1 : ℝ) ∈ minEntropyWitnessSet p ρ := by
  classical
  let _ := Fintype.ofFinite X
  let σ := partialTraceRight (classicalQuantumState p ρ)
  have hσ : IsDensityMatrix σ := (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
  refine ⟨one_pos, σ, hσ, fun x => ?_⟩
  rw [one_smul, Matrix.le_iff]
  have hsub : σ - (p x).toReal • ρ x = ∑ y ∈ Finset.univ.erase x, (p y).toReal • ρ y := by
    have hσ_eq : σ = ∑ y : X, (p y).toReal • ρ y := partialTraceRight_classicalQuantumState p ρ
    rw [hσ_eq, ← Finset.add_sum_erase Finset.univ (fun y => (p y).toReal • ρ y) (Finset.mem_univ x),
      add_sub_cancel_left]
  rw [hsub]
  exact Matrix.posSemidef_sum _ fun y _ => (hρ y).posSemidef.smul ENNReal.toReal_nonneg

/-- Every witness factor bounds each classical probability `(p x).toReal` from above. -/
private theorem toReal_le_of_mem_minEntropyWitnessSet (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {c : ℝ} (hc : c ∈ minEntropyWitnessSet p ρ) (x : X) :
    (p x).toReal ≤ c := by
  obtain ⟨_, σ, hσ, hle⟩ := hc
  have htr := re_trace_le_of_le (hle x)
  rw [Matrix.trace_smul, Matrix.trace_smul, (hρ x).trace_eq_one, hσ.trace_eq_one,
    Complex.real_smul, Complex.real_smul, mul_one, mul_one, Complex.ofReal_re,
    Complex.ofReal_re] at htr
  exact htr

/-- Every witness factor is at least `(|X| : ℝ)⁻¹`. -/
private theorem inv_card_le_of_mem_minEntropyWitnessSet [Fintype X] (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) {c : ℝ}
    (hc : c ∈ minEntropyWitnessSet p ρ) :
    (Fintype.card X : ℝ)⁻¹ ≤ c := by
  have hX : Nonempty X := ⟨p.support_nonempty.some⟩
  have hcard : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀' hcard]
  calc (1 : ℝ) = ∑ x : X, (p x).toReal := (Cslib.Probability.PMF.sum_toReal p).symm
    _ ≤ ∑ _x : X, c := Finset.sum_le_sum fun x _ => toReal_le_of_mem_minEntropyWitnessSet p hρ hc x
    _ = Fintype.card X * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The witness set is bounded below by a positive constant. -/
private theorem bddBelow_minEntropyWitnessSet [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    BddBelow (minEntropyWitnessSet p ρ) := by
  let _ := Fintype.ofFinite X
  exact ⟨(Fintype.card X : ℝ)⁻¹, fun _ hc => inv_card_le_of_mem_minEntropyWitnessSet p hρ hc⟩

/-- `minEntropyFactor p ρ` is at least `(|X| : ℝ)⁻¹`. -/
private theorem inv_card_le_minEntropyFactor [Fintype X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    (Fintype.card X : ℝ)⁻¹ ≤ minEntropyFactor p ρ :=
  le_csInf ⟨1, one_mem_minEntropyWitnessSet p hρ⟩
    fun _ hc => inv_card_le_of_mem_minEntropyWitnessSet p hρ hc

/-- `minEntropyFactor p ρ` is strictly positive. -/
private theorem minEntropyFactor_pos [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    0 < minEntropyFactor p ρ := by
  let _ := Fintype.ofFinite X
  have hX : Nonempty X := ⟨p.support_nonempty.some⟩
  have hcard : (0 : ℝ) < (Fintype.card X : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  exact lt_of_lt_of_le hcard (inv_card_le_minEntropyFactor p hρ)

/-- `minEntropyFactor p ρ` is at most `1`. -/
private theorem minEntropyFactor_le_one [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    minEntropyFactor p ρ ≤ 1 :=
  csInf_le (bddBelow_minEntropyWitnessSet p hρ) (one_mem_minEntropyWitnessSet p hρ)

/-- Every classical probability `(p x).toReal` is at most `minEntropyFactor p ρ`. -/
private theorem toReal_le_minEntropyFactor [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (x : X) :
    (p x).toReal ≤ minEntropyFactor p ρ :=
  le_csInf ⟨1, one_mem_minEntropyWitnessSet p hρ⟩
    fun _ hc => toReal_le_of_mem_minEntropyWitnessSet p hρ hc x

/-- Strong-duality attainment via `Cslib.Quantum.POVM.exists_optimal_trace_certificate`: there
exists an optimal POVM `T` and a density matrix `σ` attaining `minEntropyFactor p ρ`. -/
private theorem exists_optimal_povm_and_witness [Fintype X] [DecidableEq ι] (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    ∃ (T : POVM X ι) (σ : Matrix ι ι ℂ),
      IsDensityMatrix σ ∧
      (∀ x, (p x).toReal • ρ x ≤ minEntropyFactor p ρ • σ) ∧
      ∑ x : X, (p x).toReal * T.densityProb (ρ x) x = minEntropyFactor p ρ := by
  have : Nonempty X := ⟨p.support_nonempty.some⟩
  let H (x : X) : Matrix ι ι ℂ := (p x).toReal • ρ x
  have hH (x : X) : (H x).PosSemidef := (hρ x).posSemidef.smul ENNReal.toReal_nonneg
  obtain ⟨T, Z, hZ, hle, _, htr⟩ := POVM.exists_optimal_trace_certificate H hH
  have hT_eq : ∑ x : X, (p x).toReal * T.densityProb (ρ x) x = Z.trace.re := by
    rw [← htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simpa only [H, POVM.densityProb] using (T.densityProb_smul (p x).toReal (ρ x) x).symm
  have hZ_pos : 0 < Z.trace.re := by
    let x₀ : X := p.support_nonempty.some
    have hx₀ : 0 < (p x₀).toReal :=
      ENNReal.toReal_pos p.support_nonempty.some_mem (p.apply_ne_top x₀)
    have htr₀ := re_trace_le_of_le (hle x₀)
    simp only [H, Matrix.trace_smul, (hρ x₀).trace_eq_one, Complex.real_smul, mul_one,
      Complex.ofReal_re] at htr₀
    exact hx₀.trans_le htr₀
  let σ : Matrix ι ι ℂ := (Z.trace.re)⁻¹ • Z
  have hσ : IsDensityMatrix σ := by
    refine ⟨hZ.smul (inv_nonneg.mpr hZ_pos.le), ?_⟩
    have hZ_real : Z.trace = (Z.trace.re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using
        (Complex.nonneg_iff.mp hZ.trace_nonneg).2.symm)
    rw [Matrix.trace_smul, hZ_real, Complex.ofReal_re, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hZ_pos.ne', Complex.ofReal_one]
  have hZ_mem : Z.trace.re ∈ minEntropyWitnessSet p ρ :=
    ⟨hZ_pos, σ, hσ, fun x => by
      simpa only [σ, smul_smul, mul_inv_cancel₀ hZ_pos.ne', one_smul] using hle x⟩
  have hfac_eq : minEntropyFactor p ρ = Z.trace.re := by
    refine le_antisymm (csInf_le (bddBelow_minEntropyWitnessSet p hρ) hZ_mem) ?_
    refine le_csInf ⟨1, one_mem_minEntropyWitnessSet p hρ⟩ ?_
    rintro c ⟨hc, σ', hσ', hle'⟩
    have hweak := POVM.sum_trace_mul_le_trace_of_le T.effect H (c • σ')
      T.posSemidef (by rw [T.sum_effect]) (hσ'.posSemidef.smul hc.le) hle'
    rw [htr] at hweak
    have hre := (Complex.le_def.mp hweak).1
    simpa only [Matrix.trace_smul, hσ'.trace_eq_one, Complex.real_smul, mul_one,
      Complex.ofReal_re] using hre
  refine ⟨T, σ, hσ, fun x => ?_, hT_eq.trans hfac_eq.symm⟩
  simpa only [hfac_eq, σ, smul_smul, mul_inv_cancel₀ hZ_pos.ne', one_smul] using hle x

/-- Attainment of the optimal witness density matrix `σ` for `minEntropyFactor p ρ`. -/
private theorem exists_witness_minEntropyFactor [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
      ∀ x, (p x).toReal • ρ x ≤ minEntropyFactor p ρ • σ := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨_, σ, hσ, hle, _⟩ := exists_optimal_povm_and_witness p hρ
  exact ⟨σ, hσ, hle⟩

/-- `2 ^ (-condMinEntropy p ρ) = minEntropyFactor p ρ`. -/
private theorem rpow_neg_condMinEntropy [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    (2 : ℝ) ^ (-condMinEntropy p ρ) = minEntropyFactor p ρ := by
  unfold condMinEntropy
  rw [neg_neg, Real.rpow_logb two_pos (by norm_num) (minEntropyFactor_pos p hρ)]

/-- Attainment of an optimal witness density matrix `σ` satisfying
`(p x).toReal • ρ x ≤ 2^{-H_min(X | E)_ρ} • σ` for every `x`, obtained from POVM strong duality
(`Cslib.Quantum.POVM.exists_optimal_trace_certificate`). -/
theorem exists_witness_condMinEntropy [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
      ∀ x, (p x).toReal • ρ x ≤ (2 : ℝ) ^ (-condMinEntropy p ρ) • σ := by
  rw [rpow_neg_condMinEntropy p hρ]
  exact exists_witness_minEntropyFactor p hρ

/-- Exact characterization of conditional min-entropy lower bounds via a density-matrix witness. -/
theorem le_condMinEntropy_iff [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {h : ℝ} :
    h ≤ condMinEntropy p ρ ↔
      ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧ ∀ x, (p x).toReal • ρ x ≤ (2 : ℝ) ^ (-h) • σ := by
  have hpos : 0 < minEntropyFactor p ρ := minEntropyFactor_pos p hρ
  constructor
  · intro hle
    have hfac : minEntropyFactor p ρ ≤ (2 : ℝ) ^ (-h) := by
      rw [← rpow_neg_condMinEntropy p hρ]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hle)
    obtain ⟨σ, hσ, hσ_le⟩ := exists_witness_minEntropyFactor p hρ
    refine ⟨σ, hσ, fun x => (hσ_le x).trans ?_⟩
    rw [Matrix.le_iff, ← sub_smul]
    exact hσ.posSemidef.smul (sub_nonneg.mpr hfac)
  · rintro ⟨σ, hσ, hle⟩
    have hmem : (2 : ℝ) ^ (-h) ∈ minEntropyWitnessSet p ρ := ⟨by positivity, σ, hσ, hle⟩
    have hfac : minEntropyFactor p ρ ≤ (2 : ℝ) ^ (-h) :=
      csInf_le (bddBelow_minEntropyWitnessSet p hρ) hmem
    unfold condMinEntropy
    rw [le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos]
    exact hfac

/-- Exact characterization of conditional min-entropy lower bounds in global tensor-product form
`ρ_{XE} ≤ 2^{-h} • (σ ⊗ 1_X)`. -/
theorem le_condMinEntropy_iff_kronecker [Finite X] [DecidableEq X] (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) {h : ℝ} :
    h ≤ condMinEntropy p ρ ↔
      ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
        classicalQuantumState p ρ ≤ (2 : ℝ) ^ (-h) • (σ ⊗ₖ (1 : Matrix X X ℂ)) := by
  rw [le_condMinEntropy_iff p hρ]
  exact exists_congr fun σ => and_congr_right fun _ =>
    (classicalQuantumState_le_kronecker_one_iff p ρ _ σ).symm

/-- Quantum conditional min-entropy is nonnegative. -/
theorem condMinEntropy_nonneg [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    0 ≤ condMinEntropy p ρ := by
  rw [le_condMinEntropy_iff p hρ, neg_zero, Real.rpow_zero]
  exact (one_mem_minEntropyWitnessSet p hρ).2

/-- Quantum conditional min-entropy is at most `log₂ |X|`. -/
theorem condMinEntropy_le_logb_card [Fintype X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ ≤ Real.logb 2 (Fintype.card X) := by
  have hX : Nonempty X := ⟨p.support_nonempty.some⟩
  have hcard_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hinv := inv_card_le_minEntropyFactor p hρ
  unfold condMinEntropy
  have hlog : Real.logb 2 (Fintype.card X : ℝ)⁻¹ ≤ Real.logb 2 (minEntropyFactor p ρ) :=
    Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hcard_pos) hinv
  rw [Real.logb_inv] at hlog
  linarith

/-- Quantum side information cannot increase min-entropy above classical min-entropy:
`H_min(X | E)_ρ ≤ H_∞(X)`. -/
theorem condMinEntropy_le_minEntropy [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ ≤ Cslib.Probability.PMF.minEntropy p := by
  rw [Cslib.Probability.PMF.le_minEntropy_iff, rpow_neg_condMinEntropy p hρ]
  exact toReal_le_minEntropyFactor p hρ

/-- For a product classical–quantum state (`ρ x = σ` independent of `x`), quantum conditional
min-entropy equals classical min-entropy `H_∞(X)`. -/
theorem condMinEntropy_const [Finite X] (p : PMF X) {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    condMinEntropy p (fun _ => σ) = Cslib.Probability.PMF.minEntropy p := by
  apply le_antisymm (condMinEntropy_le_minEntropy p fun _ => hσ)
  rw [le_condMinEntropy_iff p (fun _ => hσ)]
  refine ⟨σ, hσ, fun x => ?_⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact hσ.posSemidef.smul
    (sub_nonneg.mpr (Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy p x))

/-- A deterministic classical value has zero conditional min-entropy regardless of `E`. -/
@[simp] theorem condMinEntropy_pure [Finite X] (x₀ : X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy (PMF.pure x₀) ρ = 0 := by
  apply le_antisymm _ (condMinEntropy_nonneg _ hρ)
  exact (condMinEntropy_le_minEntropy _ hρ).trans_eq (Cslib.Probability.PMF.minEntropy_pure x₀)

/-- Equal classical–quantum states have equal `condMinEntropy`. -/
private theorem condMinEntropy_eq_of_classicalQuantumState_eq [DecidableEq X]
    {p q : PMF X} {ρ σ : X → Matrix ι ι ℂ}
    (h : classicalQuantumState p ρ = classicalQuantumState q σ) :
    condMinEntropy p ρ = condMinEntropy q σ := by
  have hblock (x : X) : (p x).toReal • ρ x = (q x).toReal • σ x := by
    ext i j
    have he := congrArg (fun M : Matrix (ι × X) (ι × X) ℂ => M (i, x) (j, x)) h
    simpa only [classicalQuantumState, Matrix.blockDiagonal_apply_eq] using he
  have hset : minEntropyWitnessSet p ρ = minEntropyWitnessSet q σ := by
    ext c
    simp only [minEntropyWitnessSet, Set.mem_ofPred_eq, hblock]
  simp only [condMinEntropy, minEntropyFactor, hset]

end CondMinEntropy

/-! ### Operational guessing probability and strong duality -/

section GuessingProbability

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]

/-- The guessing probability achieved by a POVM `M : POVM X ι` on the classical–quantum state
`classicalQuantumState p ρ`: `∑ x, (p x).toReal * Re Tr(M_x ρ_x)`. -/
noncomputable def guessingProbOf (p : PMF X) (ρ : X → Matrix ι ι ℂ) (M : POVM X ι) : ℝ :=
  ∑ x : X, (p x).toReal * M.densityProb (ρ x) x

/-- Definitional equation for `guessingProbOf`. -/
@[simp] theorem guessingProbOf_eq (p : PMF X) (ρ : X → Matrix ι ι ℂ) (M : POVM X ι) :
    guessingProbOf p ρ M = ∑ x : X, (p x).toReal * M.densityProb (ρ x) x := by rfl

/-- The optimal **guessing probability** `p_guess(X | E)_ρ` over all POVMs `M : POVM X ι`. -/
noncomputable def guessingProb (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ M : POVM X ι, r = guessingProbOf p ρ M}

/-- **Weak duality** between guessing probability and quantum conditional min-entropy:
every POVM achieves guessing probability at most `minEntropyFactor p ρ`. -/
private theorem guessingProbOf_le_minEntropyFactor (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM X ι) :
    guessingProbOf p ρ M ≤ minEntropyFactor p ρ := by
  obtain ⟨σ, hσ, hle⟩ := exists_witness_minEntropyFactor p hρ
  have hweak := POVM.sum_trace_mul_le_trace_of_le M.effect (fun x => (p x).toReal • ρ x)
    (minEntropyFactor p ρ • σ) M.posSemidef (by rw [M.sum_effect])
    (hσ.posSemidef.smul (minEntropyFactor_pos p hρ).le) hle
  have hre := (Complex.le_def.mp hweak).1
  rw [Complex.re_sum] at hre
  have hsum : guessingProbOf p ρ M = ∑ x : X, (M.effect x * ((p x).toReal • ρ x)).trace.re :=
    Finset.sum_congr rfl fun x _ => by
      simpa only [POVM.densityProb] using (M.densityProb_smul (p x).toReal (ρ x) x).symm
  simpa only [hsum, Matrix.trace_smul, hσ.trace_eq_one, Complex.real_smul, mul_one,
    Complex.ofReal_re] using hre

/-- Every POVM achieves guessing probability at most `1`. -/
private theorem guessingProbOf_le_one (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM X ι) :
    guessingProbOf p ρ M ≤ 1 :=
  (guessingProbOf_le_minEntropyFactor p hρ M).trans (minEntropyFactor_le_one p hρ)

private theorem bddAbove_guessingProbSet (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    BddAbove {r : ℝ | ∃ M : POVM X ι, r = guessingProbOf p ρ M} := by
  refine ⟨1, ?_⟩
  rintro r ⟨M, rfl⟩
  exact guessingProbOf_le_one p hρ M

private theorem nonempty_guessingProbSet (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    {r : ℝ | ∃ M : POVM X ι, r = guessingProbOf p ρ M}.Nonempty := by
  classical
  exact ⟨_, POVM.const p.support_nonempty.some, rfl⟩

/-- The optimal guessing probability bounds every POVM's guessing probability from above. -/
theorem guessingProbOf_le_guessingProb (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM X ι) :
    guessingProbOf p ρ M ≤ guessingProb p ρ :=
  le_csSup (bddAbove_guessingProbSet p hρ) ⟨M, rfl⟩

/-- Weak duality: `p_guess(X | E)_ρ ≤ 2^{-H_min(X | E)_ρ}`. -/
private theorem guessingProb_le_rpow_neg_condMinEntropy (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    guessingProb p ρ ≤ (2 : ℝ) ^ (-condMinEntropy p ρ) := by
  rw [rpow_neg_condMinEntropy p hρ]
  refine csSup_le (nonempty_guessingProbSet p ρ) ?_
  rintro r ⟨M, rfl⟩
  exact guessingProbOf_le_minEntropyFactor p hρ M

/-- **Strong duality (König–Renner–Schaffner 2009, `arXiv:0807.1338v2`, Section III.A, Lemma 4 and
Theorem 1, printed/PDF pp. 8–9)**:
the optimal POVM guessing probability equals `2^{-H_min(X | E)_ρ}` for every finite-dimensional
classical–quantum state, obtained via `Cslib.Quantum.POVM.exists_optimal_trace_certificate`. -/
theorem guessingProb_eq_rpow_neg_condMinEntropy (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    guessingProb p ρ = (2 : ℝ) ^ (-condMinEntropy p ρ) := by
  apply le_antisymm (guessingProb_le_rpow_neg_condMinEntropy p hρ)
  rw [rpow_neg_condMinEntropy p hρ]
  obtain ⟨T, _, _, _, hT⟩ := exists_optimal_povm_and_witness p hρ
  exact hT ▸ guessingProbOf_le_guessingProb p hρ T

/-- Operational formula `H_min(X | E)_ρ = -log₂ (p_guess(X | E)_ρ)`
(König–Renner–Schaffner 2009, `arXiv:0807.1338v2`, Section I.C.1, Eq. (18), printed/PDF p. 5, and
Section III.A, Theorem 1, printed/PDF pp. 8–9). -/
theorem condMinEntropy_eq_neg_logb_guessingProb (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ = -Real.logb 2 (guessingProb p ρ) := by
  rw [guessingProb_eq_rpow_neg_condMinEntropy p hρ, rpow_neg_condMinEntropy p hρ, condMinEntropy]

/-- When the quantum side information perfectly encodes `X` in an orthonormal basis
(`ρ x = |x⟩⟨x|`), guessing probability is `1`. -/
private theorem guessingProb_ket [DecidableEq X] (p : PMF X) :
    guessingProb p (fun x : X => pureState (ket x)) = 1 := by
  have hρ : ∀ x : X, IsDensityMatrix (pureState (ket x)) :=
    fun x => isDensityMatrix_pureState (norm_ket x)
  apply le_antisymm
  · exact (guessingProb_le_rpow_neg_condMinEntropy p hρ).trans
      ((rpow_neg_condMinEntropy p hρ).le.trans (minEntropyFactor_le_one p hρ))
  · have hbasis : guessingProbOf p (fun x : X => pureState (ket x)) POVM.basis = 1 := by
      unfold guessingProbOf
      have hterm (x : X) : (p x).toReal * POVM.basis.densityProb (pureState (ket x)) x =
          (p x).toReal := by
        simp only [POVM.densityProb_pureState, POVM.prob_basis, ket_apply, ite_true, norm_one,
          one_pow, mul_one]
      rw [Finset.sum_congr rfl fun x _ => hterm x]
      exact Cslib.Probability.PMF.sum_toReal p
    exact hbasis ▸ guessingProbOf_le_guessingProb p hρ POVM.basis

/-- Perfectly correlated orthogonal basis states yield zero quantum conditional min-entropy. -/
theorem condMinEntropy_ket [DecidableEq X] (p : PMF X) :
    condMinEntropy p (fun x : X => pureState (ket x)) = 0 := by
  have hρ : ∀ x : X, IsDensityMatrix (pureState (ket x)) :=
    fun x => isDensityMatrix_pureState (norm_ket x)
  rw [condMinEntropy_eq_neg_logb_guessingProb p hρ, guessingProb_ket, Real.logb_one, neg_zero]

end GuessingProbability

/-! ### Data-processing inequality under CPTP Kraus channels -/

section DataProcessing

variable {ι ι' α X : Type*} [Fintype ι]

/-- Kraus channels commute with real scalar multiplication. -/
private theorem kraus_smul (s : Finset α) (K : α → Matrix ι' ι ℂ) (c : ℝ)
    (A : Matrix ι ι ℂ) :
    ∑ j ∈ s, K j * (c • A) * (K j)ᴴ = c • ∑ j ∈ s, K j * A * (K j)ᴴ := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Kraus channels are monotone in the Loewner order. -/
private theorem kraus_mono (s : Finset α) (K : α → Matrix ι' ι ℂ) {A B : Matrix ι ι ℂ}
    (h : A ≤ B) :
    ∑ j ∈ s, K j * A * (K j)ᴴ ≤ ∑ j ∈ s, K j * B * (K j)ᴴ := by
  rw [Matrix.le_iff]
  have hsub : (∑ j ∈ s, K j * B * (K j)ᴴ) - (∑ j ∈ s, K j * A * (K j)ᴴ) =
      ∑ j ∈ s, K j * (B - A) * (K j)ᴴ := by
    simp only [← Finset.sum_sub_distrib, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact Matrix.posSemidef_sum s fun j _ => (Matrix.le_iff.mp h).mul_mul_conjTranspose_same (K j)

/-- A CPTP Kraus family (`∑ j ∈ s, (K j)ᴴ * K j = 1`) maps density matrices to density matrices. -/
private theorem isDensityMatrix_kraus [Fintype ι'] [DecidableEq ι] (s : Finset α)
    (K : α → Matrix ι' ι ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (∑ j ∈ s, K j * ρ * (K j)ᴴ) := by
  refine ⟨Matrix.posSemidef_sum s fun j _ => hρ.posSemidef.mul_mul_conjTranspose_same (K j), ?_⟩
  simp only [Matrix.trace_sum]
  have hcyc : ∀ j ∈ s, (K j * ρ * (K j)ᴴ).trace = ((K j)ᴴ * K j * ρ).trace := fun j _ => by
    rw [Matrix.trace_mul_cycle]
  rw [Finset.sum_congr rfl hcyc, ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul,
    hρ.trace_eq_one]

/-- **Data-processing inequality for quantum conditional min-entropy**: local CPTP Kraus
processing on Eve's register `E` cannot decrease `H_min(X | E)_ρ`. -/
theorem condMinEntropy_le_krausApply [Fintype ι'] [DecidableEq ι] [Finite X] (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (s : Finset α)
    (K : α → Matrix ι' ι ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) :
    condMinEntropy p ρ ≤ condMinEntropy p (fun x => ∑ j ∈ s, K j * ρ x * (K j)ᴴ) := by
  have hKρ : ∀ x, IsDensityMatrix (∑ j ∈ s, K j * ρ x * (K j)ᴴ) :=
    fun x => isDensityMatrix_kraus s K hK (hρ x)
  rw [le_condMinEntropy_iff p hKρ, rpow_neg_condMinEntropy p hρ]
  obtain ⟨σ, hσ, hle⟩ := exists_witness_minEntropyFactor p hρ
  refine ⟨∑ j ∈ s, K j * σ * (K j)ᴴ, isDensityMatrix_kraus s K hK hσ, fun x => ?_⟩
  rw [← kraus_smul, ← kraus_smul]
  exact kraus_mono s K (hle x)

end DataProcessing

/-! ### Classical leakage and side-information chain rules -/

section ChainRule

variable {ι X Z : Type*} [Fintype ι] [Fintype Z] [DecidableEq Z]

/-- Augmenting Eve's quantum state `ρ x` with a deterministic classical leakage value
`f x : Z` encoded in the computational basis: `ρ x ⊗ |f x⟩⟨f x|`. -/
@[expose] noncomputable def leakState (f : X → Z) (ρ : X → Matrix ι ι ℂ) (x : X) :
    Matrix (ι × Z) (ι × Z) ℂ :=
  ρ x ⊗ₖ pureState (ket (f x))

/-- Augmenting a family of density matrices with a classical leakage register yields density
matrices. -/
theorem isDensityMatrix_leakState (f : X → Z) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (x : X) :
    IsDensityMatrix (leakState f ρ x) :=
  (hρ x).kronecker (isDensityMatrix_pureState (norm_ket (f x)))

omit [Fintype Z] in
/-- Any computational basis projector `|z⟩⟨z|` is bounded above by the identity matrix `1`. -/
private theorem pureState_ket_le_one (z : Z) :
    pureState (ket z) ≤ (1 : Matrix Z Z ℂ) := by
  rw [Matrix.le_iff]
  have hdiag : (1 : Matrix Z Z ℂ) - pureState (ket z) =
      Matrix.diagonal fun z' : Z => if z' = z then (0 : ℂ) else 1 := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.one_apply, pureState_apply, ket_apply,
      Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      by_cases haz : a = z <;> simp [haz]
    · by_cases haz : a = z
      · subst haz
        simp [hab, Ne.symm hab]
      · simp [hab, haz]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro z'
  split_ifs <;> norm_num

/-- **Chain rule for deterministic classical leakage**: revealing a classical register `f : X → Z`
to Eve reduces quantum conditional min-entropy by at most `log₂ |Z|`. -/
theorem condMinEntropy_leakage_ge [Finite X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (f : X → Z) :
    condMinEntropy p ρ - Real.logb 2 (Fintype.card Z) ≤ condMinEntropy p (leakState f ρ) := by
  have hZ : Nonempty Z := ⟨f p.support_nonempty.some⟩
  have hZ_pos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hleak := isDensityMatrix_leakState f hρ
  rw [le_condMinEntropy_iff p hleak]
  obtain ⟨σ, hσ, hle⟩ := exists_witness_minEntropyFactor p hρ
  let τ : Matrix Z Z ℂ := (Fintype.card Z : ℂ)⁻¹ • (1 : Matrix Z Z ℂ)
  have hτ : IsDensityMatrix τ := isDensityMatrix_invCard_smul_one
  refine ⟨σ ⊗ₖ τ, hσ.kronecker hτ, fun x => ?_⟩
  have hrpow : (2 : ℝ) ^ (-(condMinEntropy p ρ - Real.logb 2 (Fintype.card Z))) =
      minEntropyFactor p ρ * Fintype.card Z := by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) hZ_pos, rpow_neg_condMinEntropy p hρ, mul_comm]
  rw [hrpow]
  have hscale : (minEntropyFactor p ρ * Fintype.card Z) • (σ ⊗ₖ τ) =
      (minEntropyFactor p ρ • σ) ⊗ₖ (1 : Matrix Z Z ℂ) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    simp only [τ, Matrix.smul_apply, kroneckerMap_apply, Complex.real_smul, smul_eq_mul]
    have hZ_ne : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
    push_cast
    field_simp [hZ_ne]
  rw [hscale, leakState, Matrix.le_iff]
  have hsplit : (minEntropyFactor p ρ • σ) ⊗ₖ (1 : Matrix Z Z ℂ) -
      (p x).toReal • (ρ x ⊗ₖ pureState (ket (f x))) =
      (minEntropyFactor p ρ • σ - (p x).toReal • ρ x) ⊗ₖ pureState (ket (f x)) +
      (minEntropyFactor p ρ • σ) ⊗ₖ ((1 : Matrix Z Z ℂ) - pureState (ket (f x))) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
      Complex.real_smul]
    ring
  rw [hsplit]
  exact ((Matrix.le_iff.mp (hle x)).kronecker (posSemidef_pureState _)).add
    ((hσ.posSemidef.smul (minEntropyFactor_pos p hρ).le).kronecker
      (Matrix.le_iff.mp (pureState_ket_le_one (f x))))

/-- Conditional quantum state on `E × Z` given `X`, for a joint classical–quantum state
`p : PMF (X × Z)` and `ρ : X × Z → Matrix ι ι ℂ`. -/
@[expose] noncomputable def classicalSideInfoState (p : PMF (X × Z))
    (ρ : X × Z → Matrix ι ι ℂ) (x : X) : Matrix (ι × Z) (ι × Z) ℂ :=
  classicalQuantumState (Cslib.Probability.PMF.conditionalSnd p x) (fun z => ρ (x, z))

/-- `classicalSideInfoState` consists of density matrices. -/
theorem isDensityMatrix_classicalSideInfoState (p : PMF (X × Z))
    {ρ : X × Z → Matrix ι ι ℂ} (hρ : ∀ xz, IsDensityMatrix (ρ xz)) (x : X) :
    IsDensityMatrix (classicalSideInfoState p ρ x) :=
  isDensityMatrix_classicalQuantumState _ fun z => hρ (x, z)

/-- **General classical side-information chain rule**: conditioning on an arbitrary (possibly
correlated or randomized) classical register `Z` alongside `E` reduces `H_min(X | E)` by at most
`log₂ |Z|`: `H_min(X | E Z) ≥ H_min(X | E) - log₂ |Z|`. -/
theorem condMinEntropy_classical_side_info_ge [Finite X] (p : PMF (X × Z))
    {ρ : X × Z → Matrix ι ι ℂ} (hρ : ∀ xz, IsDensityMatrix (ρ xz)) :
    condMinEntropy (p.map Prod.fst) (quantumMarginalGiven p ρ) - Real.logb 2 (Fintype.card Z) ≤
      condMinEntropy (p.map Prod.fst) (classicalSideInfoState p ρ) := by
  have hZ : Nonempty Z := ⟨p.support_nonempty.some.2⟩
  have hZ_pos : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have hmarg := isDensityMatrix_quantumMarginalGiven p hρ
  have hside := isDensityMatrix_classicalSideInfoState p hρ
  rw [le_condMinEntropy_iff (p.map Prod.fst) hside]
  obtain ⟨σ, hσ, hle⟩ := exists_witness_minEntropyFactor (p.map Prod.fst) hmarg
  let τ : Matrix Z Z ℂ := (Fintype.card Z : ℂ)⁻¹ • (1 : Matrix Z Z ℂ)
  have hτ : IsDensityMatrix τ := isDensityMatrix_invCard_smul_one
  refine ⟨σ ⊗ₖ τ, hσ.kronecker hτ, fun x => ?_⟩
  have hrpow : (2 : ℝ) ^ (-(condMinEntropy (p.map Prod.fst) (quantumMarginalGiven p ρ) -
      Real.logb 2 (Fintype.card Z))) =
      minEntropyFactor (p.map Prod.fst) (quantumMarginalGiven p ρ) * Fintype.card Z := by
    rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) hZ_pos,
      rpow_neg_condMinEntropy (p.map Prod.fst) hmarg, mul_comm]
  rw [hrpow]
  have hscale : (minEntropyFactor (p.map Prod.fst) (quantumMarginalGiven p ρ) * Fintype.card Z) •
      (σ ⊗ₖ τ) =
      Matrix.blockDiagonal (fun _ : Z =>
        minEntropyFactor (p.map Prod.fst) (quantumMarginalGiven p ρ) • σ) := by
    ext ⟨i, z₁⟩ ⟨j, z₂⟩
    simp only [τ, Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply,
      Matrix.blockDiagonal_apply, Complex.real_smul, smul_eq_mul]
    have hZ_ne : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast hZ_pos.ne'
    by_cases hz : z₁ = z₂
    · subst hz
      simp only [ite_true]
      push_cast
      field_simp [hZ_ne]
    · simp only [hz, ite_false, mul_zero]
  have hlhs : ((p.map Prod.fst) x).toReal • classicalSideInfoState p ρ x =
      Matrix.blockDiagonal (fun z : Z => (p (x, z)).toReal • ρ (x, z)) := by
    rw [classicalSideInfoState, classicalQuantumState, ← Matrix.blockDiagonal_smul]
    congr 1
    funext z
    change ((p.map Prod.fst) x).toReal •
      ((Cslib.Probability.PMF.conditionalSnd p x z).toReal • ρ (x, z)) = _
    rw [smul_smul, ← ENNReal.toReal_mul, Cslib.Probability.PMF.marginal_mul_conditionalSnd]
  rw [hlhs, hscale]
  refine Matrix.blockDiagonal_mono fun z => ?_
  have hblock_le : (p (x, z)).toReal • ρ (x, z) ≤
      ((p.map Prod.fst) x).toReal • quantumMarginalGiven p ρ x := by
    rw [smul_quantumMarginalGiven p ρ x, Matrix.le_iff]
    have hsub : (∑ z' : Z, (p (x, z')).toReal • ρ (x, z')) - (p (x, z)).toReal • ρ (x, z) =
        ∑ z' ∈ Finset.univ.erase z, (p (x, z')).toReal • ρ (x, z') := by
      rw [← Finset.add_sum_erase Finset.univ (fun z' => (p (x, z')).toReal • ρ (x, z'))
        (Finset.mem_univ z), add_sub_cancel_left]
    rw [hsub]
    exact Matrix.posSemidef_sum _ fun z' _ => (hρ (x, z')).posSemidef.smul ENNReal.toReal_nonneg
  exact hblock_le.trans (hle x)

end ChainRule

/-! ### ε-Smooth quantum conditional min-entropy -/

section SmoothMinEntropy

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]

/-- The set of conditional min-entropies achieved by normalized classical–quantum states
`(p', ρ')` within trace distance `ε` of `classicalQuantumState p ρ`. -/
private def smoothMinEntropySet (ε : ℝ) (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Set ℝ :=
  {h : ℝ | ∃ (p' : PMF X) (ρ' : X → Matrix ι ι ℂ),
    (∀ x, IsDensityMatrix (ρ' x)) ∧
    traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') ≤ ε ∧
    h = condMinEntropy p' ρ'}

/-- The **ε-smooth quantum conditional min-entropy** `H_min^ε(X | E)_ρ` (in bits), defined as
the supremum of `condMinEntropy p' ρ'` over all normalized classical–quantum states within
trace distance `ε` of `classicalQuantumState p ρ` (Renner 2005, Section 3.2.1,
Definitions 3.2.1–3.2.2 and Remarks 3.2.4–3.2.5, printed pp. 43–45 / `arXiv:quant-ph/0512258v2`
PDF pp. 45–47). -/
noncomputable def smoothMinEntropy (ε : ℝ) (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  sSup (smoothMinEntropySet ε p ρ)

/-- The smoothing ball is nonempty whenever `0 ≤ ε`. -/
private theorem condMinEntropy_mem_smoothMinEntropySet {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ ∈ smoothMinEntropySet ε p ρ :=
  ⟨p, ρ, hρ, by simpa only [traceDistance_self] using hε, rfl⟩

/-- Every element of `smoothMinEntropySet` is bounded above by `log₂ |X|`. -/
private theorem bddAbove_smoothMinEntropySet (ε : ℝ) (p : PMF X) (ρ : X → Matrix ι ι ℂ) :
    BddAbove (smoothMinEntropySet ε p ρ) :=
  ⟨Real.logb 2 (Fintype.card X), by
    rintro h ⟨p', ρ', hρ', _, rfl⟩
    exact condMinEntropy_le_logb_card p' hρ'⟩

/-- Any normalized classical–quantum state `(p', ρ')` within trace distance `ε` of `(p, ρ)`
yields a lower bound `H_min(X | E)_{ρ'} ≤ H_min^ε(X | E)_ρ`. -/
theorem condMinEntropy_le_smoothMinEntropy_of_traceDistance_le {ε : ℝ} {p p' : PMF X}
    {ρ ρ' : X → Matrix ι ι ℂ} (hρ' : ∀ x, IsDensityMatrix (ρ' x))
    (hd : traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') ≤ ε) :
    condMinEntropy p' ρ' ≤ smoothMinEntropy ε p ρ :=
  le_csSup (bddAbove_smoothMinEntropySet ε p ρ) ⟨p', ρ', hρ', hd, rfl⟩

/-- Smooth conditional min-entropy is at least the unsmooth conditional min-entropy for `0 ≤ ε`. -/
theorem condMinEntropy_le_smoothMinEntropy {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    condMinEntropy p ρ ≤ smoothMinEntropy ε p ρ :=
  condMinEntropy_le_smoothMinEntropy_of_traceDistance_le hρ
    (by simpa only [traceDistance_self] using hε)

/-- Approximation witness for `smoothMinEntropy`: for every `h' < H_min^ε(X | E)_ρ`, there is a
normalized classical–quantum state `(p', ρ')` within trace distance `ε` of `(p, ρ)` whose
conditional min-entropy strictly exceeds `h'`. -/
theorem exists_lt_smoothMinEntropy {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) {h' : ℝ} (hh' : h' < smoothMinEntropy ε p ρ) :
    ∃ (p' : PMF X) (ρ' : X → Matrix ι ι ℂ),
      (∀ x, IsDensityMatrix (ρ' x)) ∧
      traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') ≤ ε ∧
      h' < condMinEntropy p' ρ' := by
  obtain ⟨h, ⟨p', ρ', hρ', hd, rfl⟩, hh_gt⟩ :=
    exists_lt_of_lt_csSup ⟨_, condMinEntropy_mem_smoothMinEntropySet hε p hρ⟩ hh'
  exact ⟨p', ρ', hρ', hd, hh_gt⟩

/-- Monotonicity of smooth conditional min-entropy in the smoothing radius `ε`. -/
theorem smoothMinEntropy_mono {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    smoothMinEntropy ε₁ p ρ ≤ smoothMinEntropy ε₂ p ρ :=
  csSup_le_csSup (bddAbove_smoothMinEntropySet ε₂ p ρ)
    ⟨_, condMinEntropy_mem_smoothMinEntropySet hε₁ p hρ⟩
    (fun _ ⟨p', ρ', hρ', hd, hh⟩ => ⟨p', ρ', hρ', hd.trans hε, hh⟩)

/-- Zero smoothing recovers exact conditional min-entropy: `H_min^0(X | E)_ρ = H_min(X | E)_ρ`. -/
@[simp] theorem smoothMinEntropy_zero (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    smoothMinEntropy 0 p ρ = condMinEntropy p ρ := by
  apply le_antisymm _ (condMinEntropy_le_smoothMinEntropy le_rfl p hρ)
  refine csSup_le ⟨_, condMinEntropy_mem_smoothMinEntropySet le_rfl p hρ⟩ ?_
  rintro h ⟨p', ρ', _, hd, rfl⟩
  have h0 : traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') = 0 :=
    le_antisymm hd (traceDistance_nonneg _ _)
  have heq : classicalQuantumState p ρ = classicalQuantumState p' ρ' :=
    (traceDistance_eq_zero_iff _ _).mp h0
  exact (condMinEntropy_eq_of_classicalQuantumState_eq heq).ge

/-- **Data-processing inequality for smooth min-entropy**: local CPTP Kraus processing on `E`
cannot decrease `H_min^ε(X | E)_ρ`. -/
theorem smoothMinEntropy_le_krausApply {ι' α : Type*} [Fintype ι'] [DecidableEq ι']
    {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (s : Finset α) (K : α → Matrix ι' ι ℂ)
    (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) :
    smoothMinEntropy ε p ρ ≤
      smoothMinEntropy ε p (fun x => ∑ j ∈ s, K j * ρ x * (K j)ᴴ) := by
  refine csSup_le ⟨_, condMinEntropy_mem_smoothMinEntropySet hε p hρ⟩ ?_
  rintro h ⟨p', ρ', hρ', hd, rfl⟩
  have hKρ' : ∀ x, IsDensityMatrix (∑ j ∈ s, K j * ρ' x * (K j)ᴴ) :=
    fun x => isDensityMatrix_kraus s K hK (hρ' x)
  have hd' : traceDistance (classicalQuantumState p (fun x => ∑ j ∈ s, K j * ρ x * (K j)ᴴ))
      (classicalQuantumState p' (fun x => ∑ j ∈ s, K j * ρ' x * (K j)ᴴ)) ≤ ε := by
    rw [traceDistance_classicalQuantumState] at hd ⊢
    refine (Finset.sum_le_sum fun x _ => ?_).trans hd
    rw [← kraus_smul, ← kraus_smul]
    exact traceDistance_kraus_le s K hK _ _
  exact (condMinEntropy_le_krausApply p' hρ' s K hK).trans
    (condMinEntropy_le_smoothMinEntropy_of_traceDistance_le hKρ' hd')

/-- **Smooth chain rule for deterministic classical leakage**: revealing `f : X → Z` reduces
ε-smooth min-entropy by at most `log₂ |Z|` without increasing the smoothing parameter `ε`. -/
theorem smoothMinEntropy_leakage_ge {Z : Type*} [Fintype Z] [DecidableEq Z]
    {ε : ℝ} (hε : 0 ≤ ε) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (f : X → Z) :
    smoothMinEntropy ε p ρ - Real.logb 2 (Fintype.card Z) ≤
      smoothMinEntropy ε p (leakState f ρ) := by
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_, condMinEntropy_mem_smoothMinEntropySet hε p hρ⟩ ?_
  rintro h ⟨p', ρ', hρ', hd, rfl⟩
  rw [← sub_le_iff_le_add]
  have hd_leak : traceDistance (classicalQuantumState p (leakState f ρ))
      (classicalQuantumState p' (leakState f ρ')) ≤ ε := by
    rw [traceDistance_classicalQuantumState] at hd ⊢
    have hterm (x : X) : traceDistance ((p x).toReal • leakState f ρ x)
        ((p' x).toReal • leakState f ρ' x) =
        traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
      have h1 (r : ℝ) (M : Matrix ι ι ℂ) :
          r • (M ⊗ₖ pureState (ket (f x))) = (r • M) ⊗ₖ pureState (ket (f x)) := by
        ext ⟨i, z₁⟩ ⟨j, z₂⟩
        simp only [Matrix.smul_apply, kroneckerMap_apply, Complex.real_smul, mul_assoc]
      simp only [leakState, h1]
      exact traceDistance_kronecker_pureState_ket _ _ (f x)
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    exact hd
  exact (condMinEntropy_leakage_ge p' hρ' f).trans
    (le_csSup (bddAbove_smoothMinEntropySet ε p (leakState f ρ))
      ⟨p', leakState f ρ', isDensityMatrix_leakState f hρ', hd_leak, rfl⟩)

end SmoothMinEntropy

/-! ### Inline boundary and non-commuting witnesses -/

/-- Witness: uniform independent classical–quantum state on `Fin 4` has `H_min = 2`. -/
private example :
    condMinEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin 4))
      (fun _ => pureState (ket (0 : Fin 2))) = 2 := by
  rw [condMinEntropy_const _ (isDensityMatrix_pureState (norm_ket (0 : Fin 2))),
    Cslib.Probability.PMF.minEntropy_uniformOfFintype, Fintype.card_fin]
  have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  norm_num

/-- Witness: non-commuting qubit side information (`|0⟩⟨0|` vs `|+⟩⟨+|` on a uniform bit) has
optimal guessing probability at least `3 / 4 > 1 / 2` (and hence `H_min < 1`), witnessed by the
computational-basis measurement. -/
private example :
    let p : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
    let ρ : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
      fun b => if b then (1 / 2 : ℝ) • pureState (WithLp.toLp 2 ![(1 : ℂ), 1])
        else pureState (ket (0 : Fin 2))
    (3 / 4 : ℝ) ≤ guessingProb p ρ ∧ condMinEntropy p ρ < 1 := by
  intro p ρ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hρ_dm : ∀ b, IsDensityMatrix (ρ b) := fun b => by
    cases b
    · exact isDensityMatrix_pureState (norm_ket (0 : Fin 2))
    · refine ⟨(posSemidef_pureState _).smul (by norm_num), ?_⟩
      simp only [ρ, ite_true, Matrix.trace_smul, trace_pureState, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
      norm_num
  have hp : ∀ b : Bool, (p b).toReal = 1 / 2 := fun _ => by
    simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  let M : POVM Bool (Fin 2) :=
    { effect b := pureState (ket (if b then (1 : Fin 2) else 0))
      posSemidef b := posSemidef_pureState _
      sum_effect := by
        rw [Fintype.sum_bool]
        ext i j
        revert i j
        simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.one_apply, pureState_apply,
          ket_apply, h01, h01.symm, Bool.false_eq_true, ite_true, ite_false, star_zero, star_one,
          mul_zero, mul_one, add_zero, zero_add, and_self] }
  have hge : (3 / 4 : ℝ) ≤ guessingProb p ρ := by
    have hM : guessingProbOf p ρ M = 3 / 4 := by
      simp only [guessingProbOf, Fintype.sum_bool, hp, M, POVM.densityProb, ρ, ite_true, ite_false,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
        pureState_apply, ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01, star_zero,
        star_one, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Complex.real_smul,
        Complex.add_re, Complex.ofReal_re, Complex.zero_re]
      norm_num
    exact hM ▸ guessingProbOf_le_guessingProb p hρ_dm M
  have hlt_one : condMinEntropy p ρ < 1 := by
    rw [condMinEntropy_eq_neg_logb_guessingProb p hρ_dm]
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by linarith : (1 / 2 : ℝ) < guessingProb p ρ)
    have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    linarith
  exact ⟨hge, hlt_one⟩

/-- Witness: non-commuting qubit side information (`|0⟩⟨0|` vs `|+⟩⟨+|` on a uniform bit) has
optimal guessing probability at most `15 / 17 < 1` (and hence `0 < H_min`), witnessed by an
explicit rational density matrix `σ`. -/
private example :
    let p : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
    let ρ : Bool → Matrix (Fin 2) (Fin 2) ℂ :=
      fun b => if b then (1 / 2 : ℝ) • pureState (WithLp.toLp 2 ![(1 : ℂ), 1])
        else pureState (ket (0 : Fin 2))
    guessingProb p ρ ≤ 15 / 17 ∧ 0 < condMinEntropy p ρ := by
  intro p ρ
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hρ_dm : ∀ b, IsDensityMatrix (ρ b) := fun b => by
    cases b
    · exact isDensityMatrix_pureState (norm_ket (0 : Fin 2))
    · refine ⟨(posSemidef_pureState _).smul (by norm_num), ?_⟩
      simp only [ρ, ite_true, Matrix.trace_smul, trace_pureState, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
      norm_num
  have hp : ∀ b : Bool, (p b).toReal = 1 / 2 := fun _ => by
    simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  let σ : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 30 : ℝ) • pureState (WithLp.toLp 2 ![(2 : ℂ), 3]) +
      (17 / 30 : ℝ) • pureState (ket (0 : Fin 2))
  have hσ_dm : IsDensityMatrix σ := by
    refine ⟨((posSemidef_pureState _).smul (by norm_num)).add
      ((posSemidef_pureState _).smul (by norm_num)), ?_⟩
    simp only [σ, Matrix.trace_add, Matrix.trace_smul, trace_pureState, norm_ket,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul]
    norm_num
  have hlog : -Real.logb 2 (15 / 17 : ℝ) ≤ condMinEntropy p ρ := by
    rw [le_condMinEntropy_iff p hρ_dm, neg_neg,
      Real.rpow_logb two_pos (by norm_num) (by norm_num : (0 : ℝ) < 15 / 17)]
    refine ⟨σ, hσ_dm, fun b => ?_⟩
    rw [hp b, Matrix.le_iff]
    cases b
    · have heq : (15 / 17 : ℝ) • σ - (1 / 2 : ℝ) • ρ false =
          (1 / 34 : ℝ) • pureState (WithLp.toLp 2 ![(2 : ℂ), 3]) := by
        ext i j
        revert i j
        simp only [Fin.forall_fin_two, σ, ρ, ite_false, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, pureState_apply, ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h01.symm, ite_true, star_zero, star_one, star_ofNat, Complex.real_smul]
        norm_num
      exact heq ▸ (posSemidef_pureState _).smul (by norm_num)
    · have heq : (15 / 17 : ℝ) • σ - (1 / 2 : ℝ) • ρ true =
          (1 / 68 : ℝ) • pureState (WithLp.toLp 2 ![(5 : ℂ), -1]) := by
        ext i j
        revert i j
        simp only [Fin.forall_fin_two, σ, ρ, ite_true, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, pureState_apply, ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          h01.symm, ite_false, star_zero, star_one, star_neg, star_ofNat, Complex.real_smul]
        norm_num
      exact heq ▸ (posSemidef_pureState _).smul (by norm_num)
  refine ⟨?_, by
    linarith [Real.logb_neg (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 15 / 17) (by norm_num)]⟩
  rw [guessingProb_eq_rpow_neg_condMinEntropy p hρ_dm]
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hlog)
  rwa [neg_neg, Real.rpow_logb two_pos (by norm_num) (by norm_num : (0 : ℝ) < 15 / 17)] at hpow

end Cslib.Crypto.Quantum.Information
