/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
public import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Data processing and Helstrom characterization for trace distance

For quantum states `ρ, σ` on `ℂ^ι`, `Cslib.Quantum.traceDistance ρ σ = (ρ - σ).traceNorm / 2`
(`CslibFrontier/Foundations/Quantum/DensityMatrix/FidelityTraceDistance.lean`) generalizes classical
total variation distance. Using `Matrix.traceNorm_eq_max_re_trace`
(`CslibFrontier/Foundations/LinearAlgebra/Matrix/PolarDecomposition.lean`), this file proves:

* **Norm and metric laws** (`Matrix.traceNorm_add_le`, `Matrix.traceNorm_smul`,
  `Cslib.Quantum.traceDistance_triangle`, `Cslib.Quantum.traceDistance_sum_smul_le`): `traceNorm`
  is a norm on matrices (nonnegative and zero only at zero by `Matrix.traceNorm_nonneg` and
  `Matrix.traceNorm_eq_zero_iff`, homogeneous, subadditive), making
  `traceDistance` a `[0, 1]`-valued metric on density matrices that is jointly convex in mixtures.
* **Data-processing inequality under CPTP maps** (`Cslib.Quantum.traceDistance_densityConj`,
  `Cslib.Quantum.traceDistance_partialTraceRight_le`, `Cslib.Quantum.traceDistance_kraus_le`):
  conjugation by any rectangular isometry `V` (`Vᴴ * V = 1`) preserves `traceNorm` and
  `traceDistance` exactly, partial trace over either factor contracts `traceNorm` and
  `traceDistance`, and Stinespring dilation yields contractivity under arbitrary CPTP Kraus
  families `{Kⱼ}_{j ∈ s}` with `∑_{j ∈ s} Kⱼᴴ Kⱼ = 1`.
* **Variational characterization and Holevo–Helstrom theorem**
  (`Matrix.re_trace_mul_le_half_re_trace_add_traceNorm`,
  `Matrix.IsHermitian.nonnegProj`, `Matrix.IsHermitian.re_trace_nonnegProj_mul`,
  `Cslib.Quantum.re_trace_mul_sub_le_traceDistance`,
  `Cslib.Quantum.re_trace_nonnegProj_mul_sub`,
  `Cslib.Quantum.POVM.half_sum_abs_densityProb_sub_le_traceDistance`,
  `Cslib.Quantum.helstromPOVM`, `Cslib.Quantum.isProjective_helstromPOVM`,
  `Cslib.Quantum.helstromPOVM_half_sum_abs_densityProb_sub`,
  `Cslib.Quantum.helstrom_weighted_success_le`, `Cslib.Quantum.helstromPOVM_weighted_success`,
  `Cslib.Quantum.helstrom_success_le`, `Cslib.Quantum.helstromPOVM_success`,
  [Watrous][Watrous2018], §1.1, §3.1, Theorem 3.4; [de Wolf][deWolf2019], Chapter 15): for every
  effect `0 ≤ E ≤ 1` and square matrix `A`, `re Tr(E A) ≤ (re Tr A + ‖A‖₁) / 2`, attained for
  Hermitian `A` by its nonnegative-eigenspace projector `hA.nonnegProj`. For every finite-outcome
  `M : POVM A ι`, the classical total variation distance
  `½ ∑_a |M.densityProb ρ a - M.densityProb σ a|` between outcome distributions is at most
  `traceDistance ρ σ`. For density matrices `ρ, σ` and any real prior `p` (in particular
  `p ∈ [0, 1]`), every two-outcome POVM has discrimination probability at most
  `½ + ½ ‖p • ρ - (1 - p) • σ‖₁`, attained by the projective measurement `helstromPOVM` of
  `p • ρ - (1 - p) • σ`; at `p = ½` this specializes to `½ + ½ traceDistance ρ σ`.

## Main definitions

* `Matrix.IsHermitian.nonnegProj`: the orthogonal projector onto the nonnegative eigenspace of a
  Hermitian matrix.
* `Cslib.Quantum.helstromObservable`: the `±1` spectral sign observable of a Hermitian matrix.
* `Cslib.Quantum.helstromPOVM`: the two-outcome projective Helstrom measurement of a Hermitian
  matrix.

## Main results

* `Matrix.traceNorm_smul`, `Matrix.traceNorm_add_le`: homogeneity and subadditivity of
  `Matrix.traceNorm`.
* `Matrix.traceNorm_isometry_conj`: `(V * A * Vᴴ).traceNorm = A.traceNorm` when `Vᴴ * V = 1`.
* `Matrix.IsHermitian.traceNorm_eq_sum_abs_eigenvalues`: for Hermitian `H`, `H.traceNorm` is the sum
  of absolute eigenvalues.
* `Matrix.re_trace_mul_le_half_re_trace_add_traceNorm`,
  `Matrix.IsHermitian.re_trace_nonnegProj_mul`: variational upper bound over effects `0 ≤ E ≤ 1`
  and attainment by the nonnegative-eigenspace projector for Hermitian matrices.
* `Cslib.Quantum.traceDistance_eq_zero_iff`, `Cslib.Quantum.traceDistance_comm`,
  `Cslib.Quantum.traceDistance_triangle`, `Cslib.Quantum.traceDistance_le_one`,
  `Cslib.Quantum.traceDistance_sum_smul_le`, `Cslib.Quantum.traceDistance_blockDiagonal`: metric,
  joint-convexity, and block-diagonal decomposition laws for `traceDistance`.
* `Cslib.Quantum.traceDistance_densityConj`, `Cslib.Quantum.traceDistance_conj_unitary`,
  `Cslib.Quantum.traceDistance_submatrix_equiv`, `Cslib.Quantum.traceDistance_partialTraceRight_le`,
  `Cslib.Quantum.traceDistance_partialTraceLeft_le`, `Cslib.Quantum.traceDistance_kraus_le`:
  invariance under rectangular isometries, unitaries, and index relabelings, and data processing
  under partial trace and CPTP Kraus channels.
* `Cslib.Quantum.re_trace_mul_sub_le_traceDistance`, `Cslib.Quantum.re_trace_nonnegProj_mul_sub`:
  variational characterization of `traceDistance` as the maximum of `re Tr(E (ρ - σ))` over
  effects `0 ≤ E ≤ 1`.
* `Cslib.Quantum.POVM.half_sum_abs_densityProb_sub_le_traceDistance`,
  `Cslib.Quantum.helstromPOVM_half_sum_abs_densityProb_sub`,
  `Cslib.Quantum.isProjective_helstromPOVM`,
  `Cslib.Quantum.helstrom_weighted_success_le`, `Cslib.Quantum.helstromPOVM_weighted_success`,
  `Cslib.Quantum.helstrom_success_le`, `Cslib.Quantum.helstromPOVM_success`: operational POVM
  characterization of `traceDistance` and the arbitrary- and equal-prior Holevo–Helstrom theorem.

## References

* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Norm, isometric invariance, and spectral formula for `Matrix.traceNorm` -/

namespace Matrix

section TraceNorm

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- Negation preserves the trace norm. -/
@[simp] theorem traceNorm_neg [DecidableEq n] (A : Matrix m n ℂ) :
    (-A).traceNorm = A.traceNorm := by
  unfold traceNorm
  rw [conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- The trace norm is absolutely homogeneous under complex scalar multiplication. -/
theorem traceNorm_smul [DecidableEq n] (c : ℂ) (A : Matrix m n ℂ) :
    (c • A).traceNorm = ‖c‖ * A.traceNorm := by
  unfold traceNorm
  let H := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hgram : (c • A)ᴴ * (c • A) = (‖c‖ ^ 2 : ℝ) • (Aᴴ * A) := by
    ext i j
    simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.star_def, Complex.ofReal_pow]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsqrt : CFC.sqrt ((c • A)ᴴ * (c • A)) = ‖c‖ • H := by
    rw [hgram]
    apply CFC.sqrt_unique _ (hH.smul (norm_nonneg c)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    congr 1
    exact CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  rw [hsqrt, trace_smul, Complex.smul_re, smul_eq_mul]

/-- **Triangle inequality for the trace norm** of square matrices. -/
theorem traceNorm_add_le [DecidableEq n] (A B : Matrix n n ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  obtain ⟨U, hU, hAB, _⟩ := traceNorm_eq_max_re_trace (A + B)
  have hA := re_trace_conjTranspose_mul_le_traceNorm A U hU
  have hB := re_trace_conjTranspose_mul_le_traceNorm B U hU
  rw [Matrix.mul_add, trace_add, Complex.add_re] at hAB
  linarith

/-- Left-multiplying by a rectangular isometry `V` (`Vᴴ * V = 1`) preserves the trace norm. -/
theorem traceNorm_isometry_mul [DecidableEq m] [DecidableEq n] {V : Matrix p m ℂ}
    (hV : Vᴴ * V = 1) (A : Matrix m n ℂ) :
    (V * A).traceNorm = A.traceNorm := by
  unfold traceNorm
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V A, hV, Matrix.one_mul]

/-- Conjugating a square matrix by a rectangular isometry `V` (`Vᴴ * V = 1`) preserves the trace
norm. -/
theorem traceNorm_isometry_conj [DecidableEq m] [DecidableEq p] {V : Matrix p m ℂ}
    (hV : Vᴴ * V = 1) (A : Matrix m m ℂ) :
    (V * A * Vᴴ).traceNorm = A.traceNorm := by
  calc
    (V * A * Vᴴ).traceNorm = (V * A * Vᴴ)ᴴ.traceNorm := (traceNorm_conjTranspose _).symm
    _ = (V * (V * A)ᴴ).traceNorm := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    _ = (V * A)ᴴ.traceNorm := traceNorm_isometry_mul hV (V * A)ᴴ
    _ = (V * A).traceNorm := traceNorm_conjTranspose _
    _ = A.traceNorm := traceNorm_isometry_mul hV A

/-- The trace norm of a Hermitian matrix is the sum of the absolute values of its eigenvalues. -/
theorem IsHermitian.traceNorm_eq_sum_abs_eigenvalues [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : H.traceNorm = ∑ i : n, |hH.eigenvalues i| := by
  unfold traceNorm
  change (CFC.abs H).trace.re = _
  rw [CFC.abs_eq_cfc_norm H hH.isSelfAdjoint]
  exact hH.re_trace_cfc fun x => |x|

/-- Orthogonal projector onto the nonnegative eigenspace (`λ ≥ 0`) of a Hermitian matrix `A`.
Its trace pairing with `A` attains `(re Tr A + ‖A‖₁) / 2`
(`Matrix.IsHermitian.re_trace_nonnegProj_mul`). -/
@[expose] noncomputable def IsHermitian.nonnegProj [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (diagonal fun i : n => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else 0)

private theorem IsHermitian.nonnegProj_eq_cfc [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    hA.nonnegProj = cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0) A := by
  rw [hA.cfc_eq, IsHermitian.cfc, IsHermitian.nonnegProj]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [hi]
  · simp [hij]

/-- The nonnegative-eigenspace projector of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.isHermitian_nonnegProj [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : hA.nonnegProj.IsHermitian := by
  rw [hA.nonnegProj_eq_cfc]
  exact isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ A)

/-- The nonnegative-eigenspace projector of a Hermitian matrix is idempotent. -/
theorem IsHermitian.nonnegProj_mul_self [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : hA.nonnegProj * hA.nonnegProj = hA.nonnegProj := by
  unfold IsHermitian.nonnegProj
  rw [← map_mul, diagonal_mul_diagonal]
  congr 2
  funext i
  by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [hi]

/-- The nonnegative-eigenspace projector is positive semidefinite (`0 ≤ P`). -/
theorem IsHermitian.nonnegProj_nonneg [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : 0 ≤ hA.nonnegProj := by
  rw [hA.nonnegProj_eq_cfc, ← cfc_zero ℝ A]
  exact hA.cfc_le_cfc_iff.mpr fun i => by split_ifs <;> norm_num

/-- The nonnegative-eigenspace projector is bounded above by the identity (`P ≤ 1`). -/
theorem IsHermitian.nonnegProj_le_one [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : hA.nonnegProj ≤ 1 := by
  rw [hA.nonnegProj_eq_cfc, ← cfc_const_one ℝ A (ha := hA.isSelfAdjoint)]
  exact hA.cfc_le_cfc_iff.mpr fun i => by split_ifs <;> norm_num

/-- **Variational attainment for the trace norm** ([Watrous][Watrous2018], §1.1 / §3.1): for any
Hermitian matrix `A`, the nonnegative-eigenspace projector `hA.nonnegProj` attains
`re Tr(P A) = (re Tr A + ‖A‖₁) / 2`. -/
theorem IsHermitian.re_trace_nonnegProj_mul [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) :
    (hA.nonnegProj * A).trace.re = (A.trace.re + A.traceNorm) / 2 := by
  have hcont : ContinuousOn (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0) (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hmul : hA.nonnegProj * A = cfc (fun x : ℝ => (if 0 ≤ x then (1 : ℝ) else 0) * x) A := by
    calc
      hA.nonnegProj * A
        = cfc (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0) A * cfc (fun x : ℝ => x) A := by
            rw [hA.nonnegProj_eq_cfc, cfc_id' ℝ A (ha := hA.isSelfAdjoint)]
      _ = cfc (fun x : ℝ => (if 0 ≤ x then (1 : ℝ) else 0) * x) A :=
            (cfc_mul (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else 0) (fun x : ℝ => x) A hcont
              continuousOn_id).symm
  have htr : A.trace.re = ∑ i : n, hA.eigenvalues i := by
    have h := hA.re_trace_cfc (fun x : ℝ => x)
    rw [cfc_id' ℝ A (ha := hA.isSelfAdjoint)] at h
    exact h
  have hre : (hA.nonnegProj * A).trace.re =
      ∑ i : n, (if 0 ≤ hA.eigenvalues i then (1 : ℝ) else 0) * hA.eigenvalues i := by
    rw [hmul]
    exact hA.re_trace_cfc (fun x : ℝ => (if 0 ≤ x then (1 : ℝ) else 0) * x)
  rw [hre, htr, hA.traceNorm_eq_sum_abs_eigenvalues, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 0 ≤ hA.eigenvalues i
  · simp only [hi, ↓reduceIte, one_mul, abs_of_nonneg hi]
    ring
  · have hlt : hA.eigenvalues i < 0 := lt_of_not_ge hi
    simp only [hi, ↓reduceIte, zero_mul, abs_of_neg hlt]
    ring

end TraceNorm

end Matrix

namespace Cslib.Quantum

open Matrix Finset

/-! ### Metric and joint-convexity laws for `traceDistance` -/

section MetricAndConvexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trace distance is nonnegative. -/
theorem traceDistance_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ traceDistance ρ σ :=
  div_nonneg (traceNorm_nonneg _) (by norm_num)

/-- Trace distance from a matrix to itself is zero. -/
@[simp] theorem traceDistance_self (ρ : Matrix ι ι ℂ) : traceDistance ρ ρ = 0 := by
  simp [traceDistance]

/-- Trace distance vanishes if and only if the two matrices are equal. -/
theorem traceDistance_eq_zero_iff (ρ σ : Matrix ι ι ℂ) :
    traceDistance ρ σ = 0 ↔ ρ = σ := by
  rw [traceDistance, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false, traceNorm_eq_zero_iff, sub_eq_zero]

/-- Trace distance is symmetric. -/
theorem traceDistance_comm (ρ σ : Matrix ι ι ℂ) :
    traceDistance ρ σ = traceDistance σ ρ := by
  unfold traceDistance
  rw [← neg_sub σ ρ, traceNorm_neg]

/-- **Triangle inequality** for trace distance. -/
theorem traceDistance_triangle (ρ τ σ : Matrix ι ι ℂ) :
    traceDistance ρ σ ≤ traceDistance ρ τ + traceDistance τ σ := by
  unfold traceDistance
  have hsub : ρ - σ = (ρ - τ) + (τ - σ) := by abel
  have h := traceNorm_add_le (ρ - τ) (τ - σ)
  rw [← hsub] at h
  linarith

/-- Trace distance between any two density matrices is at most `1`. -/
theorem traceDistance_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    traceDistance ρ σ ≤ 1 := by
  have hub := traceDistance_le_sqrt_one_sub_rootFidelity_sq hρ hσ
  have hsq : 1 - rootFidelity ρ σ ^ 2 ≤ 1 := by linarith [sq_nonneg (rootFidelity ρ σ)]
  exact hub.trans (Real.sqrt_le_one.mpr hsq)

private theorem traceNorm_finset_sum_le {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ x ∈ s, f x).traceNorm ≤ ∑ x ∈ s, (f x).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- **Joint convexity (sublinearity) of trace distance** over nonnegative real mixtures. -/
theorem traceDistance_sum_smul_le {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (ρ σ : α → Matrix ι ι ℂ) :
    traceDistance (∑ x ∈ s, (p x : ℂ) • ρ x) (∑ x ∈ s, (p x : ℂ) • σ x) ≤
      ∑ x ∈ s, p x * traceDistance (ρ x) (σ x) := by
  unfold traceDistance
  rw [← Finset.sum_sub_distrib]
  have hrew : (∑ x ∈ s, ((p x : ℂ) • ρ x - (p x : ℂ) • σ x)) =
      ∑ x ∈ s, (p x : ℂ) • (ρ x - σ x) :=
    Finset.sum_congr rfl fun x _ => (smul_sub (p x : ℂ) (ρ x) (σ x)).symm
  rw [hrew]
  have hsum := traceNorm_finset_sum_le s (fun x => (p x : ℂ) • (ρ x - σ x))
  have hterm : (∑ x ∈ s, ((p x : ℂ) • (ρ x - σ x)).traceNorm) =
      ∑ x ∈ s, p x * (ρ x - σ x).traceNorm := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [traceNorm_smul, Complex.norm_of_nonneg (hp x hx)]
  rw [hterm] at hsum
  have hdiv : (∑ x ∈ s, p x * ((ρ x - σ x).traceNorm / 2)) =
      (∑ x ∈ s, p x * (ρ x - σ x).traceNorm) / 2 := by sum_ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right hsum (by norm_num)

/-- The trace norm of a block-diagonal matrix is the sum of the trace norms of its blocks. -/
private theorem traceNorm_blockDiagonal {X : Type*} [Fintype X] [DecidableEq X]
    (A : X → Matrix ι ι ℂ) :
    (Matrix.blockDiagonal A).traceNorm = ∑ x, (A x).traceNorm := by
  unfold Matrix.traceNorm
  have hgram : (Matrix.blockDiagonal A)ᴴ * Matrix.blockDiagonal A =
      Matrix.blockDiagonal fun x => (A x)ᴴ * A x := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
  let B (x : X) : Matrix ι ι ℂ := CFC.sqrt ((A x)ᴴ * A x)
  have hB_psd (x : X) : (B x).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hB_sq (x : X) : B x * B x = (A x)ᴴ * A x :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self (A x)).nonneg
  have hsqrt : CFC.sqrt (Matrix.blockDiagonal fun x => (A x)ᴴ * A x) =
      Matrix.blockDiagonal B := by
    refine CFC.sqrt_unique (b := Matrix.blockDiagonal B) ?_
      (Matrix.posSemidef_blockDiagonal hB_psd).nonneg
    rw [← Matrix.blockDiagonal_mul B B]
    exact congrArg Matrix.blockDiagonal (funext hB_sq)
  rw [hgram, hsqrt, Matrix.trace_blockDiagonal, Complex.re_sum]

/-- The trace distance between two block-diagonal matrices is the sum of blockwise trace
distances. -/
@[simp, scoped grind =]
theorem traceDistance_blockDiagonal {X : Type*} [Fintype X] [DecidableEq X]
    (A B : X → Matrix ι ι ℂ) :
    traceDistance (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) =
      ∑ x, traceDistance (A x) (B x) := by
  unfold traceDistance
  rw [← Matrix.blockDiagonal_sub, traceNorm_blockDiagonal, Finset.sum_div]
  rfl

end MetricAndConvexity

/-! ### Data-processing inequality under isometries, partial trace, and CPTP Kraus channels -/

section DataProcessing

/-- Conjugation `densityConj V` by a rectangular isometry `V` (`Vᴴ * V = 1`) preserves trace
distance exactly. -/
theorem traceDistance_densityConj {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {V : Matrix ι' ι ℂ} (hV : Vᴴ * V = 1)
    (ρ σ : Matrix ι ι ℂ) :
    traceDistance (densityConj V ρ) (densityConj V σ) = traceDistance ρ σ := by
  unfold traceDistance
  rw [← map_sub, densityConj_apply, traceNorm_isometry_conj hV]

/-- Unitary evolution preserves trace distance. -/
theorem traceDistance_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (U * ρ * Uᴴ) (U * σ * Uᴴ) = traceDistance ρ σ := by
  have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  simpa only [densityConj_apply] using traceDistance_densityConj hUU ρ σ

/-- Relabeling both matrix coordinates by an equivalence preserves trace distance. -/
@[simp, scoped grind =]
theorem traceDistance_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (ρ.submatrix e e) (σ.submatrix e e) = traceDistance ρ σ := by
  let V : Matrix κ ι ℂ := Matrix.of fun k i => if e k = i then (1 : ℂ) else 0
  have hV : Vᴴ * V = 1 := by
    ext i j
    simp [V, Matrix.mul_apply, Matrix.one_apply, ← e.eq_symm_apply, eq_comm]
  have hconj (M : Matrix ι ι ℂ) : densityConj V M = M.submatrix e e := by
    ext k l
    simp [densityConj_apply, V, Matrix.mul_apply, eq_comm]
  rw [← hconj ρ, ← hconj σ]
  exact traceDistance_densityConj hV ρ σ

/-- Tracing out the second register cannot increase the trace norm. -/
theorem traceNorm_partialTraceRight_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Δ : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceRight Δ).traceNorm ≤ Δ.traceNorm := by
  obtain ⟨U, hU, hval, _⟩ := traceNorm_eq_max_re_trace (partialTraceRight Δ)
  let W : Matrix (ι × κ) (ι × κ) ℂ := U ⊗ₖ (1 : Matrix κ κ ℂ)
  have hW : W ∈ unitaryGroup (ι × κ) ℂ := kronecker_mem_unitary hU (one_mem _)
  have htr : (Wᴴ * Δ).trace = (Uᴴ * partialTraceRight Δ).trace := by
    dsimp only [W]
    rw [conjTranspose_kronecker, conjTranspose_one, trace_kronecker_one_mul]
  have hub := re_trace_conjTranspose_mul_le_traceNorm Δ W hW
  rw [htr] at hub
  linarith

/-- Tracing out the first register cannot increase the trace norm. -/
theorem traceNorm_partialTraceLeft_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Δ : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeft Δ).traceNorm ≤ Δ.traceNorm := by
  obtain ⟨U, hU, hval, _⟩ := traceNorm_eq_max_re_trace (partialTraceLeft Δ)
  let W : Matrix (ι × κ) (ι × κ) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ U
  have hW : W ∈ unitaryGroup (ι × κ) ℂ := kronecker_mem_unitary (one_mem _) hU
  have htr : (Wᴴ * Δ).trace = (Uᴴ * partialTraceLeft Δ).trace := by
    sum_ring [W, conjTranspose_kronecker, conjTranspose_one, Matrix.trace, diag_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      partialTraceLeft_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hub := re_trace_conjTranspose_mul_le_traceNorm Δ W hW
  rw [htr] at hub
  linarith

/-- **Data processing of trace distance under right partial trace**: discarding the second
register cannot increase trace distance. -/
theorem traceDistance_partialTraceRight_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) :
    traceDistance (partialTraceRight ρ) (partialTraceRight σ) ≤ traceDistance ρ σ := by
  unfold traceDistance
  have hsub : partialTraceRight ρ - partialTraceRight σ = partialTraceRight (ρ - σ) := by
    ext i j
    simp [Finset.sum_sub_distrib]
  rw [hsub]
  exact div_le_div_of_nonneg_right (traceNorm_partialTraceRight_le (ρ - σ)) (by norm_num)

/-- **Data processing of trace distance under left partial trace**: discarding the first
register cannot increase trace distance. -/
theorem traceDistance_partialTraceLeft_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) :
    traceDistance (partialTraceLeft ρ) (partialTraceLeft σ) ≤ traceDistance ρ σ := by
  unfold traceDistance
  have hsub : partialTraceLeft ρ - partialTraceLeft σ = partialTraceLeft (ρ - σ) := by
    ext k k'
    simp [Finset.sum_sub_distrib]
  rw [hsub]
  exact div_le_div_of_nonneg_right (traceNorm_partialTraceLeft_le (ρ - σ)) (by norm_num)

/-- **Contractivity of trace norm under CPTP Kraus maps**: for any finite family `{Kⱼ}_{j ∈ s}`
with `∑_{j ∈ s} Kⱼᴴ Kⱼ = 1` and any square matrix `Δ`, `(∑_{j ∈ s} Kⱼ Δ Kⱼᴴ).traceNorm ≤
Δ.traceNorm`. -/
theorem traceNorm_kraus_le {ι ι' α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (s : Finset α) (K : α → Matrix ι' ι ℂ)
    (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) (Δ : Matrix ι ι ℂ) :
    (∑ j ∈ s, K j * Δ * (K j)ᴴ).traceNorm ≤ Δ.traceNorm := by
  classical
  let V : Matrix (ι' × ↥s) ι ℂ := fun ⟨p, j⟩ i => K j.val p i
  have hV : Vᴴ * V = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, ← hK, Matrix.sum_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply]
    sum_ring [V, Fintype.sum_prod_type, ← Finset.sum_coe_sort s]
  have hpt : partialTraceRight (V * Δ * Vᴴ) = ∑ j ∈ s, K j * Δ * (K j)ᴴ := by
    ext p₁ p₂
    rw [partialTraceRight_apply, ← Finset.sum_coe_sort s, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, conjTranspose_apply]
    rfl
  rw [← hpt, ← traceNorm_isometry_conj hV Δ]
  exact traceNorm_partialTraceRight_le (V * Δ * Vᴴ)

/-- **Data-processing inequality for trace distance under CPTP Kraus channels**: for any finite
family `{Kⱼ}_{j ∈ s}` with `∑_{j ∈ s} Kⱼᴴ Kⱼ = 1` and any matrices `ρ, σ`,
`traceDistance (∑_{j ∈ s} Kⱼ ρ Kⱼᴴ) (∑_{j ∈ s} Kⱼ σ Kⱼᴴ) ≤ traceDistance ρ σ`. -/
theorem traceDistance_kraus_le {ι ι' α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (s : Finset α) (K : α → Matrix ι' ι ℂ)
    (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (∑ j ∈ s, K j * ρ * (K j)ᴴ) (∑ j ∈ s, K j * σ * (K j)ᴴ) ≤
      traceDistance ρ σ := by
  unfold traceDistance
  have hsub : (∑ j ∈ s, K j * ρ * (K j)ᴴ) - (∑ j ∈ s, K j * σ * (K j)ᴴ) =
      ∑ j ∈ s, K j * (ρ - σ) * (K j)ᴴ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact div_le_div_of_nonneg_right (traceNorm_kraus_le s K hK (ρ - σ)) (by norm_num)

end DataProcessing

/-! ### Operational POVM characterization and the Holevo–Helstrom theorem -/

section Helstrom

variable {A ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- **POVM distinguishability bound**: for every finite-outcome `M : POVM A ι` and matrices `ρ, σ`,
half the `ℓ₁` (total variation) distance between `M.densityProb ρ` and `M.densityProb σ` is at
most `traceDistance ρ σ`. -/
theorem POVM.half_sum_abs_densityProb_sub_le_traceDistance (M : POVM A ι)
    (ρ σ : Matrix ι ι ℂ) :
    (1 / 2 : ℝ) * ∑ a : A, |M.densityProb ρ a - M.densityProb σ a| ≤ traceDistance ρ σ := by
  let Δ := ρ - σ
  let H := CFC.sqrt (Δᴴ * Δ)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hH_herm : Hᴴ = H := hH_psd.isHermitian.eq
  obtain ⟨U, hU, hUH⟩ := Δ.exists_unitary_polar
  let Q := CFC.sqrt H
  have hQ_herm : Qᴴ = Q := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.eq
  have hQ2 : Q * Q = H := CFC.sqrt_mul_sqrt_self _ hH_psd.nonneg
  have hterm (a : A) :
      2 * |M.densityProb ρ a - M.densityProb σ a| ≤
        (M.effect a * H).trace.re + ((Uᴴ * M.effect a * U) * H).trace.re := by
    let E := M.effect a
    have hE_psd : E.PosSemidef := M.posSemidef a
    let P := CFC.sqrt E
    have hP_herm : Pᴴ = P := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian.eq
    have hP2 : P * P = E := CFC.sqrt_mul_sqrt_self _ hE_psd.nonneg
    let X := Q * P
    let Y := Q * Uᴴ * P
    have hXX : (X * Xᴴ).trace = (E * H).trace := by
      dsimp only [X]
      rw [conjTranspose_mul, hP_herm, hQ_herm, Matrix.mul_assoc, ← Matrix.mul_assoc P P Q, hP2,
        trace_mul_comm Q, Matrix.mul_assoc, hQ2]
    have hYY : (Y * Yᴴ).trace = ((Uᴴ * E * U) * H).trace := by
      dsimp only [Y]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP_herm, hQ_herm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP2, trace_mul_comm Q]
      simp only [Matrix.mul_assoc, hQ2]
    have hXY : (X * Yᴴ).trace = (E * Δ).trace := by
      dsimp only [X, Y]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP_herm, hQ_herm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P P, hP2, trace_mul_comm Q]
      simp only [Matrix.mul_assoc, hQ2]
      rw [show U * H = Δ from hUH]
    have hYX_re : (Y * Xᴴ).trace.re = (E * Δ).trace.re := by
      calc
        (Y * Xᴴ).trace.re = (star (Y * Xᴴ).trace).re := (Complex.conj_re _).symm
        _ = (Y * Xᴴ)ᴴ.trace.re := by rw [trace_conjTranspose]
        _ = (E * Δ).trace.re := by rw [conjTranspose_mul, conjTranspose_conjTranspose, hXY]
    have hdiff : M.densityProb ρ a - M.densityProb σ a = (E * Δ).trace.re := by
      simp only [POVM.densityProb, E, Δ, Matrix.mul_sub, trace_sub, Complex.sub_re]
    have hpos₁ := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (X - Y)).trace_nonneg).1
    have hpos₂ := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (X + Y)).trace_nonneg).1
    rw [conjTranspose_sub, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re, hXX, hYY, hXY, hYX_re] at hpos₁
    rw [conjTranspose_add, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add,
      Complex.add_re, Complex.add_re, Complex.add_re, hXX, hYY, hXY, hYX_re] at hpos₂
    rw [hdiff]
    rcases le_total 0 (E * Δ).trace.re with hge | hle
    · rw [abs_of_nonneg hge]; linarith
    · rw [abs_of_nonpos hle]; linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hsum₁ : (∑ a : A, (M.effect a * H).trace.re) = Δ.traceNorm := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, M.sum_effect, Matrix.one_mul]
    rfl
  have hsum₂ : (∑ a : A, ((Uᴴ * M.effect a * U) * H).trace.re) = Δ.traceNorm := by
    have hUU : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
      M.sum_effect, Matrix.mul_one, hUU, Matrix.one_mul]
    rfl
  rw [hsum₁, hsum₂] at hsum
  unfold traceDistance
  linarith

/-- For any POVM `M : POVM A ι`, outcome event `S : Finset A`, and density matrices `ρ, σ`, the
probability of observing an outcome in `S` differs between `ρ` and `σ` by at most
`traceDistance ρ σ`. -/
theorem POVM.abs_sum_densityProb_sub_le_traceDistance (M : POVM A ι) (S : Finset A)
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |(∑ a ∈ S, M.densityProb ρ a) - ∑ a ∈ S, M.densityProb σ a| ≤ traceDistance ρ σ := by
  classical
  let d (a : A) : ℝ := M.densityProb ρ a - M.densityProb σ a
  have hsum_zero : ∑ a : A, d a = 0 := by
    simp only [d, Finset.sum_sub_distrib, M.sum_densityProb, hρ.trace_eq_one, hσ.trace_eq_one,
      sub_self]
  have hsplit := Finset.sum_add_sum_compl S d
  rw [hsum_zero] at hsplit
  have hSc : ∑ a ∈ Sᶜ, d a = -∑ a ∈ S, d a := eq_neg_of_add_eq_zero_right hsplit
  have htri₁ : |∑ a ∈ S, d a| ≤ ∑ a ∈ S, |d a| := Finset.abs_sum_le_sum_abs d S
  have htri₂ : |∑ a ∈ S, d a| ≤ ∑ a ∈ Sᶜ, |d a| := by
    rw [← abs_neg, ← hSc]
    exact Finset.abs_sum_le_sum_abs d Sᶜ
  have htot : ∑ a ∈ S, |d a| + ∑ a ∈ Sᶜ, |d a| = ∑ a : A, |d a| :=
    Finset.sum_add_sum_compl S (fun a => |d a|)
  have hub := M.half_sum_abs_densityProb_sub_le_traceDistance ρ σ
  have hrew : (∑ a ∈ S, M.densityProb ρ a) - ∑ a ∈ S, M.densityProb σ a = ∑ a ∈ S, d a :=
    (Finset.sum_sub_distrib _ _).symm
  rw [hrew]
  linarith

/-- **Variational upper bound for the trace norm** ([Watrous][Watrous2018], §1.1 / §3.1): for any
square matrix `A` and any effect `0 ≤ E ≤ 1`, `re Tr(E A) ≤ (re Tr A + ‖A‖₁) / 2`. -/
theorem _root_.Matrix.re_trace_mul_le_half_re_trace_add_traceNorm {E : Matrix ι ι ℂ}
    (hE₀ : 0 ≤ E) (hE₁ : E ≤ 1) (A : Matrix ι ι ℂ) :
    (E * A).trace.re ≤ (A.trace.re + A.traceNorm) / 2 := by
  let M : POVM Bool ι :=
    { effect b := bif b then 1 - E else E
      posSemidef b := by
        cases b
        · exact Matrix.nonneg_iff_posSemidef.mp hE₀
        · exact Matrix.le_iff.mp hE₁
      sum_effect := by
        rw [Fintype.sum_bool]
        simp }
  have hub := M.half_sum_abs_densityProb_sub_le_traceDistance A 0
  rw [Fintype.sum_bool] at hub
  simp only [POVM.densityProb, M, Bool.cond_true, Bool.cond_false, Matrix.mul_zero, trace_zero,
    Complex.zero_re, sub_zero, traceDistance] at hub
  have hsum : ((1 - E) * A).trace.re + (E * A).trace.re = A.trace.re := by
    rw [← Complex.add_re, ← trace_add, ← add_mul, sub_add_cancel, Matrix.one_mul]
  linarith [le_abs_self (E * A).trace.re, neg_le_abs ((1 - E) * A).trace.re]

/-- **Variational upper bound for trace distance** ([Watrous][Watrous2018], §3.1): for any matrices
`ρ, σ` with equal real trace (in particular density matrices) and any effect `0 ≤ E ≤ 1`,
`re Tr(E (ρ - σ)) ≤ traceDistance ρ σ`. -/
theorem re_trace_mul_sub_le_traceDistance {E ρ σ : Matrix ι ι ℂ} (hE₀ : 0 ≤ E) (hE₁ : E ≤ 1)
    (htr : ρ.trace.re = σ.trace.re) :
    (E * (ρ - σ)).trace.re ≤ traceDistance ρ σ := by
  have h := Matrix.re_trace_mul_le_half_re_trace_add_traceNorm hE₀ hE₁ (ρ - σ)
  have hsub : (ρ - σ).trace.re = 0 := by rw [trace_sub, Complex.sub_re, htr, sub_self]
  rw [hsub, zero_add] at h
  exact h

/-- **Variational attainment for trace distance** ([Watrous][Watrous2018], §3.1): for matrices
`ρ, σ` with Hermitian difference and equal real trace (in particular density matrices), the
nonnegative-eigenspace projector of `ρ - σ` attains `re Tr(E (ρ - σ)) = traceDistance ρ σ`. -/
theorem re_trace_nonnegProj_mul_sub {ρ σ : Matrix ι ι ℂ} (hΔ : (ρ - σ).IsHermitian)
    (htr : ρ.trace.re = σ.trace.re) :
    (hΔ.nonnegProj * (ρ - σ)).trace.re = traceDistance ρ σ := by
  have hsub : (ρ - σ).trace.re = 0 := by rw [trace_sub, Complex.sub_re, htr, sub_self]
  rw [hΔ.re_trace_nonnegProj_mul, hsub, zero_add]
  rfl

/-- The `±1` spectral sign observable of a Hermitian matrix `A`, equal to `+1` on the nonnegative
eigenspace of `A` and `-1` on the negative eigenspace. -/
@[expose] noncomputable def helstromObservable {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
    (diagonal fun i : ι => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1)

/-- `helstromObservable` is Hermitian. -/
theorem isHermitian_helstromObservable {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (helstromObservable hA).IsHermitian := by
  unfold helstromObservable
  rw [Unitary.conjStarAlgAut_apply]
  change ((hA.eigenvectorUnitary : Matrix ι ι ℂ) * _ *
    ((hA.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ).IsHermitian
  have hdiag :
      (diagonal fun i : ι => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [hi]
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hdiag.eq,
    Matrix.mul_assoc]

/-- `helstromObservable` squares to the identity. -/
theorem helstromObservable_mul_self {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    helstromObservable hA * helstromObservable hA = 1 := by
  unfold helstromObservable
  rw [← map_mul]
  have hdiag : (diagonal fun i : ι => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1) *
      (diagonal fun i : ι => if 0 ≤ hA.eigenvalues i then (1 : ℂ) else -1) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    by_cases hi : 0 ≤ hA.eigenvalues i <;> simp [hi]
  rw [hdiag, map_one]

/-- The two-outcome projective **Helstrom POVM** of a Hermitian matrix `A` (outcome `false` on the
nonnegative eigenspace, outcome `true` on the negative eigenspace), built as `POVM.ofObservable`
of `helstromObservable`. -/
@[expose] noncomputable def helstromPOVM {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    POVM Bool ι :=
  POVM.ofObservable (helstromObservable hA)
    (isHermitian_helstromObservable hA) (helstromObservable_mul_self hA)

@[simp] theorem helstromPOVM_effect {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (b : Bool) :
    (helstromPOVM hA).effect b =
      bif b then (2⁻¹ : ℂ) • (1 - helstromObservable hA)
      else (2⁻¹ : ℂ) • (1 + helstromObservable hA) :=
  POVM.ofObservable_effect _ _ _ b

/-- The `false` effect of `helstromPOVM hA` is the nonnegative-eigenspace projector
`hA.nonnegProj`. -/
theorem helstromPOVM_effect_false {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (helstromPOVM hA).effect false = hA.nonnegProj := by
  rw [helstromPOVM_effect, Bool.cond_false, helstromObservable, IsHermitian.nonnegProj,
    ← map_one (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary), ← map_add, ← map_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : 0 ≤ hA.eigenvalues i
    · simp only [hi, ↓reduceIte, diagonal_apply_eq, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.smul_apply, smul_eq_mul]
      ring
    · simp [hi]
  · simp [hij]

/-- The `true` effect of `helstromPOVM hA` is `1 - hA.nonnegProj`. -/
theorem helstromPOVM_effect_true {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (helstromPOVM hA).effect true = 1 - hA.nonnegProj := by
  have hsum := (helstromPOVM hA).sum_effect
  rw [Fintype.sum_bool, helstromPOVM_effect_false] at hsum
  exact eq_sub_of_add_eq hsum

/-- `helstromPOVM hA` is a projective measurement. -/
theorem isProjective_helstromPOVM {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (helstromPOVM hA).toMeasurement.IsProjective := by
  intro b
  cases b
  · simp only [POVM.toMeasurement_effect, helstromPOVM_effect_false]
    exact hA.nonnegProj_mul_self
  · simp only [POVM.toMeasurement_effect, helstromPOVM_effect_true, sub_mul, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hA.nonnegProj_mul_self]
    abel

/-- Pairing `helstromObservable hA` with `A` recovers the trace norm `A.traceNorm`. -/
theorem re_trace_helstromObservable_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (helstromObservable hA * A).trace.re = A.traceNorm := by
  have hobs : helstromObservable hA = (2 : ℂ) • hA.nonnegProj - 1 := by
    rw [← helstromPOVM_effect_false, helstromPOVM_effect, Bool.cond_false, smul_smul]
    norm_num
  have hmul :
      (helstromObservable hA * A).trace.re =
        2 * (hA.nonnegProj * A).trace.re - A.trace.re := by
    rw [hobs, sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, Complex.sub_re,
      smul_eq_mul]
    simp [Complex.mul_re]
  rw [hmul, hA.re_trace_nonnegProj_mul]
  ring

/-- On Hermitian matrices with equal real trace (in particular density matrices), `helstromPOVM`
achieves probability gap `traceDistance ρ σ` on outcome `false`. -/
theorem helstromPOVM_densityProb_sub_false {ρ σ : Matrix ι ι ℂ} (hΔ : (ρ - σ).IsHermitian)
    (htr : ρ.trace.re = σ.trace.re) :
    (helstromPOVM hΔ).densityProb ρ false - (helstromPOVM hΔ).densityProb σ false =
      traceDistance ρ σ := by
  simp only [POVM.densityProb, helstromPOVM_effect_false]
  rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  exact re_trace_nonnegProj_mul_sub hΔ htr

/-- **Attainment in the operational POVM characterization of trace distance**: on Hermitian
matrices with equal real trace (in particular density matrices), `helstromPOVM` attains
`½ ∑_b |P_ρ(b) - P_σ(b)| = traceDistance ρ σ`. -/
theorem helstromPOVM_half_sum_abs_densityProb_sub {ρ σ : Matrix ι ι ℂ}
    (hΔ : (ρ - σ).IsHermitian) (htr : ρ.trace.re = σ.trace.re) :
    (1 / 2 : ℝ) * ∑ b : Bool, |(helstromPOVM hΔ).densityProb ρ b -
        (helstromPOVM hΔ).densityProb σ b| =
      traceDistance ρ σ := by
  have hfalse := helstromPOVM_densityProb_sub_false hΔ htr
  have hsum_ρ := (helstromPOVM hΔ).sum_densityProb ρ
  have hsum_σ := (helstromPOVM hΔ).sum_densityProb σ
  rw [Fintype.sum_bool] at hsum_ρ hsum_σ ⊢
  have htrue : (helstromPOVM hΔ).densityProb ρ true - (helstromPOVM hΔ).densityProb σ true =
      -traceDistance ρ σ := by linarith
  have hnn := traceDistance_nonneg ρ σ
  rw [hfalse, htrue, abs_of_nonneg hnn, abs_neg, abs_of_nonneg hnn]
  ring

private theorem weighted_success_eq_re_trace (M : POVM Bool ι) (p : ℝ) {ρ σ : Matrix ι ι ℂ}
    (hσ : IsDensityMatrix σ) :
    p * M.densityProb ρ false + (1 - p) * M.densityProb σ true =
      (1 - p) + (M.effect false * (p • ρ - (1 - p) • σ)).trace.re := by
  have hEtrue : M.effect true = 1 - M.effect false := by
    have hsum := M.sum_effect
    rw [Fintype.sum_bool] at hsum
    exact eq_sub_of_add_eq hsum
  simp only [POVM.densityProb, hEtrue, sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re,
    hσ.trace_eq_one, Complex.one_re, Matrix.mul_sub, Matrix.mul_smul, trace_smul,
    Complex.smul_re, smul_eq_mul]
  ring

/-- **Holevo–Helstrom upper bound for arbitrary priors** ([Watrous][Watrous2018], Theorem 3.4):
for any two density matrices `ρ, σ`, any real weight `p` (in particular any prior `p ∈ [0, 1]`),
and any two-outcome `M : POVM Bool ι` guessing `false` for `ρ` and `true` for `σ`,
`p * P_ρ(false) + (1 - p) * P_σ(true) ≤ ½ + ½ ‖p • ρ - (1 - p) • σ‖₁`. -/
theorem helstrom_weighted_success_le (M : POVM Bool ι) (p : ℝ) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    p * M.densityProb ρ false + (1 - p) * M.densityProb σ true ≤
      1 / 2 + (p • ρ - (1 - p) • σ).traceNorm / 2 := by
  have hEtrue : M.effect true = 1 - M.effect false := by
    have hsum := M.sum_effect
    rw [Fintype.sum_bool] at hsum
    exact eq_sub_of_add_eq hsum
  have hE₀ : 0 ≤ M.effect false := (M.posSemidef false).nonneg
  have hE₁ : M.effect false ≤ 1 := Matrix.le_iff.mpr (hEtrue ▸ M.posSemidef true)
  have htrA : (p • ρ - (1 - p) • σ).trace.re = 2 * p - 1 := by
    simp only [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
      hρ.trace_eq_one, hσ.trace_eq_one, Complex.one_re]
    ring
  have hub := Matrix.re_trace_mul_le_half_re_trace_add_traceNorm hE₀ hE₁ (p • ρ - (1 - p) • σ)
  rw [weighted_success_eq_re_trace M p hσ]
  rw [htrA] at hub
  linarith

/-- **Holevo–Helstrom attainment for arbitrary priors** ([Watrous][Watrous2018], Theorem 3.4): for
any two density matrices `ρ, σ` and any real weight `p` (in particular any prior `p ∈ [0, 1]`), the
two-outcome projective measurement `helstromPOVM` of `p • ρ - (1 - p) • σ` (projective by
`isProjective_helstromPOVM`) achieves
`p * P_ρ(false) + (1 - p) * P_σ(true) = ½ + ½ ‖p • ρ - (1 - p) • σ‖₁`. -/
theorem helstromPOVM_weighted_success (p : ℝ) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    let hΔ : (p • ρ - (1 - p) • σ).IsHermitian :=
      (hρ.posSemidef.isHermitian.smul (IsSelfAdjoint.all p)).sub
        (hσ.posSemidef.isHermitian.smul (IsSelfAdjoint.all (1 - p)))
    p * (helstromPOVM hΔ).densityProb ρ false +
        (1 - p) * (helstromPOVM hΔ).densityProb σ true =
      1 / 2 + (p • ρ - (1 - p) • σ).traceNorm / 2 := by
  intro hΔ
  have htrA : (p • ρ - (1 - p) • σ).trace.re = 2 * p - 1 := by
    simp only [trace_sub, trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
      hρ.trace_eq_one, hσ.trace_eq_one, Complex.one_re]
    ring
  rw [weighted_success_eq_re_trace (helstromPOVM hΔ) p hσ, helstromPOVM_effect_false,
    hΔ.re_trace_nonnegProj_mul, htrA]
  ring

/-- **Holevo–Helstrom upper bound** ([de Wolf][deWolf2019], Chapter 15): for any two density
matrices `ρ, σ` and any two-outcome `M : POVM Bool ι` guessing `false` for `ρ` and `true` for `σ`,
the equal-prior success probability is at most `½ + ½ traceDistance ρ σ`. -/
theorem helstrom_success_le (M : POVM Bool ι) {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (1 / 2 : ℝ) * (M.densityProb ρ false + M.densityProb σ true) ≤
      1 / 2 + traceDistance ρ σ / 2 := by
  have hub := helstrom_weighted_success_le M (1 / 2) hρ hσ
  have hnorm : ((1 / 2 : ℝ) • ρ - (1 - 1 / 2 : ℝ) • σ).traceNorm = traceDistance ρ σ := by
    have hrew : (1 / 2 : ℝ) • ρ - (1 - 1 / 2 : ℝ) • σ = ((1 / 2 : ℝ) : ℂ) • (ρ - σ) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_sub, Complex.coe_smul]
    rw [hrew, traceNorm_smul, Complex.norm_of_nonneg (by norm_num)]
    unfold traceDistance
    ring
  rw [hnorm] at hub
  linarith

/-- **Holevo–Helstrom attainment**: for any two density matrices `ρ, σ`, `helstromPOVM` achieves
equal-prior discrimination probability `½ + ½ traceDistance ρ σ`. -/
theorem helstromPOVM_success {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    let hΔ := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
    (1 / 2 : ℝ) * ((helstromPOVM hΔ).densityProb ρ false +
        (helstromPOVM hΔ).densityProb σ true) =
      1 / 2 + traceDistance ρ σ / 2 := by
  intro hΔ
  have hsum_σ := (helstromPOVM hΔ).sum_densityProb σ
  rw [Fintype.sum_bool, hσ.trace_eq_one, Complex.one_re] at hsum_σ
  have htr : ρ.trace.re = σ.trace.re := by rw [hρ.trace_eq_one, hσ.trace_eq_one]
  have hfalse := helstromPOVM_densityProb_sub_false hΔ htr
  linarith

end Helstrom

end Cslib.Quantum
