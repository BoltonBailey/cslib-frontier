/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LatticeReduction.LLLPolyTime
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
public import CslibFrontier.Crypto.Computational.Lattice.MinimaFiltration
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.Lattice.LLL
import CslibFrontier.Crypto.Computational.SIS.MR07Reduction.Shorten
import CslibFrontier.Foundations.Probability.Gaussian.SuccessiveMinimum
import CslibFrontier.Foundations.Probability.Gaussian.Transference

/-!
# Polynomial-time LLL on integer column bases: `SVP`, `SIVP`, starting widths, and `GapSVP`

This module gives the executable polynomial-time `3/4`-LLL reduction
`Cslib.Algorithms.LatticeReduction.lllIntTableCols` on row-major integer tables its first
cryptographic consumer. It restates the output of `lllIntTableCols` on a nonsingular integer column
basis `B` in the `intLattice` / `intCol` vocabulary used by the lattice reductions toward the
`ROADMAP.md` line 45 / `roadmap/cryptography.md` line 9 worst-case to average-case LWE landmark
(referencing #1213), and combines it with the approximation bounds of
`CslibFrontier.Crypto.Computational.Lattice.LLL`:

* **Output basis (`lllColsMatrix`):** the `n × n` integer matrix read off
  `lllIntTableCols (RowTable.ofMatrix B)`. For `B.det ≠ 0` it generates the same lattice
  `intLattice B`, has the same `|det|`, and its columns are `3/4`-reduced (`lllColsMatrix_spec`).
* **Approximation bounds:** its first column solves `SVP_{(√2)ⁿ}` and `HSVP_{2^{n/4}}` in dimension
  `n + 1` ([LenstraLenstraLovasz1982], Propositions (1.6) and (1.11)), and its columns solve
  `SMP_{(√2)^{n-1}}` and `SIVP_{(√2)^{n-1}}` in every dimension `n` (including `n = 0`).
* **Certified starting width:** `lllInitialWidthSq T` is the maximal squared column norm of
  `lllIntTableCols T`, computable in polynomial time. On `RowTable.ofMatrix B` it dominates every
  squared Gram–Schmidt norm `‖b̃ⱼ‖²` of the output basis (the quantity that governs the width of
  the `SampleD` base case of iterative discrete Gaussian sampling) while staying at most
  `2^{n-1} · λₙ(intLattice B)²`, so a width `r₀` with `r₀² = lllInitialWidthSq` is at most
  `(√2)^{n-1} · λₙ` and only `O(n + log(λₙ / r))` halvings reach any target width `r`.
  Combining this with first-and-last dual transference and the smoothing-parameter bounds links
  `lllInitialWidthSq (RowTable.ofMatrix B)` to `η_ε(intLattice B)` (`ZLattice.smoothingParameter`,
  [MicciancioRegev2007], Definition 3.1) on both sides: it is at most
  `2^{n-1} · n² · (π / ln(2 / ε)) · η_ε(intLattice B)²` for every `0 < ε < 2` (so for `0 < ε ≤ 1`,
  where `ln(2 / ε) ≥ ln 2`, `O(n)` halvings reach any target width `r ≥ η_ε(intLattice B)`), and
  for `n > 0` and `ε > 0` one has
  `η_ε(intLattice B)² ≤ (ln(2 n (1 + 1 / ε)) / π) · lllInitialWidthSq (RowTable.ofMatrix B)`
  ([MicciancioRegev2007], Lemma 3.3).
* **`GapSVP` decision:** `lllGapSVPDecide` accepts a `GapSVPInput` exactly when the exact integer
  squared norm of the first output column is at most `2^{n-1} · d²`. It is computable in
  deterministic polynomial time under `GapSVPInput.enc` and answers `GapSVP_{(√2)ⁿ}` correctly on
  every nonsingular `(n + 1) × (n + 1)` integer basis and every `d² ≥ 0`.

## Main definitions

* `Cslib.Crypto.LLL.lllColsMatrix`: matrix view of `lllIntTableCols (RowTable.ofMatrix B)`.
* `Cslib.Crypto.LLL.lllInitialWidthSq`: polynomial-time certified starting squared width.
* `Cslib.Crypto.LLL.lllGapSVPDecide`: polynomial-time `GapSVP_{(√2)ⁿ}` decision procedure.

## Main results

* `Cslib.Crypto.LLL.lllColsMatrix_spec`: lattice, determinant, and reducedness invariants.
* `Cslib.Crypto.LLL.svp_isSolution_lllColsMatrix`, `Cslib.Crypto.LLL.hsvp_isSolution_lllColsMatrix`,
  `Cslib.Crypto.LLL.smp_isSolution_lllColsMatrix`, `Cslib.Crypto.LLL.sivp_isSolution_lllColsMatrix`:
  approximation guarantees on `intLattice B`.
* `Cslib.Crypto.LLL.norm_gramSchmidt_le_norm_intCol_lllColsMatrix_le`: Gram–Schmidt, column, and
  `λₙ` sandwich for every output column.
* `Cslib.Crypto.LLL.computableInPolyTime_lllInitialWidthSq`,
  `Cslib.Crypto.LLL.norm_intCol_lllColsMatrix_sq_le_lllInitialWidthSq`,
  `Cslib.Crypto.LLL.lllInitialWidthSq_spec`,
  `Cslib.Crypto.LLL.lllInitialWidthSq_le_mul_smoothingParameter_sq`,
  `Cslib.Crypto.LLL.smoothingParameter_sq_le_mul_lllInitialWidthSq`: polynomial-time certified
  starting width and its two-sided link to `ZLattice.smoothingParameter`.
* `Cslib.Crypto.LLL.computableInPolyTime_lllGapSVPDecide`,
  `Cslib.Crypto.LLL.isCorrect_lllGapSVPDecide`: deterministic polynomial-time `GapSVP_{(√2)ⁿ}`.

## References

* [A. K. Lenstra, H. W. Lenstra Jr. and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982] (Propositions (1.6) and (1.11)).
* [D. Micciancio and O. Regev, *Worst-case to average-case reductions based on Gaussian
  measures*][MicciancioRegev2007] (Definition 3.1, p. 10, and Lemma 3.3, pp. 11–12, of the
  December 27, 2005 author's copy).
-/

public section

namespace Cslib.Crypto.LLL

open Module ZLattice Cslib.LinearAlgebra Cslib.Algorithms.LatticeReduction Cslib.Crypto.SIS.MR07
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {n : ℕ}

/-! ### The output basis of `lllIntTableCols` -/

/-- The `n × n` integer matrix read off the table `lllIntTableCols (RowTable.ofMatrix B)`; its
columns form the `3/4`-LLL-reduced basis of `intLattice B` when `B.det ≠ 0`. -/
def lllColsMatrix (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k : Fin n => (lllIntTableCols (RowTable.ofMatrix B)).entry i.val k.val

/-- The output of `lllIntTableCols` on a nonsingular integer column basis `B` is the table of
`lllColsMatrix B`, which generates the same lattice, has the same `|det|`, and has `3/4`-reduced,
linearly independent columns. -/
theorem lllColsMatrix_spec {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    RowTable.ofMatrix (lllColsMatrix B) = lllIntTableCols (RowTable.ofMatrix B) ∧
      |(lllColsMatrix B).det| = |B.det| ∧ intLattice (lllColsMatrix B) = intLattice B ∧
      IsReduced (3 / 4) (intCol (lllColsMatrix B)) ∧
      LinearIndependent ℝ (intCol (lllColsMatrix B)) := by
  obtain ⟨B', heq, habs, -, hspan, hred, hli⟩ := lllIntTableCols_ofMatrix_spec B hB
  have hmat : lllColsMatrix B = B' := by
    ext i k
    simp [lllColsMatrix, heq]
  rw [hmat]
  exact ⟨heq.symm, habs, hspan, hred, hli⟩

/-! ### `SVP`, `HSVP`, `SMP`, and `SIVP` on `intLattice B` -/

/-- The first column of `lllColsMatrix B` solves `SVP_{(√2)ⁿ}` on `intLattice B` for every
nonsingular `(n + 1) × (n + 1)` integer basis `B` ([LenstraLenstraLovasz1982], Proposition
(1.11)). -/
theorem svp_isSolution_lllColsMatrix {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hB : B.det ≠ 0) :
    SVP.IsSolution (Real.sqrt 2 ^ n) (intLattice B) (intCol (lllColsMatrix B) 0) := by
  obtain ⟨-, -, hspan, hred, hli⟩ := lllColsMatrix_spec hB
  rw [← hspan]
  exact SVP.isSolution_of_isReduced hred (hli.ne_zero 0)

/-- The first column of `lllColsMatrix B` solves Hermite `HSVP_{2^{n/4}}` on `intLattice B` for
every nonsingular `(n + 1) × (n + 1)` integer basis `B` ([LenstraLenstraLovasz1982], Proposition
(1.6)). -/
theorem hsvp_isSolution_lllColsMatrix {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hB : B.det ≠ 0) :
    HSVP.IsSolution ((2 : ℝ) ^ ((n : ℝ) / 4)) (intLattice B) (intCol (lllColsMatrix B) 0) := by
  obtain ⟨-, -, hspan, hred, hli⟩ := lllColsMatrix_spec hB
  rw [← hspan]
  have h := hsvp_isSolution_of_isReduced hred (by norm_num) hli
  rwa [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at h

/-- Transport a rank-indexed statement (such as `SMP.IsSolution`) about the span of the output
columns to `intLattice B` along the lattice equality, generalizing over the rank proof. -/
private theorem forall_finrank_of_span_eq {P : ∀ L : Submodule ℤ (EuclideanSpace ℝ (Fin n)),
      (Fin (finrank ℤ L) → EuclideanSpace ℝ (Fin n)) → Prop}
    {b : Fin n → EuclideanSpace ℝ (Fin n)} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hspan : Submodule.span ℤ (Set.range b) = L)
    (h : ∀ hr : finrank ℤ (Submodule.span ℤ (Set.range b)) = n, P _ (b ∘ finCongr hr))
    (hr : finrank ℤ L = n) : P L (b ∘ finCongr hr) := by
  subst hspan
  exact h hr

/-- The columns of `lllColsMatrix B` solve `SMP_{(√2)^{n-1}}` on `intLattice B` for every
nonsingular `n × n` integer basis `B` (via `Cslib.Crypto.LLL.smp_isSolution_of_isReduced`). -/
theorem smp_isSolution_lllColsMatrix {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    SMP.IsSolution (Real.sqrt 2 ^ (n - 1)) (intLattice B)
      (intCol (lllColsMatrix B) ∘ finCongr (finrank_intLattice hB)) := by
  obtain ⟨-, habs, hspan, hred, hli⟩ := lllColsMatrix_spec hB
  have hB' : (lllColsMatrix B).det ≠ 0 := abs_ne_zero.1 (habs ▸ abs_ne_zero.2 hB)
  have : DiscreteTopology (Submodule.span ℤ (Set.range (intCol (lllColsMatrix B)))) :=
    discreteTopology_intLattice _
  have : IsZLattice ℝ (Submodule.span ℤ (Set.range (intCol (lllColsMatrix B)))) :=
    isZLattice_intLattice hB'
  refine forall_finrank_of_span_eq (P := SMP.IsSolution (Real.sqrt 2 ^ (n - 1))) hspan
    (fun _ => ?_) _
  have h := smp_isSolution_of_isReduced hred (by norm_num) (by norm_num) hli
  rwa [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at h

/-- The columns of `lllColsMatrix B` solve `SIVP_{(√2)^{n-1}}` on `intLattice B` for every
nonsingular `n × n` integer basis `B` (from `smp_isSolution_lllColsMatrix` and
`ZLattice.successiveMinimum_mono`). -/
theorem sivp_isSolution_lllColsMatrix {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    SIVP.IsSolution (Real.sqrt 2 ^ (n - 1)) (intLattice B)
      (intCol (lllColsMatrix B) ∘ finCongr (finrank_intLattice hB)) := by
  have := isZLattice_intLattice hB
  have hsmp := smp_isSolution_lllColsMatrix hB
  refine ⟨hsmp.linearIndependent, hsmp.mem, fun i => (hsmp.norm_le i).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (successiveMinimum_mono _ i.isLt (ZLattice.rank ℝ _).le)
    (pow_nonneg (Real.sqrt_nonneg _) _)

/-! ### Gram–Schmidt and starting-width bounds -/

/-- Every column `b'ⱼ` of `lllColsMatrix B` satisfies `‖b̃'ⱼ‖ ≤ ‖b'ⱼ‖ ≤ (√2)^{n-1} · λₙ(L)` with
`L = intLattice B`, where `b̃'` is the Gram–Schmidt orthogonalization of the output columns. -/
theorem norm_gramSchmidt_le_norm_intCol_lllColsMatrix_le {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (j : Fin n) :
    ‖InnerProductSpace.gramSchmidt ℝ (intCol (lllColsMatrix B)) j‖ ≤
        ‖intCol (lllColsMatrix B) j‖ ∧
      ‖intCol (lllColsMatrix B) j‖ ≤
        Real.sqrt 2 ^ (n - 1) * successiveMinimum (intLattice B) n := by
  have := isZLattice_intLattice hB
  have hsmp := smp_isSolution_lllColsMatrix hB
  have hj := hsmp.norm_le (finCongr (finrank_intLattice hB).symm j)
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
    Fin.val_cast] at hj
  refine ⟨InnerProductSpace.norm_gramSchmidt_le ℝ _ j, hj.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (successiveMinimum_mono _ j.isLt ?_)
    (pow_nonneg (Real.sqrt_nonneg _) _)
  simp

/-- Certified starting squared width: the maximal squared column norm of `lllIntTableCols T`. -/
def lllInitialWidthSq (T : IntTable) : ℕ :=
  intTableMaxColSqNorm (lllIntTableCols T)

/-- `lllInitialWidthSq` is computable in deterministic polynomial time on multi-tape Turing
machines under `IntTable.enc`. -/
theorem computableInPolyTime_lllInitialWidthSq :
    ComputableInPolyTime lllInitialWidthSq IntTable.enc encNat :=
  computableInPolyTime_intTableMaxColSqNorm.comp computableInPolyTime_lllIntTableCols

/-- Every column of `lllColsMatrix B` has squared norm at most
`lllInitialWidthSq (RowTable.ofMatrix B)`. -/
theorem norm_intCol_lllColsMatrix_sq_le_lllInitialWidthSq
    (B : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) :
    ‖intCol (lllColsMatrix B) j‖ ^ 2 ≤ (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ) := by
  obtain ⟨hr, hc, -⟩ := lllIntTableCols_wellFormed_ofMatrix B
  rw [show ‖intCol (lllColsMatrix B) j‖ ^ 2 =
      (intTableColSqNorm (lllIntTableCols (RowTable.ofMatrix B)) j.val : ℝ) from
    (intTableColSqNorm_cast_eq_norm_sq _ hr j).symm]
  exact_mod_cast intTableColSqNorm_le_max _ (j.isLt.trans_eq hc.symm)

/-- On a nonsingular `n × n` integer basis `B`, the certified starting squared width
`lllInitialWidthSq (RowTable.ofMatrix B)` dominates every squared Gram–Schmidt norm of the reduced
basis `lllColsMatrix B` and is at most `2^{n-1} · λₙ(intLattice B)²`. -/
theorem lllInitialWidthSq_spec {B : Matrix (Fin n) (Fin n) ℤ} (hB : B.det ≠ 0) :
    (∀ j : Fin n, ‖InnerProductSpace.gramSchmidt ℝ (intCol (lllColsMatrix B)) j‖ ^ 2 ≤
        (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ)) ∧
      (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ) ≤
        2 ^ (n - 1) * successiveMinimum (intLattice B) n ^ 2 := by
  set T := lllIntTableCols (RowTable.ofMatrix B)
  obtain ⟨hr, hc, -⟩ := lllIntTableCols_wellFormed_ofMatrix B
  have hcol (j : Fin n) : (intTableColSqNorm T j.val : ℝ) = ‖intCol (lllColsMatrix B) j‖ ^ 2 :=
    intTableColSqNorm_cast_eq_norm_sq T hr j
  set X : ℝ := 2 ^ (n - 1) * successiveMinimum (intLattice B) n ^ 2
  have hX (j : Fin n) : ‖intCol (lllColsMatrix B) j‖ ^ 2 ≤ X := by
    have h := (norm_gramSchmidt_le_norm_intCol_lllColsMatrix_le hB j).2
    calc ‖intCol (lllColsMatrix B) j‖ ^ 2
        ≤ (Real.sqrt 2 ^ (n - 1) * successiveMinimum (intLattice B) n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = X := by rw [mul_pow, ← pow_mul, mul_comm (n - 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
  refine ⟨fun j => ?_, ?_⟩
  · calc ‖InnerProductSpace.gramSchmidt ℝ (intCol (lllColsMatrix B)) j‖ ^ 2
        ≤ ‖intCol (lllColsMatrix B) j‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (InnerProductSpace.norm_gramSchmidt_le ℝ _ j) 2
      _ = (intTableColSqNorm T j.val : ℝ) := (hcol j).symm
      _ ≤ (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ) := by
          exact_mod_cast intTableColSqNorm_le_max T (j.isLt.trans_eq hc.symm)
  · have hX0 : 0 ≤ X := by positivity
    have hle : lllInitialWidthSq (RowTable.ofMatrix B) ≤ ⌊X⌋₊ :=
      intTableMaxColSqNorm_le T fun j hj => Nat.le_floor <| by
        have hjn : j < n := hc ▸ hj
        simpa [hcol ⟨j, hjn⟩] using hX ⟨j, hjn⟩
    exact (Nat.cast_le.2 hle).trans (Nat.floor_le hX0)

/-- On a nonsingular `n × n` integer basis `B` and for every `0 < ε < 2`, the certified starting
squared width is at most `2^{n-1} · n² · (π / ln(2 / ε)) · η_ε(intLattice B)²`. Combines
`lllInitialWidthSq_spec` with `Cslib.ForMathlib.ZLattice.minimum_mul_successiveMinimum_dual_le`
applied to the dual lattice (via `ZLattice.dualSubmodule_dualSubmodule`) and
`ZLattice.sqrt_log_div_minimum_dual_le_smoothingParameter` (from [MicciancioRegev2007],
Definition 3.1, p. 10). -/
theorem lllInitialWidthSq_le_mul_smoothingParameter_sq {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) :
    (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ) ≤
      2 ^ (n - 1) * (n : ℝ) ^ 2 * (Real.pi / Real.log (2 / ε)) *
        smoothingParameter (intLattice B) ε ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [successiveMinimum_zero] using (lllInitialWidthSq_spec hB).2
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin] using hn)
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : DiscreteTopology D := discreteTopology_dualSubmodule (intLattice B)
  have : IsZLattice ℝ D := isZLattice_dualSubmodule (intLattice B)
  have htr := Cslib.ForMathlib.ZLattice.minimum_mul_successiveMinimum_dual_le D
  rw [dualSubmodule_dualSubmodule (intLattice B), finrank_euclideanSpace_fin] at htr
  have hmin_pos : 0 < minimum D := minimum_pos (ne_bot D)
  have hη : Real.sqrt (Real.log (2 / ε) / Real.pi) ≤
      smoothingParameter (intLattice B) ε * minimum D :=
    (div_le_iff₀ hmin_pos).mp (sqrt_log_div_minimum_dual_le_smoothingParameter (intLattice B) hε0)
  have hlog_pos : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε0).mpr hε2)
  have hmul : Real.sqrt (Real.log (2 / ε) / Real.pi) * successiveMinimum (intLattice B) n ≤
      (n : ℝ) * smoothingParameter (intLattice B) ε :=
    calc Real.sqrt (Real.log (2 / ε) / Real.pi) * successiveMinimum (intLattice B) n
        ≤ smoothingParameter (intLattice B) ε * minimum D * successiveMinimum (intLattice B) n :=
          mul_le_mul_of_nonneg_right hη (successiveMinimum_nonneg _ _)
      _ = smoothingParameter (intLattice B) ε *
            (minimum D * successiveMinimum (intLattice B) n) := mul_assoc _ _ _
      _ ≤ smoothingParameter (intLattice B) ε * (n : ℝ) :=
          mul_le_mul_of_nonneg_left htr (smoothingParameter_nonneg _ _)
      _ = (n : ℝ) * smoothingParameter (intLattice B) ε := mul_comm _ _
  have hsq := pow_le_pow_left₀
    (mul_nonneg (Real.sqrt_nonneg _) (successiveMinimum_nonneg _ _)) hmul 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le Real.pi_pos.le)] at hsq
  have hlam_sq : successiveMinimum (intLattice B) n ^ 2 ≤
      (n : ℝ) ^ 2 * (Real.pi / Real.log (2 / ε)) * smoothingParameter (intLattice B) ε ^ 2 := by
    refine ((le_div_iff₀' (div_pos hlog_pos Real.pi_pos)).mpr hsq).trans_eq ?_
    field_simp
  calc (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ)
      ≤ 2 ^ (n - 1) * successiveMinimum (intLattice B) n ^ 2 := (lllInitialWidthSq_spec hB).2
    _ ≤ 2 ^ (n - 1) * ((n : ℝ) ^ 2 * (Real.pi / Real.log (2 / ε)) *
          smoothingParameter (intLattice B) ε ^ 2) :=
        mul_le_mul_of_nonneg_left hlam_sq (by positivity)
    _ = _ := by ring

/-- On a nonsingular `n × n` integer basis `B` of positive dimension `n > 0` and for every `ε > 0`,
the squared smoothing parameter is at most
`(ln(2 n (1 + 1 / ε)) / π) · lllInitialWidthSq (RowTable.ofMatrix B)` (from
`ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum`, [MicciancioRegev2007], Lemma 3.3,
pp. 11–12, and `λₙ(intLattice B)² ≤ lllInitialWidthSq (RowTable.ofMatrix B)`). -/
theorem smoothingParameter_sq_le_mul_lllInitialWidthSq {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    smoothingParameter (intLattice B) ε ^ 2 ≤
      Real.log (2 * (n : ℝ) * (1 + 1 / ε)) / Real.pi *
        (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ) := by
  set T := lllIntTableCols (RowTable.ofMatrix B)
  obtain ⟨hr, hc, -⟩ := lllIntTableCols_wellFormed_ofMatrix B
  obtain ⟨-, -, hspan, -, hli⟩ := lllColsMatrix_spec hB
  have hcol (j : Fin n) : ‖intCol (lllColsMatrix B) j‖ ≤
      Real.sqrt (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ) := by
    refine Real.le_sqrt_of_sq_le ((intTableColSqNorm_cast_eq_norm_sq T hr j).symm.le.trans ?_)
    exact_mod_cast intTableColSqNorm_le_max T (j.isLt.trans_eq hc.symm)
  have hlam : successiveMinimum (intLattice B) n ≤
      Real.sqrt (lllInitialWidthSq (RowTable.ofMatrix B) : ℝ) :=
    successiveMinimum_le_of_linearIndependent hli
      (fun j => hspan ▸ Submodule.subset_span ⟨j, rfl⟩) (Real.sqrt_nonneg _) hcol
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa only [finrank_euclideanSpace_fin] using hn)
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have hη := smoothingParameter_le_sqrt_log_mul_successiveMinimum (intLattice B) ε hε
  rw [finrank_euclideanSpace_fin] at hη
  have harg : 1 < 2 * (n : ℝ) * (1 + 1 / ε) := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    nlinarith [one_div_pos.mpr hε]
  have hle := hη.trans (mul_le_mul_of_nonneg_left hlam (Real.sqrt_nonneg _))
  have hsq := pow_le_pow_left₀ (smoothingParameter_nonneg _ _) hle 2
  rwa [mul_pow, Real.sq_sqrt (div_nonneg (Real.log_pos harg).le Real.pi_pos.le),
    Real.sq_sqrt (Nat.cast_nonneg _)] at hsq

/-! ### Polynomial-time `GapSVP_{(√2)ⁿ}` decision -/

/-- Deterministic `GapSVP` decision: accept `(B, d²)` exactly when the exact integer squared norm
of the first column of `lllIntTableCols B` is at most `2^{n-1} · d²`, where `n` is the number of
rows of `B`. -/
def lllGapSVPDecide (inp : GapSVPInput) : Bool :=
  decide (((intTableColSqNorm (lllIntTableCols inp.basisB) 0 : ℕ) : ℚ) ≤
    2 ^ (inp.basisB.numRows - 1) * inp.distSq)

/-- `lllGapSVPDecide` is computable in deterministic polynomial time on multi-tape Turing machines
under `GapSVPInput.enc`. -/
theorem computableInPolyTime_lllGapSVPDecide :
    ComputableInPolyTime lllGapSVPDecide GapSVPInput.enc encBool := by
  have hB := GapSVPInput.enc_basisB_polyTime (id' (encIn := GapSVPInput.enc))
  have hT := computableInPolyTime_lllIntTableCols.comp hB
  have hsq : ComputableInPolyTime (fun inp : GapSVPInput =>
      intTableColSqNorm (lllIntTableCols inp.basisB) 0) GapSVPInput.enc encNat :=
    computableInPolyTime_intTableColSqNorm.comp (hT.prod (const 0))
  have hrows := IntTable.enc_numRows_polyTime hB
  have hexp : ComputableInPolyTime (fun inp : GapSVPInput => inp.basisB.numRows - 1)
      GapSVPInput.enc encUnary :=
    unary_sub' hrows (const 1)
  exact rat_le' (rat_natCast.comp hsq)
    (rat_mul' (rat_pow' (const 2) hexp) (GapSVPInput.enc_distSq_polyTime id'))

/-- `lllGapSVPDecide` answers `GapSVP_{(√2)ⁿ}` correctly on every nonsingular
`(n + 1) × (n + 1)` integer basis `B` and every squared threshold `d² ≥ 0`
([LenstraLenstraLovasz1982], Proposition (1.11)). -/
theorem isCorrect_lllGapSVPDecide {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hB : B.det ≠ 0)
    (secParam : ℕ) {distSq : ℚ} (hd : 0 ≤ distSq) :
    GapSVP.IsCorrect (Real.sqrt 2 ^ n) (intLattice B) (Real.sqrt distSq)
      (lllGapSVPDecide ⟨secParam, RowTable.ofMatrix B, distSq⟩) := by
  have hsvp := svp_isSolution_lllColsMatrix hB
  have hcor := GapSVP.isCorrect_decideOfSVP (by positivity) hsvp (Real.sqrt distSq)
  obtain ⟨hr, -, -⟩ := lllIntTableCols_wellFormed_ofMatrix B
  have hcol : (intTableColSqNorm (lllIntTableCols (RowTable.ofMatrix B)) 0 : ℝ) =
      ‖intCol (lllColsMatrix B) 0‖ ^ 2 :=
    intTableColSqNorm_cast_eq_norm_sq _ hr 0
  have hrhs : (Real.sqrt 2 ^ n * Real.sqrt distSq) ^ 2 = 2 ^ n * (distSq : ℝ) := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by exact_mod_cast hd)]
  have heq : lllGapSVPDecide ⟨secParam, RowTable.ofMatrix B, distSq⟩ =
      GapSVP.decideOfSVP (Real.sqrt 2 ^ n) (Real.sqrt distSq) (intCol (lllColsMatrix B) 0) := by
    rw [lllGapSVPDecide, GapSVP.decideOfSVP, decide_eq_decide, RowTable.numRows_ofMatrix,
      Nat.add_sub_cancel, ← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero,
      hrhs, ← hcol, ← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  exact heq ▸ hcor

end Cslib.Crypto.LLL

end

/-! ### Checked concrete non-vacuity examples -/

open Cslib.Crypto Cslib.Crypto.LLL Cslib.Crypto.SIS.MR07 ZLattice in
/-- Non-vacuity witness on the skewed unimodular basis with columns `(1, 0)` and `(10, 1)`: the
polynomial-time reduced basis solves `SVP` and `SIVP`, the certified starting width lies between
every squared Gram–Schmidt norm and `2 · λ₂²` and satisfies both `η_{1/2}` bounds, and
`lllGapSVPDecide` is correct for every squared threshold `d² ≥ 0`. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 10; 0, 1]
    ∃ hB : B.det ≠ 0,
      SVP.IsSolution (Real.sqrt 2 ^ 1) (intLattice B) (intCol (lllColsMatrix B) 0) ∧
      SIVP.IsSolution (Real.sqrt 2 ^ 1) (intLattice B)
        (intCol (lllColsMatrix B) ∘ finCongr (finrank_intLattice hB)) ∧
      (∀ j : Fin 2, ‖InnerProductSpace.gramSchmidt ℝ (intCol (lllColsMatrix B)) j‖ ^ 2 ≤
        (lllInitialWidthSq (Cslib.RowTable.ofMatrix B) : ℝ)) ∧
      (lllInitialWidthSq (Cslib.RowTable.ofMatrix B) : ℝ) ≤
        2 ^ 1 * successiveMinimum (intLattice B) 2 ^ 2 ∧
      (lllInitialWidthSq (Cslib.RowTable.ofMatrix B) : ℝ) ≤
        2 ^ 1 * ((2 : ℕ) : ℝ) ^ 2 * (Real.pi / Real.log (2 / (1 / 2))) *
          smoothingParameter (intLattice B) (1 / 2) ^ 2 ∧
      smoothingParameter (intLattice B) (1 / 2) ^ 2 ≤
        Real.log (2 * ((2 : ℕ) : ℝ) * (1 + 1 / (1 / 2))) / Real.pi *
          (lllInitialWidthSq (Cslib.RowTable.ofMatrix B) : ℝ) ∧
      ∀ distSq : ℚ, 0 ≤ distSq →
        GapSVP.IsCorrect (Real.sqrt 2 ^ 1) (intLattice B) (Real.sqrt distSq)
          (lllGapSVPDecide ⟨0, Cslib.RowTable.ofMatrix B, distSq⟩) := by
  intro B
  have hB : B.det ≠ 0 := by simp [B, Matrix.det_fin_two]
  exact ⟨hB, svp_isSolution_lllColsMatrix hB, sivp_isSolution_lllColsMatrix hB,
    (lllInitialWidthSq_spec hB).1, (lllInitialWidthSq_spec hB).2,
    lllInitialWidthSq_le_mul_smoothingParameter_sq hB (by norm_num) (by norm_num),
    smoothingParameter_sq_le_mul_lllInitialWidthSq hB (by norm_num) (by norm_num),
    fun _ hd => isCorrect_lllGapSVPDecide hB 0 hd⟩

open Cslib.Crypto Cslib.Crypto.LLL Cslib.Crypto.SIS.MR07 in
/-- Boundary witness in dimension `0`: the empty basis is nonsingular, its (empty) reduced basis
solves `SIVP` with factor `(√2)^{0 - 1} = 1`, and `lllInitialWidthSq_le_mul_smoothingParameter_sq`
gives starting squared width `0`. -/
private example :
    ∃ hB : (1 : Matrix (Fin 0) (Fin 0) ℤ).det ≠ 0,
      SIVP.IsSolution 1 (intLattice (1 : Matrix (Fin 0) (Fin 0) ℤ))
        (intCol (lllColsMatrix 1) ∘ finCongr (finrank_intLattice hB)) ∧
      lllInitialWidthSq (Cslib.RowTable.ofMatrix (1 : Matrix (Fin 0) (Fin 0) ℤ)) = 0 := by
  have hB : (1 : Matrix (Fin 0) (Fin 0) ℤ).det ≠ 0 := by simp
  have hw := lllInitialWidthSq_le_mul_smoothingParameter_sq hB
    (ε := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨hB, by simpa using sivp_isSolution_lllColsMatrix hB, by simpa using hw⟩
