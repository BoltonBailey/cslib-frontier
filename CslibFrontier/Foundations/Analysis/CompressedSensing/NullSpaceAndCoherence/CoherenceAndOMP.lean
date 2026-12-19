/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence.NullSpace
public import Mathlib.Basic.ENNReal.Inv
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Mutual Coherence, Gershgorin RIP Bridge, Basis Pursuit, and Orthogonal Matching Pursuit

Column inner products (`colInner`), unit/nonzero column predicates (`HasUnitCols`,
`HasNonzeroCols`), normalized `ℝ≥0∞`-valued mutual coherence (`mutualCoherence`), the Gershgorin
RIP bridge (`hasRIP_of_mutualCoherence`), Donoho–Elad / Gribonval–Nielsen coherence-to-robust-NSP
and Basis Pursuit recovery, noncomputable support-restricted least squares
(`leastSquaresOnSupport`), and Tropp's exact `s`-step OMP recovery (`OMPState`, `ompStep`,
`ompRun`, `ompRun_exact_recovery`) under `2 s μ(A) < 1 + μ(A)` ([DonohoElad2003],
[GribonvalNielsen2003], [Tropp2004], [FoucartRauhut2013]). The definition of `mutualCoherence` is
normalized and covers any nonzero columns; these recovery theorems assume `HasUnitCols A`.

## References

* [DonohoElad2003]
* [FoucartRauhut2013]
* [GribonvalNielsen2003]
* [Tropp2004]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset
open scoped BigOperators ENNReal

/-- Predicate that every column of `A` has unit Euclidean norm. -/
@[expose] def HasUnitCols {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) : Prop :=
  ∀ j : Fin N, ∑ i : Fin m, A i j ^ 2 = 1

/-- Predicate that every column of `A` has positive Euclidean norm (no zero columns). -/
@[expose] def HasNonzeroCols {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) : Prop :=
  ∀ j : Fin N, 0 < ∑ i : Fin m, A i j ^ 2

/-- Every unit-column matrix has nonzero columns. -/
theorem HasUnitCols.hasNonzeroCols {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) : HasNonzeroCols A :=
  fun j => (hunit j).symm ▸ zero_lt_one

/-- Inner product `⟨a_j, a_k⟩ = ∑ i, A i j * A i k` of columns `j` and `k`. -/
@[expose] noncomputable def colInner {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (j k : Fin N) : ℝ :=
  ∑ i : Fin m, A i j * A i k

open scoped Classical in
/-- Normalized **mutual coherence** `μ(A) ∈ ℝ≥0∞` ([DonohoElad2003], [FoucartRauhut2013]).
When every column of `A` is nonzero (`HasNonzeroCols A`), returns
`sup_{j ≠ k} |⟨a_j, a_k⟩| / (‖a_j‖₂ ‖a_k‖₂) ∈ [0, 1]` (with value `0` when `N ≤ 1`);
when `A` has any zero column, returns `⊤` rather than collapsing `0 / 0` to `0`. -/
@[expose] noncomputable def mutualCoherence {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) : ℝ≥0∞ :=
  if HasNonzeroCols A then
    (Finset.univ : Finset (Fin N)).offDiag.sup fun p =>
      ENNReal.ofReal
        (|colInner A p.1 p.2| /
          (Real.sqrt (colInner A p.1 p.1) * Real.sqrt (colInner A p.2 p.2)))
  else ⊤

/-- The diagonal column inner product `colInner A j j` equals the sum of squared entries in
column `j`. -/
theorem colInner_self_eq_sum_sq {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (j : Fin N) :
    colInner A j j = ∑ i : Fin m, A i j ^ 2 := by
  simp only [colInner, sq]

private lemma mutualCoherence_of_unit {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) :
    mutualCoherence A =
      (Finset.univ : Finset (Fin N)).offDiag.sup fun p => ENNReal.ofReal |colInner A p.1 p.2| := by
  classical
  simp only [mutualCoherence, hunit.hasNonzeroCols, ↓reduceIte]
  exact Finset.sup_congr rfl fun p _ => by
    simp only [colInner_self_eq_sum_sq, hunit p.1, hunit p.2, Real.sqrt_one, mul_one, div_one]

/-- For a unit-column matrix, every off-diagonal column inner product has absolute value at most
`mutualCoherence A`. -/
theorem abs_colInner_le_mutualCoherence {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) {j k : Fin N} (hjk : j ≠ k) :
    ENNReal.ofReal |colInner A j k| ≤ mutualCoherence A := by
  rw [mutualCoherence_of_unit hunit]
  exact Finset.le_sup (b := (j, k))
    (f := fun p : Fin N × Fin N => ENNReal.ofReal |colInner A p.1 p.2|)
    (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩)

/-- For a unit-column matrix, `mutualCoherence A ≤ B` whenever every off-diagonal column inner
product satisfies `ENNReal.ofReal |colInner A j k| ≤ B`. -/
theorem mutualCoherence_le_of_unit {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) {B : ℝ≥0∞}
    (h : ∀ j k : Fin N, j ≠ k → ENNReal.ofReal |colInner A j k| ≤ B) :
    mutualCoherence A ≤ B := by
  rw [mutualCoherence_of_unit hunit]
  exact Finset.sup_le fun p hp => h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2

/-- Mutual coherence is at most `1` if and only if every column of `A` is nonzero. -/
theorem mutualCoherence_le_one_iff {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) :
    mutualCoherence A ≤ 1 ↔ HasNonzeroCols A := by
  classical
  unfold mutualCoherence
  split_ifs with hcols
  · refine ⟨fun _ => hcols, fun _ => Finset.sup_le fun p _ => ?_⟩
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden : 0 < Real.sqrt (colInner A p.1 p.1) * Real.sqrt (colInner A p.2 p.2) :=
      mul_pos (Real.sqrt_pos.mpr (colInner_self_eq_sum_sq A p.1 ▸ hcols p.1))
        (Real.sqrt_pos.mpr (colInner_self_eq_sum_sq A p.2 ▸ hcols p.2))
    rw [div_le_one hden, colInner_self_eq_sum_sq, colInner_self_eq_sum_sq]
    exact abs_sum_mul_le_sqrt Finset.univ (fun i => A i p.1) (fun i => A i p.2)
  · exact ⟨fun h => absurd (le_antisymm h le_top) ENNReal.one_ne_top.symm,
      fun h => absurd h hcols⟩

/-- Mutual coherence equals `⊤` if and only if `A` has a zero column. -/
theorem mutualCoherence_eq_top_iff {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) :
    mutualCoherence A = ⊤ ↔ ¬ HasNonzeroCols A := by
  classical
  refine ⟨fun htop hcols => ?_, fun hnot => by simp only [mutualCoherence, hnot, ↓reduceIte]⟩
  exact ENNReal.one_ne_top
    (le_antisymm (htop ▸ (mutualCoherence_le_one_iff A).mpr hcols) le_top).symm

/-- For a matrix with nonzero columns, `mutualCoherence A` is finite (`≠ ⊤`). -/
theorem HasNonzeroCols.mutualCoherence_ne_top {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hcols : HasNonzeroCols A) : mutualCoherence A ≠ ⊤ :=
  (mutualCoherence_eq_top_iff A).not.mpr (not_not.mpr hcols)

private lemma abs_colInner_le_toReal_mutualCoherence {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) {j k : Fin N} (hjk : j ≠ k) :
    |colInner A j k| ≤ (mutualCoherence A).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hunit.hasNonzeroCols.mutualCoherence_ne_top).mp
    (abs_colInner_le_mutualCoherence hunit hjk)

/-- For a matrix with nonzero columns, the `ℝ≥0∞` coherence threshold `2 s μ(A) < 1 + μ(A)` is
equivalent to the real inequality `2 s μ(A).toReal < 1 + μ(A).toReal`. -/
theorem two_mul_mutualCoherence_lt_iff {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hcols : HasNonzeroCols A) :
    2 * (s : ℝ≥0∞) * mutualCoherence A < 1 + mutualCoherence A ↔
      2 * (s : ℝ) * (mutualCoherence A).toReal < 1 + (mutualCoherence A).toReal := by
  have hne : mutualCoherence A ≠ ⊤ := hcols.mutualCoherence_ne_top
  rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 1 + (mutualCoherence A).toReal),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_natCast, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hne]

/-- Gram expansion of `‖A x‖₂²` in terms of column inner products `colInner A j k`. -/
theorem l2NormSq_mulVec_eq_sum_colInner {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (x : Fin N → ℝ) :
    l2NormSq (A.mulVec x) = ∑ j : Fin N, ∑ k : Fin N, colInner A j k * (x j * x k) := by
  sum_ring [l2NormSq, Matrix.mulVec, dotProduct, colInner]

/-- Expansion of the column correlation `⟨a_j, A v⟩` in terms of `colInner A j k`. -/
theorem colInner_mulVec {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (j : Fin N) (v : Fin N → ℝ) :
    ∑ i : Fin m, A i j * A.mulVec v i = ∑ k : Fin N, colInner A j k * v k := by
  sum_ring [Matrix.mulVec, dotProduct, colInner]

private lemma l2NormSq_mulVec_sub_self_eq_offDiag {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) {x : Fin N → ℝ} {S : Finset (Fin N)}
    (h0 : ∀ j : Fin N, j ∉ S → x j = 0) :
    l2NormSq x = ∑ j ∈ S, x j ^ 2 ∧
      l2NormSq (A.mulVec x) - l2NormSq x =
        ∑ j ∈ S, ∑ k ∈ S.erase j, colInner A j k * (x j * x k) := by
  have hSnorm : l2NormSq x = ∑ j ∈ S, x j ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      simp only [h0 j hj, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]).symm
  refine ⟨hSnorm, ?_⟩
  rw [l2NormSq_mulVec_eq_sum_colInner, hSnorm]
  have hrest : ∑ j : Fin N, ∑ k : Fin N, colInner A j k * (x j * x k) =
      ∑ j ∈ S, ∑ k ∈ S, colInner A j k * (x j * x k) :=
    (Finset.sum_subset (Finset.subset_univ S) fun j _ hj =>
      Finset.sum_eq_zero fun _ _ => by simp only [h0 j hj, zero_mul, mul_zero]).symm.trans
      (Finset.sum_congr rfl fun j _ =>
        (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => by
          simp only [h0 k hk, mul_zero]).symm)
  have hdiag : ∑ j ∈ S, ∑ k ∈ S, colInner A j k * (x j * x k) =
      ∑ j ∈ S, x j ^ 2 + ∑ j ∈ S, ∑ k ∈ S.erase j, colInner A j k * (x j * x k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      rw [← Finset.add_sum_erase S (fun k => colInner A j k * (x j * x k)) hj,
        colInner_self_eq_sum_sq, hunit j, one_mul, sq]
  linarith

/-- **Gershgorin coherence-to-RIP bridge** ([FoucartRauhut2013]): if `A` has unit-norm columns
(`HasUnitCols A`), then `HasRIP A s ((s - 1) * μ(A))` for every `s ≥ 1`. Nonzero columns do not
suffice, although `mutualCoherence` is defined for them: `A = (2)` fails at `s = 1`. -/
theorem hasRIP_of_mutualCoherence {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) (hs : 1 ≤ s) :
    HasRIP A s (((s : ℝ) - 1) * (mutualCoherence A).toReal) := by
  set μ := (mutualCoherence A).toReal
  have hμ : 0 ≤ μ := ENNReal.toReal_nonneg
  have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := by cast_linarith
  refine ⟨mul_nonneg hs1 hμ, fun x ⟨S, hS, h0⟩ => ?_⟩
  obtain ⟨hSnorm, hexp⟩ := l2NormSq_mulVec_sub_self_eq_offDiag hunit h0
  have hoff : |l2NormSq (A.mulVec x) - l2NormSq x| ≤ ((s : ℝ) - 1) * μ * l2NormSq x := by
    rw [hexp]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp only [Finset.sum_empty, abs_zero]
      exact mul_nonneg (mul_nonneg hs1 hμ) (l2NormSq_nonneg x)
    · have h1 : |∑ j ∈ S, ∑ k ∈ S.erase j, colInner A j k * (x j * x k)| ≤
          ∑ j ∈ S, ∑ k ∈ S.erase j, μ * ((x j ^ 2 + x k ^ 2) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul
          (abs_colInner_le_toReal_mutualCoherence hunit (Finset.mem_erase.mp hk).1.symm)
          (by nlinarith [sq_nonneg (|x j| - |x k|), sq_abs (x j), sq_abs (x k)])
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hμ
      have h2 : ∑ j ∈ S, ∑ k ∈ S.erase j, μ * ((x j ^ 2 + x k ^ 2) / 2) =
          ((S.card : ℝ) - 1) * μ * l2NormSq x := by
        have hinner : ∀ j ∈ S, ∑ k ∈ S.erase j, (x j ^ 2 + x k ^ 2) =
            ((S.card : ℝ) - 1) * x j ^ 2 + (l2NormSq x - x j ^ 2) := fun j hj => by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj,
            Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one, Finset.sum_erase_eq_sub hj,
            ← hSnorm]
        have hfact : ∑ j ∈ S, ∑ k ∈ S.erase j, μ * ((x j ^ 2 + x k ^ 2) / 2) =
            (μ / 2) * ∑ j ∈ S, ∑ k ∈ S.erase j, (x j ^ 2 + x k ^ 2) := by sum_ring
        rw [hfact, Finset.sum_congr rfl hinner, hSnorm]
        sum_ring
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by cast_linarith : (S.card : ℝ) - 1 ≤ (s : ℝ) - 1) hμ)
        (l2NormSq_nonneg x)
      linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp hoff
  constructor <;> linarith

private lemma abs_entry_le_of_mutualCoherence {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) (v : Fin N → ℝ) (j : Fin N) :
    (1 + (mutualCoherence A).toReal) * |v j| ≤
      l2Norm (A.mulVec v) + (mutualCoherence A).toReal * l1Norm v := by
  set μ := (mutualCoherence A).toReal
  have hid : v j = (∑ i : Fin m, A i j * A.mulVec v i) -
      ∑ k ∈ Finset.univ.erase j, colInner A j k * v k := by
    have h := colInner_mulVec A j v
    rw [← Finset.add_sum_erase Finset.univ (fun k => colInner A j k * v k) (Finset.mem_univ j),
      colInner_self_eq_sum_sq, hunit j, one_mul] at h
    linarith
  have hcs : |∑ i : Fin m, A i j * A.mulVec v i| ≤ l2Norm (A.mulVec v) := by
    simpa only [l2Norm, l2NormSq, hunit j, Real.sqrt_one, one_mul] using
      abs_sum_mul_le_sqrt Finset.univ (fun i => A i j) (A.mulVec v)
  have hoff : |∑ k ∈ Finset.univ.erase j, colInner A j k * v k| ≤ μ * (l1Norm v - |v j|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.univ.erase j, |colInner A j k * v k|
        ≤ ∑ k ∈ Finset.univ.erase j, μ * |v k| := Finset.sum_le_sum fun k hk => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (abs_colInner_le_toReal_mutualCoherence hunit (Finset.mem_erase.mp hk).1.symm)
            (abs_nonneg _)
      _ = μ * (l1Norm v - |v j|) := by
          rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ j), l1Norm]
  linarith [hid ▸ abs_sub (∑ i : Fin m, A i j * A.mulVec v i)
    (∑ k ∈ Finset.univ.erase j, colInner A j k * v k)]

/-- **Donoho–Elad / Gribonval–Nielsen coherence-to-robust-NSP theorem** for `A` with unit-norm
columns (`HasUnitCols A`) and `2 s μ(A) < 1 + μ(A)` ([DonohoElad2003], [GribonvalNielsen2003],
[FoucartRauhut2013]). -/
theorem hasL1RobustNSP_of_mutualCoherence {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A)
    (hμ : 2 * (s : ℝ≥0∞) * mutualCoherence A < 1 + mutualCoherence A) :
    HasL1RobustNSP A s
      ((s : ℝ) * (mutualCoherence A).toReal /
        (1 + (mutualCoherence A).toReal - (s : ℝ) * (mutualCoherence A).toReal))
      ((s : ℝ) /
        (1 + (mutualCoherence A).toReal - (s : ℝ) * (mutualCoherence A).toReal)) := by
  set μ := (mutualCoherence A).toReal
  have hμR : 2 * (s : ℝ) * μ < 1 + μ :=
    (two_mul_mutualCoherence_lt_iff hunit.hasNonzeroCols).mp hμ
  have hμ0 : 0 ≤ μ := ENNReal.toReal_nonneg
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hD : 0 < 1 + μ - (s : ℝ) * μ := by nlinarith
  refine ⟨div_nonneg (mul_nonneg hs0 hμ0) hD.le, (div_lt_one hD).mpr (by linarith),
    div_nonneg hs0 hD.le, fun v S hS => ?_⟩
  have hsum : (1 + μ) * l1Norm (restrictSupport S v) ≤
      (S.card : ℝ) * (l2Norm (A.mulVec v) + μ * l1Norm v) := by
    rw [l1Norm_restrictSupport_eq, Finset.mul_sum, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ fun j _ => abs_entry_le_of_mutualCoherence hunit v j
  have h1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hS : (S.card : ℝ) ≤ s)
    (add_nonneg (l2Norm_nonneg (A.mulVec v)) (mul_nonneg hμ0 (l1Norm_nonneg v)))
  have hdiv := (le_div_iff₀ hD).mpr (by nlinarith [l1Norm_split S v] :
    l1Norm (restrictSupport S v) * (1 + μ - (s : ℝ) * μ) ≤
      (s : ℝ) * μ * l1Norm (restrictSupport Sᶜ v) + (s : ℝ) * l2Norm (A.mulVec v))
  simpa only [add_div, mul_div_right_comm] using hdiv

/-- Unique exact Basis Pursuit recovery of all `s`-sparse vectors for `A` with unit-norm columns
(`HasUnitCols A`) and `2 s μ(A) < 1 + μ(A)` ([DonohoElad2003], [GribonvalNielsen2003]). -/
theorem basisPursuit_unique_of_mutualCoherence {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A)
    (hμ : 2 * (s : ℝ≥0∞) * mutualCoherence A < 1 + mutualCoherence A)
    {x xHat : Fin N → ℝ} (hx : IsSparse s x) (hsol : IsBasisPursuitSol A (A.mulVec x) xHat) :
    xHat = x :=
  ((hasNullSpaceProperty_iff_basisPursuit_unique A).mp
    (hasL1RobustNSP_of_mutualCoherence hunit hμ).toNullSpaceProperty x hx).2 xHat hsol

private lemma ker_comp_eq_of_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (g : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hadj : ∀ u r, ∑ i : κ, f u i * r i = ∑ j : ι, u j * g r j) :
    LinearMap.ker (g.comp f) = LinearMap.ker f := by
  ext u
  simp only [LinearMap.mem_ker, LinearMap.comp_apply]
  refine ⟨fun hgf => ?_, fun hf => by rw [hf, map_zero]⟩
  have hsq : ∑ i : κ, f u i ^ 2 = 0 := by
    calc ∑ i : κ, f u i ^ 2 = ∑ i : κ, f u i * f u i := Finset.sum_congr rfl fun i _ => sq (f u i)
      _ = ∑ j : ι, u j * g (f u) j := hadj u (f u)
      _ = 0 := by simp only [hgf, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => sq_nonneg (f u k))).mp hsq i (Finset.mem_univ i))

private lemma exists_normalEq_on_support {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (S : Finset (Fin N)) (y : Fin m → ℝ) :
    ∃ x : Fin N → ℝ, (∀ j : Fin N, j ∉ S → x j = 0) ∧
      ∀ j ∈ S, ∑ i : Fin m, A i j * (y i - A.mulVec x i) = 0 := by
  let B : Matrix (Fin m) S ℝ := A.submatrix id Subtype.val
  let L : (S → ℝ) →ₗ[ℝ] (Fin m → ℝ) := B.mulVecLin
  let Lt : (Fin m → ℝ) →ₗ[ℝ] (S → ℝ) := B.transpose.mulVecLin
  have hadj : ∀ (u : S → ℝ) (r : Fin m → ℝ), ∑ i : Fin m, L u i * r i = ∑ j : S, u j * Lt r j :=
    fun u r => by
      sum_ring [L, Lt, B, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hkerG := ker_comp_eq_of_adjoint L Lt hadj
  have hkerH := ker_comp_eq_of_adjoint Lt L fun r u => by
    simpa only [mul_comm] using (hadj u r).symm
  have h1 := (LinearMap.ker (Lt.comp L)).finrank_quotient_add_finrank
  have h2 := (LinearMap.ker L).finrank_quotient_add_finrank
  have h3 := (LinearMap.ker (L.comp Lt)).finrank_quotient_add_finrank
  have h4 := (LinearMap.ker Lt).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (Lt.comp L).quotKerEquivRange, hkerG] at h1
  rw [LinearEquiv.finrank_eq L.quotKerEquivRange] at h2
  rw [LinearEquiv.finrank_eq (L.comp Lt).quotKerEquivRange, hkerH] at h3
  rw [LinearEquiv.finrank_eq Lt.quotKerEquivRange] at h4
  have hle := Submodule.finrank_mono (LinearMap.range_comp_le_range Lt L)
  have hy_mem : Lt y ∈ LinearMap.range (Lt.comp L) := by
    rw [Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range L Lt) (by omega)]
    exact LinearMap.mem_range_self Lt y
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hy_mem
  let x : Fin N → ℝ := fun j => if hj : j ∈ S then u ⟨j, hj⟩ else 0
  have hAx : A.mulVec x = L u := funext fun i => by
    simp only [Matrix.mulVec, dotProduct, L, B, Matrix.mulVecLin_apply, Matrix.submatrix_apply,
      id_eq, x]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by
      simp only [hj, ↓reduceDIte, mul_zero], ← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun j _ => by simp only [j.property, ↓reduceDIte]
  refine ⟨x, fun j hj => by simp only [x, hj, ↓reduceDIte], fun j hj => ?_⟩
  have h0 : Lt (y - L u) ⟨j, hj⟩ = 0 := by
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact (congrFun hu ⟨j, hj⟩).symm
  rw [hAx]
  simpa only [Lt, B, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Pi.sub_apply] using h0

/-- Noncomputable support-restricted least-squares estimator solving the normal equations on `S`. -/
noncomputable def leastSquaresOnSupport {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (S : Finset (Fin N)) (y : Fin m → ℝ) : Fin N → ℝ :=
  (exists_normalEq_on_support A S y).choose

/-- `leastSquaresOnSupport A S y` is supported in `S` and satisfies the normal equations
`⟨a_j, y - A x⟩ = 0` for every `j ∈ S`. -/
theorem leastSquaresOnSupport_spec {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (S : Finset (Fin N)) (y : Fin m → ℝ) :
    (∀ j : Fin N, j ∉ S → leastSquaresOnSupport A S y j = 0) ∧
      ∀ j ∈ S, ∑ i : Fin m, A i j * (y i - A.mulVec (leastSquaresOnSupport A S y) i) = 0 :=
  (exists_normalEq_on_support A S y).choose_spec

private lemma exists_max_col_corr {m N : ℕ} (hN : 0 < N) (A : Matrix (Fin m) (Fin N) ℝ)
    (r : Fin m → ℝ) :
    ∃ jStar : Fin N, ∀ j : Fin N,
      |∑ i : Fin m, A i j * r i| ≤ |∑ i : Fin m, A i jStar * r i| := by
  obtain ⟨jStar, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin N => |∑ i : Fin m, A i j * r i|) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact ⟨jStar, fun j => hmax j (Finset.mem_univ j)⟩

/-- State of Orthogonal Matching Pursuit: the selected column support and current estimate. -/
structure OMPState (N : ℕ) where
  /-- Currently selected column indices. -/
  support : Finset (Fin N)
  /-- Current support-restricted coefficient estimate. -/
  estimate : Fin N → ℝ

open scoped Classical in
/-- One step of Orthogonal Matching Pursuit (OMP) on `st : OMPState N` ([Tropp2004]).
Noncomputable specification choosing a maximum-correlation column and solving the normal
equations on the augmented support. -/
noncomputable def ompStep {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (y : Fin m → ℝ)
    (st : OMPState N) : OMPState N :=
  if hN : 0 < N then
    let r := y - A.mulVec st.estimate
    if r = 0 then st
    else
      let S' := insert (exists_max_col_corr hN A r).choose st.support
      ⟨S', leastSquaresOnSupport A S' y⟩
  else st

/-- `t`-step Orthogonal Matching Pursuit (`OMP`) specification starting from `(∅, 0)`
([Tropp2004]). -/
noncomputable def ompRun {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (t : ℕ) : Fin N → ℝ :=
  ((ompStep A y)^[t] ⟨∅, 0⟩).estimate

private lemma omp_corr_bounds {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} (hunit : HasUnitCols A)
    {T : Finset (Fin N)} {u : Fin N → ℝ} (hu_supp : ∀ j, j ∉ T → u j = 0)
    {jMax : Fin N} (hjMaxT : jMax ∈ T) (hjMax : ∀ j ∈ T, |u j| ≤ |u jMax|) :
    (1 - ((T.card : ℝ) - 1) * (mutualCoherence A).toReal) * |u jMax| ≤
        |∑ i : Fin m, A i jMax * A.mulVec u i| ∧
      ∀ j : Fin N, j ∉ T →
        |∑ i : Fin m, A i j * A.mulVec u i| ≤
          (T.card : ℝ) * (mutualCoherence A).toReal * |u jMax| := by
  set μ := (mutualCoherence A).toReal
  set M := |u jMax|
  have hcorr_eq : ∀ j : Fin N,
      ∑ i : Fin m, A i j * A.mulVec u i = ∑ k ∈ T, colInner A j k * u k := fun j =>
    (colInner_mulVec A j u).trans (Finset.sum_subset (Finset.subset_univ T) fun k _ hk => by
      simp only [hu_supp k hk, mul_zero]).symm
  have hoff_le : ∀ (j : Fin N) (U : Finset (Fin N)), U ⊆ T → j ∉ U →
      |∑ k ∈ U, colInner A j k * u k| ≤ (U.card : ℝ) * μ * M := fun j U hUT hjU => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ k ∈ U, |colInner A j k * u k| ≤ U.card • (μ * M) :=
      Finset.sum_le_card_nsmul U _ _ fun k hk => by
        rw [abs_mul]
        exact mul_le_mul (abs_colInner_le_toReal_mutualCoherence hunit fun h => hjU (h ▸ hk))
          (hjMax k (hUT hk)) (abs_nonneg _) ENNReal.toReal_nonneg
    simpa only [nsmul_eq_mul, mul_assoc] using hle
  refine ⟨?_, fun j hj => hcorr_eq j ▸ hoff_le j T Subset.rfl hj⟩
  rw [hcorr_eq jMax, ← Finset.add_sum_erase T _ hjMaxT, colInner_self_eq_sum_sq, hunit jMax,
    one_mul]
  have hoff := hoff_le jMax (T.erase jMax) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
  rw [Finset.card_erase_of_mem hjMaxT, Nat.cast_sub (Finset.card_pos.mpr ⟨jMax, hjMaxT⟩),
    Nat.cast_one] at hoff
  have htri := abs_sub_abs_le_abs_sub (u jMax) (-(∑ k ∈ T.erase jMax, colInner A jMax k * u k))
  rw [sub_neg_eq_add, abs_neg] at htri
  linarith

private lemma omp_step_selects_new_in_support {m N s : ℕ} (hN : 0 < N)
    {A : Matrix (Fin m) (Fin N) ℝ} (hunit : HasUnitCols A)
    (hμ : 2 * (s : ℝ≥0∞) * mutualCoherence A < 1 + mutualCoherence A)
    {x : Fin N → ℝ} {T : Finset (Fin N)} (hTcard : T.card ≤ s) (hT0 : ∀ j, j ∉ T → x j = 0)
    {st : OMPState N} (hsub : st.support ⊆ T) (hsupp : ∀ j, j ∉ st.support → st.estimate j = 0)
    (hnorm : ∀ j ∈ st.support, ∑ i : Fin m, A i j * (A.mulVec x i - A.mulVec st.estimate i) = 0)
    (hr : A.mulVec x - A.mulVec st.estimate ≠ 0) :
    let jStar := (exists_max_col_corr hN A (A.mulVec x - A.mulVec st.estimate)).choose
    jStar ∈ T ∧ jStar ∉ st.support := by
  set r := A.mulVec x - A.mulVec st.estimate
  set u := x - st.estimate
  have hu_supp : ∀ j, j ∉ T → u j = 0 := fun j hj => by
    simp only [u, Pi.sub_apply, hT0 j hj, hsupp j (fun h => hj (hsub h)), sub_zero]
  have hAu : A.mulVec u = r := Matrix.mulVec_sub A x st.estimate
  obtain ⟨j₀, hj₀T, hj₀ne⟩ : ∃ j ∈ T, u j ≠ 0 := by_contra fun hall => hr <| by
    push Not at hall
    have hu0 : u = 0 := funext fun j => if hj : j ∈ T then hall j hj else hu_supp j hj
    rw [← hAu, hu0, Matrix.mulVec_zero]
  obtain ⟨jMax, hjMaxT, hjMax⟩ := Finset.exists_max_image T (fun j => |u j|) ⟨j₀, hj₀T⟩
  have hMpos : 0 < |u jMax| := (abs_pos.mpr hj₀ne).trans_le (hjMax j₀ hj₀T)
  obtain ⟨hlow, hhigh⟩ := omp_corr_bounds hunit hu_supp hjMaxT hjMax
  rw [hAu] at hlow hhigh
  set μ := (mutualCoherence A).toReal
  have hμR : 2 * (s : ℝ) * μ < 1 + μ :=
    (two_mul_mutualCoherence_lt_iff hunit.hasNonzeroCols).mp hμ
  have hTμ : (T.card : ℝ) * μ < 1 - ((T.card : ℝ) - 1) * μ := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard : (T.card : ℝ) ≤ s)
      (ENNReal.toReal_nonneg : 0 ≤ μ)
    linarith
  set jStar := (exists_max_col_corr hN A r).choose
  have hjStar_max := (exists_max_col_corr hN A r).choose_spec
  have hjStar_pos : 0 < |∑ i : Fin m, A i jStar * r i| := by
    have := mul_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) T.card,
      ENNReal.toReal_nonneg (a := mutualCoherence A)] : 0 < 1 - ((T.card : ℝ) - 1) * μ) hMpos
    linarith [hjStar_max jMax]
  refine ⟨by_contra fun hnot => by nlinarith [hhigh jStar hnot, hjStar_max jMax], fun hmem => ?_⟩
  have hzero : ∑ i : Fin m, A i jStar * r i = 0 := hnorm jStar hmem
  rw [hzero, abs_zero] at hjStar_pos
  exact lt_irrefl 0 hjStar_pos

private lemma mulVec_eq_of_normalEq_on_support {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    {x z : Fin N → ℝ} {T : Finset (Fin N)}
    (hx0 : ∀ j, j ∉ T → x j = 0) (hz0 : ∀ j, j ∉ T → z j = 0)
    (hnorm : ∀ j ∈ T, ∑ i : Fin m, A i j * (A.mulVec x i - A.mulVec z i) = 0) :
    A.mulVec z = A.mulVec x := by
  have hsq0 : l2NormSq (A.mulVec (x - z)) = 0 := by
    have h1 : l2NormSq (A.mulVec (x - z)) =
        ∑ j : Fin N, (x j - z j) * ∑ i : Fin m, A i j * (A.mulVec x i - A.mulVec z i) := by
      sum_ring [l2NormSq, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec, dotProduct]
    rw [h1]
    exact Finset.sum_eq_zero fun j _ => by
      by_cases hj : j ∈ T
      · rw [hnorm j hj, mul_zero]
      · rw [hx0 j hj, hz0 j hj, sub_self, zero_mul]
  exact (sub_eq_zero.mp (Matrix.mulVec_sub A x z ▸ (l2NormSq_eq_zero_iff _).mp hsq0)).symm

/-- **Tropp (2004) exact OMP recovery theorem** for `A` with unit-norm columns (`HasUnitCols A`) and
`2 * s * μ(A) < 1 + μ(A)` ([Tropp2004]). Nonzero columns do not suffice, because `ompStep` compares
unnormalized correlations `|⟨a_j, r⟩|`, which favor long columns. -/
theorem ompRun_exact_recovery {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A)
    (hμ : 2 * (s : ℝ≥0∞) * mutualCoherence A < 1 + mutualCoherence A)
    {x : Fin N → ℝ} (hx : IsSparse s x) :
    ompRun A (A.mulVec x) s = x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact funext fun j => Fin.elim0 j
  obtain ⟨T, hTcard, hT0⟩ := hx
  set y := A.mulVec x
  have hnsp := (hasL1RobustNSP_of_mutualCoherence hunit hμ).toNullSpaceProperty
  have hinjT : ∀ z : Fin N → ℝ, (∀ j, j ∉ T → z j = 0) → A.mulVec z = y → z = x :=
    fun z hz hAz => by_contra fun hne => by
      have hlt := hnsp (z - x) (by simp only [Matrix.mulVec_sub, hAz, y, sub_self])
        (sub_ne_zero.mpr hne) T hTcard
      have hc : l1Norm (restrictSupport Tᶜ (z - x)) = 0 := by
        rw [l1Norm_restrictSupport_eq]
        exact Finset.sum_eq_zero fun j hj => by
          simp only [Pi.sub_apply, hz j (Finset.mem_compl.mp hj), hT0 j (Finset.mem_compl.mp hj),
            sub_zero, abs_zero]
      linarith [l1Norm_nonneg (restrictSupport T (z - x))]
  have hinv : ∀ t : ℕ,
      let st := (ompStep A y)^[t] ⟨∅, 0⟩
      st.support ⊆ T ∧ (∀ j, j ∉ st.support → st.estimate j = 0) ∧
        (∀ j ∈ st.support, ∑ i : Fin m, A i j * (y i - A.mulVec st.estimate i) = 0) ∧
        (y - A.mulVec st.estimate = 0 ∨ st.support.card = t) := by
    intro t
    induction t with
    | zero =>
      exact ⟨Finset.empty_subset T, fun _ _ => rfl,
        fun _ h => absurd h (Finset.notMem_empty _), Or.inr Finset.card_empty⟩
    | succ t ih =>
      obtain ⟨hsub, hsupp, hnorm, hterm⟩ := ih
      set st := (ompStep A y)^[t] ⟨∅, 0⟩
      rw [Function.iterate_succ_apply' (ompStep A y) t ⟨∅, 0⟩]
      dsimp only [ompStep]
      rw [dite_eq_left hN]
      by_cases hr : y - A.mulVec st.estimate = 0
      · rw [ite_eq_left hr]
        exact ⟨hsub, hsupp, hnorm, Or.inl hr⟩
      · rw [ite_eq_right hr]
        obtain ⟨hjT, hjNotS⟩ :=
          omp_step_selects_new_in_support hN hunit hμ hTcard hT0 hsub hsupp hnorm hr
        obtain ⟨hLSsupp, hLSnorm⟩ := leastSquaresOnSupport_spec A _ y
        refine ⟨Finset.insert_subset_iff.mpr ⟨hjT, hsub⟩, hLSsupp, hLSnorm, Or.inr ?_⟩
        rw [Finset.card_insert_of_notMem hjNotS, hterm.resolve_left hr]
  obtain ⟨hsub, hsupp, hnorm, hterm⟩ := hinv s
  set st := (ompStep A y)^[s] ⟨∅, 0⟩
  have hsuppT : ∀ j, j ∉ T → st.estimate j = 0 := fun j hj => hsupp j fun h => hj (hsub h)
  rcases hterm with hr0 | hcard
  · exact hinjT st.estimate hsuppT (sub_eq_zero.mp hr0).symm
  · exact hinjT st.estimate hsuppT (mulVec_eq_of_normalEq_on_support A hT0 hsuppT
      (Finset.eq_of_subset_of_card_le hsub (by omega) ▸ hnorm))

end Cslib.CompressedSensing
