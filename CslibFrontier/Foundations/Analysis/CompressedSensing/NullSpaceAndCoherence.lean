/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Null-Space Property, Mutual Coherence, Basis Pursuit, OMP, and Simplex Threshold Sharpness

Elementary, strictly zero-`Complex` (`assert_not_exists Complex`) deterministic recovery theory of
compressed sensing on `Fin N → ℝ`:

1. **Exact Null-Space Property (`HasNullSpaceProperty`):** exact equivalence with uniform unique
   Basis Pursuit (`ℓ₁`-minimization) recovery of all `s`-sparse vectors
   ([CohenDahmenDeVore2009], [FoucartRauhut2013]).
2. **Stable and noisy robust NSP (`HasL1RobustNSP`, `HasRobustNSP`):** Stechkin `1 / (2 √s)` tail
   bound, shell-partitioning inequalities (`∑_{k ≥ 1} ‖v_{S_k}‖₂ ≤ ‖v‖₁ / √s` and
   `∑_{k ≥ 2} ‖v_{S_k}‖₂ ≤ ‖v_{Tᶜ}‖₁ / √s`), and instance-optimal noisy `ℓ₁` and `ℓ₂` recovery
   bounds for quadratically constrained Basis Pursuit ([CohenDahmenDeVore2009],
   [FoucartRauhut2013]).
3. **Mutual coherence (`mutualCoherence`), Gershgorin RIP bridge (`HasRIP`), and exact
   `2 s μ(A) < 1 + μ(A)` recovery:** for matrices `A` with unit-norm columns (`HasUnitCols A`),
   the RIP bridge and uniform Basis Pursuit and `s`-step Orthogonal Matching Pursuit (`ompRun`)
   recovery ([DonohoElad2003], [GribonvalNielsen2003], [Tropp2004], [FoucartRauhut2013]), paired
   with the `(2s - 1) × (2s)` regular-simplex frame (`simplexSensingMatrix s`) meeting
   `2 s = 1 + μ(A)⁻¹` where both Basis Pursuit and OMP fail. The definition of
   `mutualCoherence` is normalized and covers any nonzero columns; these theorems do not.

## Design notes

* Lightweight coordinate definitions (`l1Norm`, `l2NormSq`, `l2Norm`, `restrictSupport`) on
  `Fin N → ℝ` are used rather than `EuclideanSpace ℝ (Fin N)` / `WithLp` so the module remains
  strictly real (`assert_not_exists Complex`), interoperates directly with `Matrix.mulVec`, and
  stays distinct from the uniform-expectation `Cslib.lpNorm` in
  `CslibFrontier.Foundations.Analysis.LpNorm`.
* `leastSquaresOnSupport`, `ompStep`, and `ompRun` are `noncomputable` mathematical
  specifications over `ℝ` (choosing a support-restricted normal-equation solution and a
  maximum-correlation column via `Classical.choose`), not executable algorithms or runtime bounds.

## Main definitions

* `Cslib.CompressedSensing.IsSparse`, `Cslib.CompressedSensing.bestSparseErrL1`,
  `Cslib.CompressedSensing.topSupport`: sparsity, best `s`-term `ℓ₁` approximation error, and
  canonical dominant `s`-support.
* `Cslib.CompressedSensing.IsBasisPursuitSol`, `Cslib.CompressedSensing.IsNoisyBasisPursuitSol`:
  equality- and quadratically constrained Basis Pursuit solutions.
* `Cslib.CompressedSensing.HasNullSpaceProperty`, `Cslib.CompressedSensing.HasL1RobustNSP`,
  `Cslib.CompressedSensing.HasRobustNSP`, `Cslib.CompressedSensing.HasRIP`: exact/robust
  null-space properties and the Restricted Isometry Property.
* `Cslib.CompressedSensing.HasNonzeroCols`, `Cslib.CompressedSensing.mutualCoherence`,
  `Cslib.CompressedSensing.OMPState`, `Cslib.CompressedSensing.ompStep`,
  `Cslib.CompressedSensing.ompRun`, `Cslib.CompressedSensing.simplexSensingMatrix`: nonzero-column
  predicate, `ℝ≥0∞`-valued mutual coherence, OMP specification, and the regular-simplex equiangular
  tight frame.

## Main results

* `Cslib.CompressedSensing.l2Norm_compl_topSupport_le`: Stechkin sharp `1 / (2 √s)` tail bound
  for `s ≥ 1`.
* `Cslib.CompressedSensing.exists_shell_partition_l2_sum_le`: shell-partitioning `ℓ₂`-to-`ℓ₁`
  inequalities.
* `Cslib.CompressedSensing.hasNullSpaceProperty_iff_basisPursuit_unique`: exact NSP equivalence
  with uniform unique Basis Pursuit recovery ([CohenDahmenDeVore2009], [FoucartRauhut2013]).
* `Cslib.CompressedSensing.HasL1RobustNSP.noisy_recovery_l1`,
  `Cslib.CompressedSensing.HasRobustNSP.noisy_recovery_l1`,
  `Cslib.CompressedSensing.HasRobustNSP.noisy_recovery_l2`: instance-optimal stable and noisy
  `ℓ₁`/`ℓ₂` recovery under robust NSP, with `s ≥ 1` for the `ℓ₂` bound ([FoucartRauhut2013]).
* `Cslib.CompressedSensing.hasRIP_of_mutualCoherence`: Gershgorin coherence-to-RIP bridge
  for unit-norm columns ([FoucartRauhut2013]).
* `Cslib.CompressedSensing.hasL1RobustNSP_of_mutualCoherence`,
  `Cslib.CompressedSensing.basisPursuit_unique_of_mutualCoherence`: coherence-to-robust-NSP and
  unique Basis Pursuit recovery for unit-norm columns under `2 s μ(A) < 1 + μ(A)`
  ([DonohoElad2003], [GribonvalNielsen2003]).
* `Cslib.CompressedSensing.ompRun_exact_recovery`: exact `s`-step OMP recovery for
  unit-norm columns under `2 s μ(A) < 1 + μ(A)` ([Tropp2004]).
* `Cslib.CompressedSensing.simplexSensingMatrix_hasUnitCols`,
  `Cslib.CompressedSensing.mutualCoherence_simplexSensingMatrix`,
  `Cslib.CompressedSensing.simplexSensingMatrix_sharp_failure`: unit-column property, exact
  `1 / (2s - 1)` mutual coherence, and sharpness of `2 s < 1 + μ(A)⁻¹` for both Basis Pursuit
  and OMP at every `s ≥ 1` ([DonohoElad2003], [Tropp2004], [FoucartRauhut2013]).

## References

* [CohenDahmenDeVore2009]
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

/-! ### 1. Finite-dimensional norms, sparsity, best `s`-term error, and shell inequalities -/

open scoped Classical in
/-- Support `{j : Fin N | x j ≠ 0}` of a real vector `x : Fin N → ℝ`. -/
@[expose] noncomputable def supportSet {N : ℕ} (x : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun j => x j ≠ 0

/-- A vector `x : Fin N → ℝ` is `s`-sparse if it vanishes outside a set of size at most `s`. -/
@[expose] def IsSparse {N : ℕ} (s : ℕ) (x : Fin N → ℝ) : Prop :=
  ∃ S : Finset (Fin N), S.card ≤ s ∧ ∀ j : Fin N, j ∉ S → x j = 0

/-- The zero vector is `s`-sparse for every sparsity level `s`. -/
theorem isSparse_zero {N s : ℕ} : IsSparse s (0 : Fin N → ℝ) :=
  ⟨∅, Nat.zero_le s, fun _ _ => rfl⟩

/-- Coordinate restriction of `x : Fin N → ℝ` to a subset `S : Finset (Fin N)`. -/
@[expose] noncomputable def restrictSupport {N : ℕ} (S : Finset (Fin N))
    (x : Fin N → ℝ) : Fin N → ℝ :=
  fun j => if j ∈ S then x j else 0

/-- The unnormalized coordinate `ℓ₁` norm `∑ j, |x j|` on `Fin N → ℝ`. -/
@[expose] noncomputable def l1Norm {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, |x j|

/-- The squared coordinate `ℓ₂` norm `∑ j, x j ^ 2` on `Fin N → ℝ`. -/
@[expose] noncomputable def l2NormSq {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, x j ^ 2

/-- The Euclidean `ℓ₂` norm `√(∑ j, x j ^ 2)` on `Fin N → ℝ`. -/
@[expose] noncomputable def l2Norm {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (l2NormSq x)

/-- Best `s`-sparse `ℓ₁` approximation error `σ_s(x)₁ = min_{|S| ≤ s} ∑_{j ∉ S} |x j|`. -/
@[expose] noncomputable def bestSparseErrL1 {N : ℕ} (s : ℕ) (x : Fin N → ℝ) : ℝ :=
  ((Finset.univ : Finset (Finset (Fin N))).filter fun S => S.card ≤ s).inf'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, Nat.zero_le s⟩⟩
    fun S => ∑ j ∈ Sᶜ, |x j|

/-- The coordinate `ℓ₁` norm is nonnegative. -/
theorem l1Norm_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The coordinate `ℓ₁` norm vanishes if and only if the vector is zero. -/
theorem l1Norm_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) : l1Norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (x k))).mp h j
      (Finset.mem_univ j)
    exact abs_eq_zero.mp hj
  · rintro rfl
    simp only [l1Norm, Pi.zero_apply, abs_zero, Finset.sum_const_zero]

/-- Negation preserves the coordinate `ℓ₁` norm. -/
theorem l1Norm_neg {N : ℕ} (x : Fin N → ℝ) : l1Norm (-x) = l1Norm x := by
  simp only [l1Norm, Pi.neg_apply, abs_neg]

/-- The `ℓ₁` norm of `restrictSupport S x` is the sum of `|x j|` over `S`. -/
theorem l1Norm_restrictSupport_eq {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    l1Norm (restrictSupport S x) = ∑ j ∈ S, |x j| := by
  simp only [l1Norm, restrictSupport, apply_ite abs, abs_zero, Finset.sum_ite_mem,
    Finset.univ_inter]

private lemma l1Norm_split {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    l1Norm (restrictSupport S x) + l1Norm (restrictSupport Sᶜ x) = l1Norm x := by
  rw [l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq, l1Norm, Finset.sum_add_sum_compl]

private lemma l1Norm_restrictSupport_le {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    l1Norm (restrictSupport S x) ≤ l1Norm x := by
  linarith [l1Norm_split S x, l1Norm_nonneg (restrictSupport Sᶜ x)]

/-- The squared coordinate `ℓ₂` norm is nonnegative. -/
theorem l2NormSq_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ l2NormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The coordinate `ℓ₂` norm is nonnegative. -/
theorem l2Norm_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ l2Norm x :=
  Real.sqrt_nonneg _

/-- Squaring `l2Norm x` recovers `l2NormSq x`. -/
theorem l2Norm_sq {N : ℕ} (x : Fin N → ℝ) : l2Norm x ^ 2 = l2NormSq x :=
  Real.sq_sqrt (l2NormSq_nonneg x)

/-- The squared `ℓ₂` norm of `restrictSupport S x` is the sum of `x j ^ 2` over `S`. -/
theorem l2NormSq_restrictSupport_eq {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ) :
    l2NormSq (restrictSupport S x) = ∑ j ∈ S, x j ^ 2 := by
  simp only [l2NormSq, restrictSupport]
  have : ∀ j : Fin N, (if j ∈ S then x j else 0) ^ 2 = if j ∈ S then x j ^ 2 else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]

/-- The squared coordinate `ℓ₂` norm vanishes if and only if the vector is zero. -/
theorem l2NormSq_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) : l2NormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x k))).mp h j
      (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp only [l2NormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]

/-- The coordinate `ℓ₂` norm vanishes if and only if the vector is zero. -/
theorem l2Norm_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) : l2Norm x = 0 ↔ x = 0 := by
  rw [l2Norm, Real.sqrt_eq_zero (l2NormSq_nonneg x), l2NormSq_eq_zero_iff]

/-- Finite-sum Cauchy–Schwarz inequality in square-root form. -/
theorem abs_sum_mul_le_sqrt {α : Type*} (S : Finset α) (a b : α → ℝ) :
    |∑ i ∈ S, a i * b i| ≤ Real.sqrt (∑ i ∈ S, a i ^ 2) * Real.sqrt (∑ i ∈ S, b i ^ 2) := by
  have ha : 0 ≤ ∑ i ∈ S, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i ∈ S, b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : |∑ i ∈ S, a i * b i| ^ 2 ≤
      (Real.sqrt (∑ i ∈ S, a i ^ 2) * Real.sqrt (∑ i ∈ S, b i ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact Finset.sum_mul_sq_le_sq_mul_sq S a b
  have hprod_nn : 0 ≤ Real.sqrt (∑ i ∈ S, a i ^ 2) * Real.sqrt (∑ i ∈ S, b i ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (∑ i ∈ S, a i * b i), hprod_nn]

/-- Triangle inequality for the coordinate `ℓ₂` norm. -/
theorem l2Norm_add_le {N : ℕ} (x y : Fin N → ℝ) :
    l2Norm (x + y) ≤ l2Norm x + l2Norm y := by
  have hinner : ∑ i : Fin N, x i * y i ≤ l2Norm x * l2Norm y :=
    (le_abs_self _).trans (abs_sum_mul_le_sqrt Finset.univ x y)
  have hsq : l2Norm (x + y) ^ 2 ≤ (l2Norm x + l2Norm y) ^ 2 := by
    rw [l2Norm_sq]
    have hexp : l2NormSq (x + y) = l2NormSq x + l2NormSq y + 2 * ∑ i : Fin N, x i * y i := by
      sum_ring [l2NormSq, Pi.add_apply]
    rw [hexp]
    nlinarith [l2Norm_sq x, l2Norm_sq y]
  nlinarith [l2Norm_nonneg (x + y), l2Norm_nonneg x, l2Norm_nonneg y]

/-- Negation preserves the coordinate `ℓ₂` norm. -/
theorem l2Norm_neg {N : ℕ} (x : Fin N → ℝ) : l2Norm (-x) = l2Norm x := by
  simp only [l2Norm, l2NormSq, Pi.neg_apply, neg_sq]

/-- Subadditivity of the coordinate `ℓ₂` norm under subtraction. -/
theorem l2Norm_sub_le_add {N : ℕ} (x y : Fin N → ℝ) :
    l2Norm (x - y) ≤ l2Norm x + l2Norm y := by
  rw [sub_eq_add_neg, ← l2Norm_neg y]
  exact l2Norm_add_le x (-y)

private lemma l2Norm_mulVec_sub_le_two_mul {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    {x xHat : Fin N → ℝ} {y : Fin m → ℝ} {ε : ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hxh : l2Norm (A.mulVec xHat - y) ≤ ε) :
    l2Norm (A.mulVec (xHat - x)) ≤ 2 * ε := by
  have hrew : A.mulVec (xHat - x) = (A.mulVec xHat - y) - (A.mulVec x - y) := by
    simp only [Matrix.mulVec_sub]
    funext i; simp only [Pi.sub_apply]; ring
  rw [hrew]
  linarith [l2Norm_sub_le_add (A.mulVec xHat - y) (A.mulVec x - y)]

private lemma l1Norm_restrictSupport_le_sqrt_card_mul_l2Norm {N : ℕ} (S : Finset (Fin N))
    (x : Fin N → ℝ) :
    l1Norm (restrictSupport S x) ≤ Real.sqrt S.card * l2Norm (restrictSupport S x) := by
  rw [l1Norm_restrictSupport_eq, l2Norm, l2NormSq_restrictSupport_eq]
  have h := abs_sum_mul_le_sqrt S (fun _ => (1 : ℝ)) (fun j => |x j|)
  have h1 : (∑ _j ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ j ∈ S, |x j| ^ 2 = ∑ j ∈ S, x j ^ 2 :=
    Finset.sum_congr rfl fun j _ => sq_abs (x j)
  have h3 : ∑ j ∈ S, (1 : ℝ) * |x j| = ∑ j ∈ S, |x j| :=
    Finset.sum_congr rfl fun j _ => one_mul _
  rw [h1, h2, h3, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
  exact h

/-- A vector `x` is `s`-sparse if and only if its support has cardinality at most `s`. -/
theorem isSparse_iff_card_supportSet_le {N s : ℕ} (x : Fin N → ℝ) :
    IsSparse s x ↔ (supportSet x).card ≤ s := by
  classical
  constructor
  · rintro ⟨S, hS, h0⟩
    have hsub : supportSet x ⊆ S := by
      intro j hj
      simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_contra hnot
      exact hj (h0 j hnot)
    exact (Finset.card_le_card hsub).trans hS
  · intro hcard
    refine ⟨supportSet x, hcard, fun j hj => ?_⟩
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact hj

/-- The best `s`-sparse `ℓ₁` approximation error is bounded by `‖x - z‖₁` for every `s`-sparse
`z`. -/
theorem bestSparseErrL1_le_l1Norm_sub {N s : ℕ} (x z : Fin N → ℝ) (hz : IsSparse s z) :
    bestSparseErrL1 s x ≤ l1Norm (x - z) := by
  obtain ⟨S, hS, h0⟩ := hz
  have hmem : S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun T => T.card ≤ s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  have hinf : bestSparseErrL1 s x ≤ ∑ j ∈ Sᶜ, |x j| :=
    Finset.inf'_le (fun T => ∑ j ∈ Tᶜ, |x j|) hmem
  have heq : ∑ j ∈ Sᶜ, |x j| = ∑ j ∈ Sᶜ, |(x - z) j| := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Pi.sub_apply, h0 j (Finset.mem_compl.mp hj), sub_zero]
  have hle : ∑ j ∈ Sᶜ, |(x - z) j| ≤ l1Norm (x - z) := by
    rw [← l1Norm_restrictSupport_eq]
    exact l1Norm_restrictSupport_le Sᶜ (x - z)
  linarith

/-- The best `s`-sparse `ℓ₁` error vanishes if and only if `x` is `s`-sparse. -/
theorem bestSparseErrL1_eq_zero_iff {N s : ℕ} (x : Fin N → ℝ) :
    bestSparseErrL1 s x = 0 ↔ IsSparse s x := by
  constructor
  · intro h0
    let F : Finset (Finset (Fin N)) :=
      (Finset.univ : Finset (Finset (Fin N))).filter fun T => T.card ≤ s
    have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, Nat.zero_le s⟩⟩
    obtain ⟨S, hSmem, hSeq⟩ := Finset.exists_mem_eq_inf' hFne (fun T => ∑ j ∈ Tᶜ, |x j|)
    have hsum0 : ∑ j ∈ Sᶜ, |x j| = 0 := by
      have : bestSparseErrL1 s x = ∑ j ∈ Sᶜ, |x j| := hSeq
      linarith
    refine ⟨S, (Finset.mem_filter.mp hSmem).2, fun j hj => ?_⟩
    have hja := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (x k))).mp hsum0 j
      (Finset.mem_compl.mpr hj)
    exact abs_eq_zero.mp hja
  · intro hx
    have hle : bestSparseErrL1 s x ≤ l1Norm (x - x) := bestSparseErrL1_le_l1Norm_sub x x hx
    have h0 : l1Norm (x - x) = 0 := by rw [sub_self, l1Norm_eq_zero_iff]
    have hge : 0 ≤ bestSparseErrL1 s x :=
      Finset.le_inf' _ _ fun S _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

/-- Any dominant set `T ⊆ R` of size `min s R.card` maximizes `∑ j ∈ S, g j` over `S ⊆ R`,
`S.card ≤ T.card` for every nonnegative `g` obeying the same dominance inequality. -/
private lemma sum_le_of_dominant {α : Type*} [DecidableEq α] {R T S : Finset α}
    (hSR : S ⊆ R) (hcard : S.card ≤ T.card)
    {g : α → ℝ} (hg : ∀ a, 0 ≤ g a) (hdom : ∀ i ∈ T, ∀ j ∈ R \ T, g j ≤ g i) :
    ∑ j ∈ S, g j ≤ ∑ i ∈ T, g i := by
  have hSsplit : ∑ j ∈ S, g j = ∑ j ∈ S \ T, g j + ∑ j ∈ S ∩ T, g j := by
    rw [← Finset.sum_union (disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hTsplit : ∑ i ∈ T, g i = ∑ i ∈ T \ S, g i + ∑ i ∈ S ∩ T, g i := by
    rw [Finset.inter_comm S T, ← Finset.sum_union (disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have hcard_diff : (S \ T).card ≤ (T \ S).card := by finset_card
  rw [hSsplit, hTsplit]
  refine add_le_add ?_ le_rfl
  by_cases hne : (S \ T).Nonempty
  · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (S \ T) g hne
    have hj₀RT : j₀ ∈ R \ T := Finset.mem_sdiff.mpr
      ⟨hSR (Finset.mem_sdiff.mp hj₀).1, (Finset.mem_sdiff.mp hj₀).2⟩
    have h1 : ∑ j ∈ S \ T, g j ≤ ((S \ T).card : ℝ) * g j₀ := by
      calc ∑ j ∈ S \ T, g j ≤ ∑ _j ∈ S \ T, g j₀ := Finset.sum_le_sum fun j hj => hmax j hj
        _ = ((S \ T).card : ℝ) * g j₀ := by simp only [Finset.sum_const, nsmul_eq_mul]
    have h2 : ((S \ T).card : ℝ) * g j₀ ≤ ((T \ S).card : ℝ) * g j₀ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) (hg j₀)
    have h3 : ((T \ S).card : ℝ) * g j₀ ≤ ∑ i ∈ T \ S, g i := by
      calc ((T \ S).card : ℝ) * g j₀ = ∑ _i ∈ T \ S, g j₀ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ T \ S, g i :=
            Finset.sum_le_sum fun i hi => hdom i (Finset.mem_sdiff.mp hi).1 j₀ hj₀RT
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact Finset.sum_nonneg fun _ _ => hg _

/-- Existence of a top-`min s R.card` dominant subset inside any finset `R`. -/
private lemma exists_dominant_subset {α : Type*} [DecidableEq α] (s : ℕ) (R : Finset α)
    (g : α → ℝ) :
    ∃ A : Finset α, A ⊆ R ∧ A.card = min s R.card ∧
      ∀ i ∈ A, ∀ j ∈ R \ A, g j ≤ g i := by
  have hne : (R.powersetCard (min s R.card)).Nonempty := by
    obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right s R.card)
    exact ⟨A₀, Finset.mem_powersetCard.mpr ⟨hA₀sub, hA₀card⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image (R.powersetCard (min s R.card))
    (fun B => ∑ k ∈ B, g k) hne
  obtain ⟨hAR, hAcard⟩ := Finset.mem_powersetCard.mp hAmem
  refine ⟨A, hAR, hAcard, fun i hi j hj => ?_⟩
  obtain ⟨hjR, hjnotA⟩ := Finset.mem_sdiff.mp hj
  let A' : Finset α := insert j (A.erase i)
  have hjnotE : j ∉ A.erase i := fun h => hjnotA (Finset.mem_of_mem_erase h)
  have hA'sub : A' ⊆ R := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hjR
    · exact hAR (Finset.mem_of_mem_erase hk')
  have hA'card : A'.card = min s R.card := by dsimp only [A']; finset_card
  have hle := hAmax A' (Finset.mem_powersetCard.mpr ⟨hA'sub, hA'card⟩)
  have hsumA' : ∑ k ∈ A', g k = g j + ∑ k ∈ A.erase i, g k := Finset.sum_insert hjnotE
  have hsumA : ∑ k ∈ A, g k = g i + ∑ k ∈ A.erase i, g k := (Finset.add_sum_erase A g hi).symm
  linarith

private lemma exists_topSupport {N : ℕ} (s : ℕ) (x : Fin N → ℝ) :
    ∃ T : Finset (Fin N), T.card = min s N ∧
      (∀ i ∈ T, ∀ j ∈ Tᶜ, |x j| ≤ |x i|) ∧
      bestSparseErrL1 s x = l1Norm (restrictSupport Tᶜ x) ∧
      ∀ S : Finset (Fin N), S.card ≤ s →
        l2Norm (restrictSupport S x) ≤ l2Norm (restrictSupport T x) := by
  obtain ⟨T, _, hTcard0, hdom0⟩ := exists_dominant_subset s (Finset.univ : Finset (Fin N))
    (fun j => |x j|)
  have hTcard : T.card = min s N := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hTcard0
  have hdom : ∀ i ∈ T, ∀ j ∈ Tᶜ, |x j| ≤ |x i| := fun i hi j hj =>
    hdom0 i hi j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.mem_compl.mp hj⟩)
  refine ⟨T, hTcard, hdom, ?_, ?_⟩
  · rw [l1Norm_restrictSupport_eq]
    refine le_antisymm ?_ ?_
    · exact Finset.inf'_le (fun S => ∑ j ∈ Sᶜ, |x j|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega⟩)
    · refine Finset.le_inf' _ _ fun S hSmem => ?_
      have hScard : S.card ≤ T.card := by
        have h1 : S.card ≤ s := (Finset.mem_filter.mp hSmem).2
        have h2 : S.card ≤ N := by
          simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
        omega
      have hsumS : ∑ j ∈ S, |x j| ≤ ∑ i ∈ T, |x i| :=
        sum_le_of_dominant (Finset.subset_univ S) hScard (fun _ => abs_nonneg _) hdom0
      linarith [Finset.sum_add_sum_compl S (fun j => |x j|),
        Finset.sum_add_sum_compl T (fun j => |x j|)]
  · intro S hS
    rw [l2Norm, l2Norm]
    refine Real.sqrt_le_sqrt ?_
    rw [l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq]
    have hScard : S.card ≤ T.card := by
      have h2 : S.card ≤ N := by
        simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
      omega
    refine sum_le_of_dominant (Finset.subset_univ S) hScard
      (fun _ => sq_nonneg _) fun i hi j hj => ?_
    have hji : |x j| ≤ |x i| := hdom0 i hi j hj
    nlinarith [sq_abs (x j), sq_abs (x i), abs_nonneg (x j), abs_nonneg (x i)]

/-- Canonical top-`s` dominant support of `x : Fin N → ℝ`. -/
noncomputable def topSupport {N : ℕ} (s : ℕ) (x : Fin N → ℝ) : Finset (Fin N) :=
  (exists_topSupport s x).choose

/-- Defining properties of `topSupport s x`: cardinality `min s N`, coordinatewise dominance over
its complement, realization of `bestSparseErrL1 s x`, and `ℓ₂`-maximality among sets of size at
most `s`. -/
theorem topSupport_spec {N : ℕ} (s : ℕ) (x : Fin N → ℝ) :
    (topSupport s x).card = min s N ∧
      (∀ i ∈ topSupport s x, ∀ j ∈ (topSupport s x)ᶜ, |x j| ≤ |x i|) ∧
      bestSparseErrL1 s x = l1Norm (restrictSupport (topSupport s x)ᶜ x) ∧
      ∀ S : Finset (Fin N), S.card ≤ s →
        l2Norm (restrictSupport S x) ≤ l2Norm (restrictSupport (topSupport s x) x) :=
  (exists_topSupport s x).choose_spec

/-- **Stechkin sharp `1 / (2 √s)` tail bound** outside `topSupport s v`, for `s ≥ 1`
([FoucartRauhut2013]). -/
theorem l2Norm_compl_topSupport_le {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ) :
    l2Norm (restrictSupport (topSupport s v)ᶜ v) ≤ l1Norm v / (2 * Real.sqrt s) := by
  obtain ⟨hTcard, hdom, _, _⟩ := topSupport_spec s v
  set T := topSupport s v
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  by_cases hNs : N ≤ s
  · have hTuniv : T = Finset.univ :=
      Finset.eq_univ_of_card T (by rw [Fintype.card_fin, hTcard]; omega)
    rw [hTuniv, Finset.compl_univ, l2Norm, l2NormSq_restrictSupport_eq, Finset.sum_empty,
      Real.sqrt_zero]
    exact div_nonneg (l1Norm_nonneg v) (by positivity)
  · have hTs : T.card = s := by omega
    set a := l1Norm (restrictSupport T v)
    set b := l1Norm (restrictSupport Tᶜ v)
    have hab : a + b = l1Norm v := l1Norm_split T v
    have hbound : ∀ j ∈ Tᶜ, |v j| ≤ a / s := fun j hj => by
      have hsum : (s : ℝ) * |v j| ≤ a := by
        calc (s : ℝ) * |v j| = (T.card : ℝ) * |v j| := by rw [hTs]
          _ = ∑ _i ∈ T, |v j| := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ T, |v i| := Finset.sum_le_sum fun i hi => hdom i hi j hj
          _ = a := (l1Norm_restrictSupport_eq T v).symm
      exact (le_div_iff₀ hs_pos).mpr (by linarith)
    have hsq : l2NormSq (restrictSupport Tᶜ v) ≤ (l1Norm v / (2 * Real.sqrt s)) ^ 2 := by
      rw [l2NormSq_restrictSupport_eq]
      have h1 : ∑ j ∈ Tᶜ, v j ^ 2 ≤ (a / s) * b := by
        calc ∑ j ∈ Tᶜ, v j ^ 2 = ∑ j ∈ Tᶜ, |v j| * |v j| :=
              Finset.sum_congr rfl fun j _ => by rw [← sq, sq_abs]
          _ ≤ ∑ j ∈ Tᶜ, (a / s) * |v j| :=
              Finset.sum_le_sum fun j hj =>
                mul_le_mul_of_nonneg_right (hbound j hj) (abs_nonneg _)
          _ = (a / s) * b := by rw [← Finset.mul_sum, ← l1Norm_restrictSupport_eq]
      have hamgm : 4 * (a * b) ≤ (l1Norm v) ^ 2 := by rw [← hab]; nlinarith [sq_nonneg (a - b)]
      have h2 : (a / s) * b ≤ (l1Norm v) ^ 2 / (4 * s) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hs_pos (by positivity)]; nlinarith
      have h3 : (l1Norm v) ^ 2 / (4 * (s : ℝ)) = (l1Norm v / (2 * Real.sqrt s)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le]; ring
      linarith
    rw [l2Norm]
    exact Real.sqrt_le_iff.mpr ⟨div_nonneg (l1Norm_nonneg v) (by positivity), hsq⟩

private lemma finCons_pairwise_disjoint {α : Type*} [DecidableEq α] {L' : ℕ}
    {A R' : Finset α} {P' : Fin L' → Finset α} (hdisj : Disjoint A R')
    (hPdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (P' k₁) (P' k₂))
    (hPunion : Finset.univ.biUnion P' = R') :
    ∀ k₁ k₂ : Fin (L' + 1), k₁ ≠ k₂ →
      Disjoint ((Fin.cons A P' : Fin (L' + 1) → Finset α) k₁)
        ((Fin.cons A P' : Fin (L' + 1) → Finset α) k₂) := by
  intro k₁ k₂ hne
  have hsub : ∀ k', P' k' ⊆ R' := fun k' =>
    hPunion ▸ Finset.subset_biUnion_of_mem P' (Finset.mem_univ k')
  cases k₁ using Fin.cases with
  | zero =>
    cases k₂ using Fin.cases with
    | zero => exact absurd rfl hne
    | succ k₂' =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact Disjoint.mono_right (hsub k₂') hdisj
  | succ k₁' =>
    cases k₂ using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (Disjoint.mono_right (hsub k₁') hdisj).symm
    | succ k₂' =>
      simp only [Fin.cons_succ]
      exact hPdisj k₁' k₂' (fun h => hne (congrArg Fin.succ h))

private lemma finCons_biUnion_eq {α : Type*} [DecidableEq α] {L' : ℕ}
    {A R : Finset α} {P' : Fin L' → Finset α} (hAR : A ⊆ R)
    (hPunion : Finset.univ.biUnion P' = R \ A) :
    Finset.univ.biUnion (Fin.cons A P' : Fin (L' + 1) → Finset α) = R := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hx⟩
    cases k using Fin.cases with
    | zero => exact hAR (by simpa only [Fin.cons_zero] using hx)
    | succ k' =>
      simp only [Fin.cons_succ] at hx
      have hsub : P' k' ⊆ R \ A := hPunion ▸ Finset.subset_biUnion_of_mem P' (Finset.mem_univ _)
      exact (Finset.mem_sdiff.mp (hsub hx)).1
  · intro hxR
    by_cases hxA : x ∈ A
    · exact ⟨0, by simpa only [Fin.cons_zero] using hxA⟩
    · have hxRA : x ∈ R \ A := Finset.mem_sdiff.mpr ⟨hxR, hxA⟩
      rw [← hPunion] at hxRA
      obtain ⟨k', _, hxk'⟩ := Finset.mem_biUnion.mp hxRA
      exact ⟨k'.succ, by simpa only [Fin.cons_succ] using hxk'⟩

private lemma finCons_mono {α : Type*} [DecidableEq α] {L' : ℕ}
    {A R' : Finset α} {P' : Fin L' → Finset α} {g : α → ℝ}
    (hPunion : Finset.univ.biUnion P' = R')
    (hAdom : ∀ i ∈ A, ∀ j ∈ R', g j ≤ g i)
    (hPmono : ∀ k₁ k₂ : Fin L', k₁.val < k₂.val → ∀ i ∈ P' k₁, ∀ j ∈ P' k₂, g j ≤ g i) :
    ∀ k₁ k₂ : Fin (L' + 1), k₁.val < k₂.val →
      ∀ i ∈ (Fin.cons A P' : Fin (L' + 1) → Finset α) k₁,
      ∀ j ∈ (Fin.cons A P' : Fin (L' + 1) → Finset α) k₂, g j ≤ g i := by
  intro k₁ k₂ hlt_k i hi j hj
  cases k₁ using Fin.cases with
  | zero =>
    cases k₂ using Fin.cases with
    | zero => simp only [Fin.val_zero] at hlt_k; omega
    | succ k₂' =>
      simp only [Fin.cons_zero] at hi
      simp only [Fin.cons_succ] at hj
      exact hAdom i hi j (hPunion ▸ Finset.subset_biUnion_of_mem P' (Finset.mem_univ _) hj)
  | succ k₁' =>
    cases k₂ using Fin.cases with
    | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt_k; omega
    | succ k₂' =>
      simp only [Fin.cons_succ] at hi hj
      exact hPmono k₁' k₂' (by simp only [Fin.val_succ] at hlt_k; omega) i hi j hj

/-- Recursive ordered partition of a finset `R` into nonincreasing shells of size at most `s`, for
`s ≥ 1`. -/
private lemma exists_ordered_shells {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ)
    (R : Finset (Fin N)) :
    ∃ (L : ℕ) (P : Fin L → Finset (Fin N)),
      (∀ k, (P k).card ≤ s) ∧
      (∀ k : Fin L, k.val + 1 < L → (P k).card = s) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
      Finset.univ.biUnion P = R ∧
      (∀ k₁ k₂ : Fin L, k₁.val < k₂.val → ∀ i ∈ P k₁, ∀ j ∈ P k₂, |v j| ≤ |v i|) := by
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    by_cases hR : R = ∅
    · subst hR
      refine ⟨0, Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k,
        fun k => Fin.elim0 k, ?_, fun k => Fin.elim0 k⟩
      simp only [Finset.univ_eq_empty, Finset.biUnion_empty]
    · have hRne : R.Nonempty := Finset.ne_empty_iff_nonempty.mp hR
      obtain ⟨A, hAR, hAcard, hAdom⟩ := exists_dominant_subset s R (fun j => |v j|)
      have hApos : 0 < A.card := by
        have hRpos : 0 < R.card := Finset.card_pos.mpr hRne
        omega
      have hlt : (R \ A).card < n := by
        have hsum := Finset.card_sdiff_add_card_eq_card hAR
        omega
      by_cases hRA : R \ A = ∅
      · have hAeq : A = R := Finset.Subset.antisymm hAR (Finset.sdiff_eq_empty_iff_subset.mp hRA)
        refine ⟨1, fun _ => A, fun _ => by dsimp only; omega, fun k hk => by omega,
          fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne, ?_,
          fun k₁ k₂ hlt_k => by omega⟩
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, exists_const, hAeq]
      · have hRAne : (R \ A).Nonempty := Finset.ne_empty_iff_nonempty.mp hRA
        have hAfull : A.card = s := by
          have hsum := Finset.card_sdiff_add_card_eq_card hAR
          have hpos : 0 < (R \ A).card := Finset.card_pos.mpr hRAne
          omega
        obtain ⟨L', P', hPcard, hPfull, hPdisj, hPunion, hPmono⟩ := ih _ hlt (R \ A) rfl
        refine ⟨L' + 1, Fin.cons A P', ?_, ?_,
          finCons_pairwise_disjoint Finset.disjoint_sdiff hPdisj hPunion,
          finCons_biUnion_eq hAR hPunion, finCons_mono hPunion hAdom hPmono⟩
        · intro k
          cases k using Fin.cases with
          | zero => simp only [Fin.cons_zero]; omega
          | succ k' => exact hPcard k'
        · intro k hk
          cases k using Fin.cases with
          | zero => simp only [Fin.cons_zero]; exact hAfull
          | succ k' =>
            simp only [Fin.cons_succ]
            exact hPfull k' (by simp only [Fin.val_succ] at hk; omega)

/-- Single-shell `ℓ₂`-to-`ℓ₁` dominance bound: if `A` has exact size `s` and dominates `B` of size
at most `s`, then `‖v_B‖₂ ≤ ‖v_A‖₁ / √s`. -/
private lemma l2Norm_shell_le_l1Norm_div_sqrt {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ)
    {A B : Finset (Fin N)} (hA : A.card = s) (hB : B.card ≤ s)
    (hdom : ∀ i ∈ A, ∀ j ∈ B, |v j| ≤ |v i|) :
    l2Norm (restrictSupport B v) ≤ l1Norm (restrictSupport A v) / Real.sqrt s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hpoint : ∀ j ∈ B, |v j| ≤ l1Norm (restrictSupport A v) / s := fun j hj => by
    have hsum : (s : ℝ) * |v j| ≤ l1Norm (restrictSupport A v) := by
      calc (s : ℝ) * |v j| = (A.card : ℝ) * |v j| := by rw [hA]
        _ = ∑ _i ∈ A, |v j| := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ A, |v i| := Finset.sum_le_sum fun i hi => hdom i hi j hj
        _ = l1Norm (restrictSupport A v) := (l1Norm_restrictSupport_eq A v).symm
    exact (le_div_iff₀ hs_pos).mpr (by linarith)
  have hsq : l2NormSq (restrictSupport B v) ≤ (l1Norm (restrictSupport A v) / Real.sqrt s) ^ 2 := by
    rw [l2NormSq_restrictSupport_eq]
    have h1 : ∑ j ∈ B, v j ^ 2 ≤ (B.card : ℝ) * (l1Norm (restrictSupport A v) / s) ^ 2 := by
      calc ∑ j ∈ B, v j ^ 2 = ∑ j ∈ B, |v j| ^ 2 :=
            Finset.sum_congr rfl fun j _ => (sq_abs (v j)).symm
        _ ≤ ∑ _j ∈ B, (l1Norm (restrictSupport A v) / s) ^ 2 :=
            Finset.sum_le_sum fun j hj => by nlinarith [hpoint j hj, abs_nonneg (v j)]
        _ = (B.card : ℝ) * (l1Norm (restrictSupport A v) / s) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul]
    have h2 : (B.card : ℝ) * (l1Norm (restrictSupport A v) / s) ^ 2 ≤
        (s : ℝ) * (l1Norm (restrictSupport A v) / s) ^ 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (sq_nonneg _)
    have h3 : (s : ℝ) * (l1Norm (restrictSupport A v) / s) ^ 2 =
        (l1Norm (restrictSupport A v) / Real.sqrt s) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hs_pos.le]; field_simp [hs_pos.ne']
    linarith
  rw [l2Norm]
  exact Real.sqrt_le_iff.mpr ⟨div_nonneg (l1Norm_nonneg _) hsqrt_pos.le, hsq⟩

private lemma sum_shells_l2Norm_le_l1Norm_div_sqrt {N s M : ℕ} (v : Fin N → ℝ)
    {R : Finset (Fin N)} {Q : Fin (M + 1) → Finset (Fin N)}
    (hQdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Q k₁) (Q k₂))
    (hQunion : Finset.univ.biUnion Q = R)
    (hstep : ∀ k : Fin M,
      l2Norm (restrictSupport (Q k.succ) v) ≤
        l1Norm (restrictSupport (Q k.castSucc) v) / Real.sqrt s) :
    ∑ k : Fin M, l2Norm (restrictSupport (Q k.succ) v) ≤
      l1Norm (restrictSupport R v) / Real.sqrt s := by
  have hsum1 : ∑ k : Fin M, l2Norm (restrictSupport (Q k.succ) v) ≤
      (∑ k : Fin M, l1Norm (restrictSupport (Q k.castSucc) v)) / Real.sqrt s := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => by simpa only [div_eq_mul_inv] using hstep k
  have hpart : ∑ k : Fin (M + 1), l1Norm (restrictSupport (Q k) v) =
      l1Norm (restrictSupport R v) := by
    simp_rw [l1Norm_restrictSupport_eq]
    rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hne => hQdisj k₁ k₂ hne), hQunion]
  have hsum2 : ∑ k : Fin M, l1Norm (restrictSupport (Q k.castSucc) v) ≤
      l1Norm (restrictSupport R v) := by
    rw [← hpart, Fin.sum_univ_castSucc]
    linarith [l1Norm_nonneg (restrictSupport (Q (Fin.last M)) v)]
  exact hsum1.trans (div_le_div_of_nonneg_right hsum2 (Real.sqrt_nonneg _))

/-- **Shell-partitioning inequality** ([FoucartRauhut2013]): for any `s ≥ 1` and `v : Fin N → ℝ`,
`Fin N` partitions into pairwise disjoint shells `S : Fin K → Finset (Fin N)` of card `≤ s` with
`S ⟨0, hK⟩ = topSupport s v`, satisfying `∑_{k ≥ 1} ‖v_{S_k}‖₂ ≤ l1Norm v / √s` and
`∑_{k ≥ 2} ‖v_{S_k}‖₂ ≤ l1Norm (restrictSupport (topSupport s v)ᶜ v) / √s`. -/
theorem exists_shell_partition_l2_sum_le {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ) :
    ∃ (K : ℕ) (hK : 1 ≤ K) (S : Fin K → Finset (Fin N)),
      (∀ k, (S k).card ≤ s) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂)) ∧
      Finset.univ.biUnion S = Finset.univ ∧
      S ⟨0, hK⟩ = topSupport s v ∧
      (∑ k : Fin K, if k.val = 0 then (0 : ℝ) else l2Norm (restrictSupport (S k) v)) ≤
        l1Norm v / Real.sqrt s ∧
      (∑ k : Fin K, if k.val ≤ 1 then (0 : ℝ) else l2Norm (restrictSupport (S k) v)) ≤
        l1Norm (restrictSupport (topSupport s v)ᶜ v) / Real.sqrt s := by
  obtain ⟨hTcard, hTdom, _, _⟩ := topSupport_spec s v
  set T := topSupport s v
  obtain ⟨L, P, hPcard, hPfull, hPdisj, hPunion, hPmono⟩ := exists_ordered_shells hs v Tᶜ
  let S : Fin (L + 1) → Finset (Fin N) := Fin.cons T P
  have hSdisj := finCons_pairwise_disjoint disjoint_compl_right hPdisj hPunion
  have hSunion : Finset.univ.biUnion S = Finset.univ :=
    finCons_biUnion_eq (Finset.subset_univ T) (Finset.compl_eq_univ_sdiff T ▸ hPunion)
  have hstepS : ∀ k : Fin L,
      l2Norm (restrictSupport (S k.succ) v) ≤
        l1Norm (restrictSupport (S k.castSucc) v) / Real.sqrt s := fun k => by
    simp only [S, Fin.cons_succ]
    by_cases hk0 : k.val = 0
    · have hkc : k.castSucc = 0 := Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero, hk0])
      rw [hkc, Fin.cons_zero]
      by_cases hPk : P k = ∅
      · rw [hPk, l2Norm, l2NormSq_restrictSupport_eq, Finset.sum_empty, Real.sqrt_zero]
        exact div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)
      · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hPk
        have hTc_pos : 0 < Tᶜ.card := Finset.card_pos.mpr
          ⟨x, hPunion ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hx⟩⟩
        have hTs : T.card = s := by
          have hcard := Finset.card_add_card_compl T; rw [Fintype.card_fin] at hcard; omega
        exact l2Norm_shell_le_l1Norm_div_sqrt hs v hTs (hPcard k) fun i hi j hj =>
          hTdom i hi j (hPunion ▸ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hj⟩)
    · let k' : Fin L := ⟨k.val - 1, by omega⟩
      have hkc : k.castSucc = k'.succ := Fin.ext (by
        simp only [Fin.val_castSucc, Fin.val_succ, k']; omega)
      rw [hkc, Fin.cons_succ]
      exact l2Norm_shell_le_l1Norm_div_sqrt hs v (hPfull k' (by simp only [k']; omega)) (hPcard k)
        (hPmono k' k (by simp only [k']; omega))
  refine ⟨L + 1, Nat.succ_pos L, S, ?_, hSdisj, hSunion, rfl, ?_, ?_⟩
  · intro k; cases k using Fin.cases with
    | zero => simp only [S, Fin.cons_zero]; omega
    | succ k' => exact hPcard k'
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero]
    have h1 := sum_shells_l2Norm_le_l1Norm_div_sqrt v hSdisj hSunion hstepS
    rw [l1Norm_restrictSupport_eq] at h1
    exact h1
  · rw [Fin.sum_univ_succ]
    simp only [S, Fin.val_zero, Nat.zero_le, ↓reduceIte, zero_add, Fin.val_succ, Fin.cons_succ]
    cases L with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact div_nonneg (l1Norm_nonneg _) (Real.sqrt_nonneg _)
    | succ L' =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.le_refl, ↓reduceIte, zero_add, Fin.val_succ]
      have hite : (∑ k : Fin L', if k.val + 1 + 1 ≤ 1 then (0 : ℝ) else
          l2Norm (restrictSupport (P k.succ) v)) =
          ∑ k : Fin L', l2Norm (restrictSupport (P k.succ) v) :=
        Finset.sum_congr rfl fun k _ => ite_eq_right (by omega : ¬ k.val + 1 + 1 ≤ 1)
      rw [hite]
      exact sum_shells_l2Norm_le_l1Norm_div_sqrt v hPdisj hPunion fun k =>
        l2Norm_shell_le_l1Norm_div_sqrt hs v
          (hPfull k.castSucc (by simp only [Fin.val_castSucc]; omega)) (hPcard k.succ)
          (hPmono k.castSucc k.succ (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))

/-! ### 2. Null-Space Property, Robust NSP, and Basis Pursuit recovery -/

/-- `xHat` solves equality-constrained Basis Pursuit `min ‖z‖₁` subject to `A z = y`. -/
@[expose] def IsBasisPursuitSol {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (xHat : Fin N → ℝ) : Prop :=
  A.mulVec xHat = y ∧ ∀ z : Fin N → ℝ, A.mulVec z = y → l1Norm xHat ≤ l1Norm z

/-- `xHat` solves quadratically constrained Basis Pursuit `min ‖z‖₁` subject to
`‖A z - y‖₂ ≤ ε`. -/
@[expose] def IsNoisyBasisPursuitSol {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (ε : ℝ) (xHat : Fin N → ℝ) : Prop :=
  l2Norm (A.mulVec xHat - y) ≤ ε ∧
    ∀ z : Fin N → ℝ, l2Norm (A.mulVec z - y) ≤ ε → l1Norm xHat ≤ l1Norm z

/-- Exact `s`-sparse **Null-Space Property** (NSP) ([CohenDahmenDeVore2009],
[FoucartRauhut2013]). -/
@[expose] def HasNullSpaceProperty {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (s : ℕ) : Prop :=
  ∀ v : Fin N → ℝ, A.mulVec v = 0 → v ≠ 0 →
    ∀ S : Finset (Fin N), S.card ≤ s →
      l1Norm (restrictSupport S v) < l1Norm (restrictSupport Sᶜ v)

/-- `ℓ₁`-robust Null-Space Property of order `s` with parameters `0 ≤ ρ < 1` and `0 ≤ τ`
([FoucartRauhut2013]). -/
@[expose] def HasL1RobustNSP {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (s : ℕ) (ρ τ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ τ ∧
    ∀ v : Fin N → ℝ, ∀ S : Finset (Fin N), S.card ≤ s →
      l1Norm (restrictSupport S v) ≤
        ρ * l1Norm (restrictSupport Sᶜ v) + τ * l2Norm (A.mulVec v)

/-- `ℓ₂`-robust Null-Space Property of order `s` with parameters `0 ≤ ρ < 1` and `0 ≤ τ`
([FoucartRauhut2013]). -/
@[expose] def HasRobustNSP {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (s : ℕ) (ρ τ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ τ ∧
    ∀ v : Fin N → ℝ, ∀ S : Finset (Fin N), S.card ≤ s →
      l2Norm (restrictSupport S v) ≤
        ρ / Real.sqrt s * l1Norm (restrictSupport Sᶜ v) + τ * l2Norm (A.mulVec v)

/-- Restricted Isometry Property (RIP) of order `s` with constant `δ ≥ 0`
([FoucartRauhut2013]). -/
@[expose] def HasRIP {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x : Fin N → ℝ, IsSparse s x →
    (1 - δ) * l2NormSq x ≤ l2NormSq (A.mulVec x) ∧
      l2NormSq (A.mulVec x) ≤ (1 + δ) * l2NormSq x

/-- Standard Basis Pursuit cone inequality: if `‖xHat‖₁ ≤ ‖x‖₁` and `v = xHat - x`, then
`‖v_{Sᶜ}‖₁ ≤ ‖v_S‖₁ + 2 ‖x_{Sᶜ}‖₁`. -/
private lemma cone_ineq_of_l1Norm_le {N : ℕ} {x xHat : Fin N → ℝ} (S : Finset (Fin N))
    (hle : l1Norm xHat ≤ l1Norm x) :
    l1Norm (restrictSupport Sᶜ (xHat - x)) ≤
      l1Norm (restrictSupport S (xHat - x)) + 2 * l1Norm (restrictSupport Sᶜ x) := by
  have h1 : ∑ j ∈ S, |x j| - ∑ j ∈ S, |(xHat - x) j| ≤ ∑ j ∈ S, |xHat j| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have htri := abs_add_le (xHat j) (x j - xHat j)
    rw [show xHat j + (x j - xHat j) = x j by ring,
      show |x j - xHat j| = |(xHat - x) j| by simp only [Pi.sub_apply, abs_sub_comm]] at htri
    linarith
  have h2 : ∑ j ∈ Sᶜ, |(xHat - x) j| - ∑ j ∈ Sᶜ, |x j| ≤ ∑ j ∈ Sᶜ, |xHat j| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have htri := abs_add_le (xHat j) (-x j)
    rw [show xHat j + -x j = (xHat - x) j by simp only [Pi.sub_apply]; ring, abs_neg] at htri
    linarith
  have hsplit_x : ∑ j ∈ S, |x j| + ∑ j ∈ Sᶜ, |x j| = l1Norm x := Finset.sum_add_sum_compl S _
  have hsplit_xh : ∑ j ∈ S, |xHat j| + ∑ j ∈ Sᶜ, |xHat j| = l1Norm xHat :=
    Finset.sum_add_sum_compl S _
  rw [l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq]
  linarith

/-- **Cohen–Dahmen–DeVore Null-Space Property equivalence** ([CohenDahmenDeVore2009],
[FoucartRauhut2013]): `HasNullSpaceProperty A s` holds if and only if every `s`-sparse vector `x`
is the unique equality-constrained Basis Pursuit solution for `y = A x`. -/
theorem hasNullSpaceProperty_iff_basisPursuit_unique {m N s : ℕ}
    (A : Matrix (Fin m) (Fin N) ℝ) :
    HasNullSpaceProperty A s ↔
      ∀ x : Fin N → ℝ, IsSparse s x →
        IsBasisPursuitSol A (A.mulVec x) x ∧
          ∀ xHat : Fin N → ℝ, IsBasisPursuitSol A (A.mulVec x) xHat → xHat = x := by
  constructor
  · intro hnsp x ⟨S, hS, h0⟩
    have hstrict : ∀ z : Fin N → ℝ, A.mulVec z = A.mulVec x → z ≠ x → l1Norm x < l1Norm z := by
      intro z hz hne
      have hlt := hnsp (z - x) (by simp only [Matrix.mulVec_sub, hz, sub_self])
        (sub_ne_zero.mpr hne) S hS
      have hxc : l1Norm (restrictSupport Sᶜ x) = 0 := by
        rw [l1Norm_restrictSupport_eq]
        exact Finset.sum_eq_zero fun j hj => by simp only [h0 j (Finset.mem_compl.mp hj), abs_zero]
      by_contra hnot
      push Not at hnot
      linarith [cone_ineq_of_l1Norm_le S hnot]
    refine ⟨⟨rfl, fun z hz => ?_⟩, fun xHat ⟨hAx, hmin⟩ => ?_⟩
    · by_cases hzx : z = x
      · rw [hzx]
      · exact (hstrict z hz hzx).le
    · by_contra hne
      linarith [hstrict xHat hAx hne, hmin x rfl]
  · intro huniq v hv0 hvne S hS
    set x := restrictSupport S v
    set z := -restrictSupport Sᶜ v
    have hxsparse : IsSparse s x :=
      ⟨S, hS, fun j hj => by simp only [x, restrictSupport, hj, ↓reduceIte]⟩
    have hdiff : x - z = v := by
      funext j
      simp only [x, z, Pi.sub_apply, Pi.neg_apply, restrictSupport, Finset.mem_compl]
      by_cases hj : j ∈ S <;> simp only [hj, not_true_eq_false, not_false_eq_true, ↓reduceIte,
        sub_neg_eq_add, add_zero, zero_add]
    have hAz : A.mulVec z = A.mulVec x :=
      (sub_eq_zero.mp (by rw [← Matrix.mulVec_sub, hdiff, hv0])).symm
    have hzx : z ≠ x := fun heq => hvne (by rw [← hdiff, heq, sub_self])
    obtain ⟨⟨_, hx_min⟩, hx_uniq⟩ := huniq x hxsparse
    have hlt : l1Norm x < l1Norm z := by
      by_contra hnot
      push Not at hnot
      exact hzx (hx_uniq z ⟨hAz, fun w hw => hnot.trans (hx_min w hw)⟩)
    simpa only [x, z, l1Norm_neg] using hlt

/-- Every `ℓ₁`-robust Null-Space Property implies the exact Null-Space Property
([FoucartRauhut2013]). -/
theorem HasL1RobustNSP.toNullSpaceProperty {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {ρ τ : ℝ} (hnsp : HasL1RobustNSP A s ρ τ) :
    HasNullSpaceProperty A s := by
  obtain ⟨_, hρ1, _, hbound⟩ := hnsp
  intro v hv0 hvne S hS
  have h1 := hbound v S hS
  rw [hv0, (l2Norm_eq_zero_iff 0).mpr rfl, mul_zero, add_zero] at h1
  have hpos : 0 < l1Norm (restrictSupport Sᶜ v) := by
    by_contra hle
    push Not at hle
    have hc0 : l1Norm (restrictSupport Sᶜ v) = 0 := le_antisymm hle (l1Norm_nonneg _)
    have hs0 : l1Norm (restrictSupport S v) = 0 := by
      rw [hc0, mul_zero] at h1
      linarith [l1Norm_nonneg (restrictSupport S v)]
    exact hvne ((l1Norm_eq_zero_iff v).mp (by rw [← l1Norm_split S v, hs0, hc0, add_zero]))
  nlinarith

/-- **Instance-optimal stable and noisy `ℓ₁` recovery under `HasL1RobustNSP`**
([FoucartRauhut2013]). -/
theorem HasL1RobustNSP.noisy_recovery_l1 {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {ρ τ ε : ℝ} (hnsp : HasL1RobustNSP A s ρ τ) {x xHat : Fin N → ℝ} {y : Fin m → ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hsol : IsNoisyBasisPursuitSol A y ε xHat) :
    l1Norm (xHat - x) ≤
      2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x + 4 * τ / (1 - ρ) * ε := by
  obtain ⟨hρ0, hρ1, hτ0, hbound⟩ := hnsp
  obtain ⟨hxh_feas, hxh_min⟩ := hsol
  set v := xHat - x
  set T := topSupport s x
  obtain ⟨hTcard, _, hTerr, _⟩ := topSupport_spec s x
  have hTs : T.card ≤ s := by change (topSupport s x).card ≤ s; omega
  have hcone : l1Norm (restrictSupport Tᶜ v) ≤
      l1Norm (restrictSupport T v) + 2 * bestSparseErrL1 s x := by
    rw [hTerr]
    exact cone_ineq_of_l1Norm_le T (hxh_min x hx)
  have hAv := l2Norm_mulVec_sub_le_two_mul A hx hxh_feas
  have hTv : l1Norm (restrictSupport T v) ≤
      ρ * l1Norm (restrictSupport Tᶜ v) + 2 * τ * ε := by
    have hb := hbound v T hTs
    have hmul : τ * l2Norm (A.mulVec v) ≤ τ * (2 * ε) := mul_le_mul_of_nonneg_left hAv hτ0
    linarith
  have h1mρ : 0 < 1 - ρ := by linarith
  have hTcv : l1Norm (restrictSupport Tᶜ v) ≤
      (2 * bestSparseErrL1 s x + 2 * τ * ε) / (1 - ρ) := (le_div_iff₀ h1mρ).mpr (by linarith)
  have hcomb : l1Norm v ≤ (1 + ρ) * l1Norm (restrictSupport Tᶜ v) + 2 * τ * ε := by
    linarith [l1Norm_split T v]
  have hstep : (1 + ρ) * l1Norm (restrictSupport Tᶜ v) ≤
      (1 + ρ) * ((2 * bestSparseErrL1 s x + 2 * τ * ε) / (1 - ρ)) :=
    mul_le_mul_of_nonneg_left hTcv (by linarith)
  have halg : (1 + ρ) * ((2 * bestSparseErrL1 s x + 2 * τ * ε) / (1 - ρ)) + 2 * τ * ε =
      2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x + 4 * τ / (1 - ρ) * ε := by
    field_simp [h1mρ.ne']; ring
  linarith

/-- Every `ℓ₂`-robust NSP implies `ℓ₁`-robust NSP with stability parameter `τ √s`
([FoucartRauhut2013]). -/
theorem HasRobustNSP.toL1RobustNSP {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {ρ τ : ℝ}
    (hnsp : HasRobustNSP A s ρ τ) :
    HasL1RobustNSP A s ρ (τ * Real.sqrt s) := by
  obtain ⟨hρ0, hρ1, hτ0, hbound⟩ := hnsp
  refine ⟨hρ0, hρ1, mul_nonneg hτ0 (Real.sqrt_nonneg _), fun v S hS => ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    rw [hS0, l1Norm_restrictSupport_eq, Finset.sum_empty]
    have h1 : 0 ≤ ρ * l1Norm (restrictSupport (∅ : Finset (Fin N))ᶜ v) :=
      mul_nonneg hρ0 (l1Norm_nonneg _)
    have h2 : 0 ≤ τ * Real.sqrt (0 : ℕ) * l2Norm (A.mulVec v) :=
      mul_nonneg (mul_nonneg hτ0 (Real.sqrt_nonneg _)) (l2Norm_nonneg _)
    linarith
  · have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
    have hcs := l1Norm_restrictSupport_le_sqrt_card_mul_l2Norm S v
    have hcard : Real.sqrt S.card ≤ Real.sqrt s := Real.sqrt_le_sqrt (by exact_mod_cast hS)
    have hmul1 : Real.sqrt S.card * l2Norm (restrictSupport S v) ≤
        Real.sqrt s * l2Norm (restrictSupport S v) :=
      mul_le_mul_of_nonneg_right hcard (l2Norm_nonneg _)
    have hmul2 : Real.sqrt s * l2Norm (restrictSupport S v) ≤
        Real.sqrt s * (ρ / Real.sqrt s * l1Norm (restrictSupport Sᶜ v) +
          τ * l2Norm (A.mulVec v)) :=
      mul_le_mul_of_nonneg_left (hbound v S hS) hsqrt_pos.le
    have halg : Real.sqrt s * (ρ / Real.sqrt s * l1Norm (restrictSupport Sᶜ v) +
        τ * l2Norm (A.mulVec v)) =
        ρ * l1Norm (restrictSupport Sᶜ v) + (τ * Real.sqrt s) * l2Norm (A.mulVec v) := by
      field_simp [hsqrt_pos.ne']
    linarith

/-- **Stable and noisy `ℓ₁` recovery under `HasRobustNSP`** ([FoucartRauhut2013]). -/
theorem HasRobustNSP.noisy_recovery_l1 {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {ρ τ ε : ℝ} (hnsp : HasRobustNSP A s ρ τ) {x xHat : Fin N → ℝ} {y : Fin m → ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hsol : IsNoisyBasisPursuitSol A y ε xHat) :
    l1Norm (xHat - x) ≤
      2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x +
        4 * τ * Real.sqrt s / (1 - ρ) * ε := by
  have h := hnsp.toL1RobustNSP.noisy_recovery_l1 hx hsol
  have heq : 4 * (τ * Real.sqrt s) / (1 - ρ) * ε = 4 * τ * Real.sqrt s / (1 - ρ) * ε := by ring
  linarith

/-- **Instance-optimal `ℓ₁/ℓ₂` stable and noisy `ℓ₂` recovery under `HasRobustNSP`**, for
`s ≥ 1` ([CohenDahmenDeVore2009], [FoucartRauhut2013]). -/
theorem HasRobustNSP.noisy_recovery_l2 {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {ρ τ ε : ℝ} (hs : 1 ≤ s) (hnsp : HasRobustNSP A s ρ τ) {x xHat : Fin N → ℝ} {y : Fin m → ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hsol : IsNoisyBasisPursuitSol A y ε xHat) :
    l2Norm (xHat - x) ≤
      (1 + 2 * ρ) * (1 + ρ) / ((1 - ρ) * Real.sqrt s) * bestSparseErrL1 s x +
        2 * (2 + ρ) / (1 - ρ) * τ * ε := by
  have hl1 := hnsp.noisy_recovery_l1 hx hsol
  obtain ⟨hρ0, hρ1, hτ0, hbound⟩ := hnsp
  have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have h1mρ : 0 < 1 - ρ := by linarith
  set v := xHat - x
  set T := topSupport s v
  have hTs : T.card ≤ s := by
    have h := (topSupport_spec s v).1; change (topSupport s v).card ≤ s; omega
  have hv_split : v = restrictSupport T v + restrictSupport Tᶜ v := by
    funext j
    simp only [Pi.add_apply, restrictSupport, Finset.mem_compl]
    by_cases hj : j ∈ T <;> simp only [hj, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      add_zero, zero_add]
  have htri : l2Norm v ≤ l2Norm (restrictSupport T v) + l2Norm (restrictSupport Tᶜ v) := by
    conv_lhs => rw [hv_split]
    exact l2Norm_add_le _ _
  have hAv := l2Norm_mulVec_sub_le_two_mul A hx hsol.1
  have hhead : l2Norm (restrictSupport T v) ≤ ρ / Real.sqrt s * l1Norm v + 2 * τ * ε := by
    have h1 := hbound v T hTs
    have h2 := mul_le_mul_of_nonneg_left (l1Norm_restrictSupport_le Tᶜ v)
      (div_nonneg hρ0 hsqrt_pos.le)
    have h3 := mul_le_mul_of_nonneg_left hAv hτ0
    linarith
  have htail : l2Norm (restrictSupport Tᶜ v) ≤ l1Norm v / (2 * Real.sqrt s) :=
    l2Norm_compl_topSupport_le hs v
  have hcoeff_nn : 0 ≤ (1 + 2 * ρ) / (2 * Real.sqrt s) := by positivity
  have hcomb : l2Norm v ≤ (1 + 2 * ρ) / (2 * Real.sqrt s) * l1Norm v + 2 * τ * ε := by
    have halg : ρ / Real.sqrt s * l1Norm v + l1Norm v / (2 * Real.sqrt s) =
        (1 + 2 * ρ) / (2 * Real.sqrt s) * l1Norm v := by
      field_simp [hsqrt_pos.ne']; ring
    linarith
  have hsub := mul_le_mul_of_nonneg_left hl1 hcoeff_nn
  have hfinal :
      (1 + 2 * ρ) / (2 * Real.sqrt s) *
          (2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x +
            4 * τ * Real.sqrt s / (1 - ρ) * ε) + 2 * τ * ε =
        (1 + 2 * ρ) * (1 + ρ) / ((1 - ρ) * Real.sqrt s) * bestSparseErrL1 s x +
          2 * (2 + ρ) / (1 - ρ) * τ * ε := by
    field_simp [hsqrt_pos.ne', h1mρ.ne']; ring
  linarith

/-! ### 3. Mutual coherence, Gershgorin RIP, BP / OMP recovery, and simplex failure witness -/

/-- Predicate that every column of `A` has unit Euclidean norm. -/
@[expose] def HasUnitCols {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) : Prop :=
  ∀ j : Fin N, ∑ i : Fin m, A i j ^ 2 = 1

/-- Predicate that every column of `A` has positive Euclidean norm (no zero columns). -/
@[expose] def HasNonzeroCols {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) : Prop :=
  ∀ j : Fin N, 0 < ∑ i : Fin m, A i j ^ 2

/-- Every unit-column matrix has nonzero columns. -/
theorem HasUnitCols.hasNonzeroCols {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) : HasNonzeroCols A :=
  fun j => by rw [hunit j]; exact zero_lt_one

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

private lemma colInner_comm {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (j k : Fin N) :
    colInner A j k = colInner A k j := by
  simp only [colInner, mul_comm]

/-- For a unit-column matrix, every off-diagonal column inner product has absolute value at most
`mutualCoherence A`. -/
theorem abs_colInner_le_mutualCoherence {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) {j k : Fin N} (hjk : j ≠ k) :
    ENNReal.ofReal |colInner A j k| ≤ mutualCoherence A := by
  classical
  have hmem : (j, k) ∈ (Finset.univ : Finset (Fin N)).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩
  simp only [mutualCoherence, hunit.hasNonzeroCols, ↓reduceIte]
  have hle := Finset.le_sup (f := fun p : Fin N × Fin N =>
    ENNReal.ofReal (|colInner A p.1 p.2| /
      (Real.sqrt (colInner A p.1 p.1) * Real.sqrt (colInner A p.2 p.2)))) hmem
  have hj : colInner A j j = 1 := by rw [colInner_self_eq_sum_sq, hunit j]
  have hk : colInner A k k = 1 := by rw [colInner_self_eq_sum_sq, hunit k]
  simpa only [hj, hk, Real.sqrt_one, mul_one, div_one] using hle

/-- For a unit-column matrix, `mutualCoherence A ≤ B` whenever every off-diagonal column inner
product satisfies `ENNReal.ofReal |colInner A j k| ≤ B`. -/
theorem mutualCoherence_le_of_unit {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) {B : ℝ≥0∞}
    (h : ∀ j k : Fin N, j ≠ k → ENNReal.ofReal |colInner A j k| ≤ B) :
    mutualCoherence A ≤ B := by
  classical
  simp only [mutualCoherence, hunit.hasNonzeroCols, ↓reduceIte]
  refine Finset.sup_le fun p hp => ?_
  have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
  rw [colInner_self_eq_sum_sq, hunit p.1, colInner_self_eq_sum_sq, hunit p.2,
    Real.sqrt_one, mul_one, div_one]
  exact h p.1 p.2 hpne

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
      mul_pos (Real.sqrt_pos.mpr (by rw [colInner_self_eq_sum_sq]; exact hcols p.1))
        (Real.sqrt_pos.mpr (by rw [colInner_self_eq_sum_sq]; exact hcols p.2))
    rw [div_le_one hden, colInner_self_eq_sum_sq, colInner_self_eq_sum_sq]
    exact abs_sum_mul_le_sqrt Finset.univ (fun i => A i p.1) (fun i => A i p.2)
  · exact ⟨fun h => absurd (le_antisymm h le_top) ENNReal.one_ne_top.symm,
      fun h => absurd h hcols⟩

/-- Mutual coherence equals `⊤` if and only if `A` has a zero column. -/
theorem mutualCoherence_eq_top_iff {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) :
    mutualCoherence A = ⊤ ↔ ¬ HasNonzeroCols A := by
  classical
  refine ⟨fun htop hcols => ?_, fun hnot => by simp only [mutualCoherence, hnot, ↓reduceIte]⟩
  have hle : mutualCoherence A ≤ 1 := (mutualCoherence_le_one_iff A).mpr hcols
  rw [htop] at hle
  exact ENNReal.one_ne_top (le_antisymm hle le_top).symm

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
  have h1 : ENNReal.ofReal (2 * (s : ℝ) * (mutualCoherence A).toReal) =
      2 * (s : ℝ≥0∞) * mutualCoherence A := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hne]
  have h2 : ENNReal.ofReal (1 + (mutualCoherence A).toReal) = 1 + mutualCoherence A := by
    rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hne]
  rw [← h1, ← h2]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity)

private lemma l2NormSq_mulVec_eq_sum_colInner {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (x : Fin N → ℝ) :
    l2NormSq (A.mulVec x) = ∑ j : Fin N, ∑ k : Fin N, colInner A j k * (x j * x k) := by
  sum_ring [l2NormSq, Matrix.mulVec, dotProduct, colInner]

private lemma l2NormSq_mulVec_sub_self_eq_offDiag {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) {x : Fin N → ℝ} {S : Finset (Fin N)}
    (h0 : ∀ j : Fin N, j ∉ S → x j = 0) :
    l2NormSq x = ∑ j ∈ S, x j ^ 2 ∧
      l2NormSq (A.mulVec x) - l2NormSq x =
        ∑ j ∈ S, ∑ k ∈ S.erase j, colInner A j k * (x j * x k) := by
  have hSnorm : l2NormSq x = ∑ j ∈ S, x j ^ 2 := by
    rw [← l2NormSq_restrictSupport_eq S x]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp only [restrictSupport, hj, ↓reduceIte]
    · simp only [restrictSupport, hj, ↓reduceIte, h0 j hj]
  refine ⟨hSnorm, ?_⟩
  rw [l2NormSq_mulVec_eq_sum_colInner, hSnorm]
  have hrest1 : ∑ j : Fin N, ∑ k : Fin N, colInner A j k * (x j * x k) =
      ∑ j ∈ S, ∑ k ∈ S, colInner A j k * (x j * x k) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro k _ hk; simp only [h0 k hk, mul_zero]
    · intro j _ hj; exact Finset.sum_eq_zero fun k _ => by simp only [h0 j hj, zero_mul, mul_zero]
  rw [hrest1]
  have hdiag : ∑ j ∈ S, ∑ k ∈ S, colInner A j k * (x j * x k) =
      ∑ j ∈ S, x j ^ 2 + ∑ j ∈ S, ∑ k ∈ S.erase j, colInner A j k * (x j * x k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.add_sum_erase S (fun k => colInner A j k * (x j * x k)) hj,
      colInner_self_eq_sum_sq, hunit j, one_mul, sq]
  linarith

private lemma sum_erase_add_sq_eq {N : ℕ} (S : Finset (Fin N)) (x : Fin N → ℝ)
    (hSnorm : l2NormSq x = ∑ j ∈ S, x j ^ 2) :
    ∑ j ∈ S, ∑ k ∈ S.erase j, (x j ^ 2 + x k ^ 2) = 2 * ((S.card : ℝ) - 1) * l2NormSq x := by
  have hhalf : ∀ j ∈ S, ∑ k ∈ S.erase j, (x j ^ 2 + x k ^ 2) =
      ((S.card : ℝ) - 1) * x j ^ 2 + (l2NormSq x - x j ^ 2) := fun j hj => by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
    have hrest : x j ^ 2 + ∑ k ∈ S.erase j, x k ^ 2 = l2NormSq x := by
      rw [hSnorm, Finset.add_sum_erase S (fun k => x k ^ 2) hj]
    linarith
  calc ∑ j ∈ S, ∑ k ∈ S.erase j, (x j ^ 2 + x k ^ 2)
      = ∑ j ∈ S, (((S.card : ℝ) - 1) * x j ^ 2 + (l2NormSq x - x j ^ 2)) :=
        Finset.sum_congr rfl hhalf
    _ = 2 * ((S.card : ℝ) - 1) * l2NormSq x := by
        rw [hSnorm]
        sum_ring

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
  have hoff : |l2NormSq (A.mulVec x) - l2NormSq x| ≤
      ((s : ℝ) - 1) * μ * l2NormSq x := by
    rw [hexp]
    by_cases hSne : S.Nonempty
    · have h1 : |∑ j ∈ S, ∑ k ∈ S.erase j, colInner A j k * (x j * x k)| ≤
          ∑ j ∈ S, ∑ k ∈ S.erase j, μ * ((x j ^ 2 + x k ^ 2) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        rw [abs_mul, abs_mul]
        have hcol := abs_colInner_le_toReal_mutualCoherence hunit (Finset.mem_erase.mp hk).1.symm
        have ham : |x j| * |x k| ≤ (x j ^ 2 + x k ^ 2) / 2 := by
          nlinarith [sq_nonneg (|x j| - |x k|), sq_abs (x j), sq_abs (x k)]
        calc |colInner A j k| * (|x j| * |x k|)
            ≤ μ * (|x j| * |x k|) :=
              mul_le_mul_of_nonneg_right hcol (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ ≤ μ * ((x j ^ 2 + x k ^ 2) / 2) := mul_le_mul_of_nonneg_left ham hμ
      have h2 : ∑ j ∈ S, ∑ k ∈ S.erase j, μ * ((x j ^ 2 + x k ^ 2) / 2) =
          ((S.card : ℝ) - 1) * μ * l2NormSq x := by
        have hfact : ∑ j ∈ S, ∑ k ∈ S.erase j, μ * ((x j ^ 2 + x k ^ 2) / 2) =
            (μ / 2) * ∑ j ∈ S, ∑ k ∈ S.erase j, (x j ^ 2 + x k ^ 2) := by
          sum_ring
        rw [hfact, sum_erase_add_sq_eq S x hSnorm]; ring
      have hcard_le : (S.card : ℝ) - 1 ≤ (s : ℝ) - 1 := by cast_linarith
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_le hμ)
        (l2NormSq_nonneg x)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty, abs_zero]
      exact mul_nonneg (mul_nonneg hs1 hμ) (l2NormSq_nonneg x)
  have hlo := (abs_le.mp hoff).1
  have hhi := (abs_le.mp hoff).2
  constructor <;> linarith

private lemma colInner_mulVec {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (j : Fin N)
    (v : Fin N → ℝ) :
    ∑ i : Fin m, A i j * A.mulVec v i = ∑ k : Fin N, colInner A j k * v k := by
  sum_ring [Matrix.mulVec, dotProduct, colInner]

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
    have h := abs_sum_mul_le_sqrt Finset.univ (fun i => A i j) (A.mulVec v)
    rw [hunit j, Real.sqrt_one, one_mul] at h
    exact h
  have hoff : |∑ k ∈ Finset.univ.erase j, colInner A j k * v k| ≤ μ * (l1Norm v - |v j|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∑ k ∈ Finset.univ.erase j, |colInner A j k * v k| ≤
        ∑ k ∈ Finset.univ.erase j, μ * |v k| := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_colInner_le_toReal_mutualCoherence hunit (Finset.mem_erase.mp hk).1.symm)
        (abs_nonneg _)
    rw [← Finset.mul_sum] at hle
    have herase : |v j| + ∑ k ∈ Finset.univ.erase j, |v k| = l1Norm v :=
      Finset.add_sum_erase Finset.univ (fun k => |v k|) (Finset.mem_univ j)
    rw [show ∑ k ∈ Finset.univ.erase j, |v k| = l1Norm v - |v j| by linarith] at hle
    exact hle
  have habs : |v j| ≤ |∑ i : Fin m, A i j * A.mulVec v i| +
      |∑ k ∈ Finset.univ.erase j, colInner A j k * v k| := by
    rw [hid]; exact abs_sub _ _
  linarith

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
      (S.card : ℝ) * l2Norm (A.mulVec v) + (S.card : ℝ) * μ * l1Norm v := by
    rw [l1Norm_restrictSupport_eq, Finset.mul_sum]
    calc ∑ j ∈ S, (1 + μ) * |v j|
        ≤ ∑ _j ∈ S, (l2Norm (A.mulVec v) + μ * l1Norm v) :=
          Finset.sum_le_sum fun j _ => abs_entry_le_of_mutualCoherence hunit v j
      _ = (S.card : ℝ) * (l2Norm (A.mulVec v) + μ * l1Norm v) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) * l2Norm (A.mulVec v) + (S.card : ℝ) * μ * l1Norm v := by ring
  have hSc : (S.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hS
  have h1 := mul_le_mul_of_nonneg_right hSc (l2Norm_nonneg (A.mulVec v))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSc hμ0) (l1Norm_nonneg v)
  have hrear : (1 + μ - (s : ℝ) * μ) * l1Norm (restrictSupport S v) ≤
      (s : ℝ) * μ * l1Norm (restrictSupport Sᶜ v) + (s : ℝ) * l2Norm (A.mulVec v) := by
    nlinarith [l1Norm_split S v]
  have hdiv := (le_div_iff₀ hD).mpr (by linarith :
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

private lemma finrank_range_eq_of_ker_eq {V W₁ W₂ : Type*}
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (f : V →ₗ[ℝ] W₁) (g : V →ₗ[ℝ] W₂) (hker : LinearMap.ker f = LinearMap.ker g) :
    Module.finrank ℝ (LinearMap.range f) = Module.finrank ℝ (LinearMap.range g) := by
  have h1 := (LinearMap.ker f).finrank_quotient_add_finrank
  have h2 := (LinearMap.ker g).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq f.quotKerEquivRange] at h1
  rw [LinearEquiv.finrank_eq g.quotKerEquivRange] at h2
  rw [hker] at h1
  omega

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
  let L : (S → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u i => ∑ j : S, A i j.val * u j
      map_add' := fun u v => by
        funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  let Lt : (Fin m → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun r j => ∑ i : Fin m, A i j.val * r i
      map_add' := fun r₁ r₂ => by
        funext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c r => by
        funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  have hadj : ∀ (u : S → ℝ) (r : Fin m → ℝ), ∑ i : Fin m, L u i * r i = ∑ j : S, u j * Lt r j := by
    intro u r
    sum_ring [L, Lt, LinearMap.coe_mk, AddHom.coe_mk]
  have hkerG := ker_comp_eq_of_adjoint L Lt hadj
  have hkerH := ker_comp_eq_of_adjoint Lt L fun r u => by
    have := hadj u r
    simpa only [mul_comm] using this.symm
  have hrG_le : LinearMap.range (Lt.comp L) ≤ LinearMap.range Lt :=
    LinearMap.range_comp_le_range L Lt
  have hrank_le : Module.finrank ℝ (LinearMap.range Lt) ≤
      Module.finrank ℝ (LinearMap.range (Lt.comp L)) := by
    rw [← finrank_range_eq_of_ker_eq (L.comp Lt) Lt hkerH,
      finrank_range_eq_of_ker_eq (Lt.comp L) L hkerG]
    exact Submodule.finrank_mono (LinearMap.range_comp_le_range Lt L)
  have hy_mem : Lt y ∈ LinearMap.range (Lt.comp L) := by
    rw [Submodule.eq_of_le_of_finrank_le hrG_le hrank_le]
    exact LinearMap.mem_range_self Lt y
  obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hy_mem
  let x : Fin N → ℝ := fun j => if hj : j ∈ S then u ⟨j, hj⟩ else 0
  have hAx : A.mulVec x = L u := by
    funext i
    simp only [Matrix.mulVec, dotProduct, L, LinearMap.coe_mk, AddHom.coe_mk, x]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [← Finset.sum_attach S]
      exact Finset.sum_congr rfl fun j _ => by simp only [j.property, ↓reduceDIte]
    · intro j _ hj; simp only [hj, ↓reduceDIte, mul_zero]
  refine ⟨x, fun j hj => by simp only [x, hj, ↓reduceDIte], fun j hj => ?_⟩
  have heq : ∑ i : Fin m, A i j * (y i - A.mulVec x i) = Lt y ⟨j, hj⟩ - (Lt.comp L) u ⟨j, hj⟩ := by
    rw [hAx]
    simp only [Lt, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_sub,
      Finset.sum_sub_distrib]
  rw [heq, congrFun hu ⟨j, hj⟩, sub_self]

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
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨jStar, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin N => |∑ i : Fin m, A i j * r i|) hne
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
  have hμ0 : 0 ≤ μ := ENNReal.toReal_nonneg
  have hcorr_eq : ∀ j : Fin N,
      ∑ i : Fin m, A i j * A.mulVec u i = ∑ k ∈ T, colInner A j k * u k := fun j => by
    rw [colInner_mulVec, ← Finset.sum_subset (Finset.subset_univ T)]
    intro k _ hk; simp only [hu_supp k hk, mul_zero]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [hcorr_eq jMax, ← Finset.add_sum_erase T _ hjMaxT, colInner_self_eq_sum_sq, hunit jMax,
      one_mul]
    have hoff : |∑ k ∈ T.erase jMax, colInner A jMax k * u k| ≤ ((T.card : ℝ) - 1) * μ * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ T.erase jMax, |colInner A jMax k * u k|
          ≤ ∑ _k ∈ T.erase jMax, μ * M := Finset.sum_le_sum fun k hk => by
            rw [abs_mul]
            exact mul_le_mul
              (abs_colInner_le_toReal_mutualCoherence hunit (Finset.mem_erase.mp hk).1.symm)
              (hjMax k (Finset.mem_of_mem_erase hk)) (abs_nonneg _) hμ0
        _ = ((T.erase jMax).card : ℝ) * (μ * M) := by simp only [Finset.sum_const, nsmul_eq_mul]
        _ = ((T.card : ℝ) - 1) * μ * M := by
            rw [Finset.card_erase_of_mem hjMaxT,
              Nat.cast_sub (Finset.card_pos.mpr ⟨jMax, hjMaxT⟩), Nat.cast_one]; ring
    have htri := abs_add_le (u jMax + ∑ k ∈ T.erase jMax, colInner A jMax k * u k)
      (-(∑ k ∈ T.erase jMax, colInner A jMax k * u k))
    rw [show u jMax + ∑ k ∈ T.erase jMax, colInner A jMax k * u k +
      -(∑ k ∈ T.erase jMax, colInner A jMax k * u k) = u jMax by ring, abs_neg] at htri
    linarith
  · rw [hcorr_eq j]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ T, |colInner A j k * u k|
        ≤ ∑ _k ∈ T, μ * M := Finset.sum_le_sum fun k hk => by
          rw [abs_mul]
          exact mul_le_mul (abs_colInner_le_toReal_mutualCoherence hunit (fun h => hj (h ▸ hk)))
            (hjMax k hk) (abs_nonneg _) hμ0
      _ = (T.card : ℝ) * μ * M := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

private lemma omp_step_selects_new_in_support {m N s : ℕ} (hN : 0 < N)
    {A : Matrix (Fin m) (Fin N) ℝ} (hunit : HasUnitCols A)
    (hμ : 2 * (s : ℝ≥0∞) * mutualCoherence A < 1 + mutualCoherence A)
    {x : Fin N → ℝ} {T : Finset (Fin N)} (hTcard : T.card ≤ s) (hT0 : ∀ j, j ∉ T → x j = 0)
    {st : OMPState N} (hsub : st.support ⊆ T) (hsupp : ∀ j, j ∉ st.support → st.estimate j = 0)
    (hnorm : ∀ j ∈ st.support, ∑ i : Fin m, A i j * (A.mulVec x i - A.mulVec st.estimate i) = 0)
    (hr : A.mulVec x - A.mulVec st.estimate ≠ 0) :
    let jStar := (exists_max_col_corr hN A (A.mulVec x - A.mulVec st.estimate)).choose
    jStar ∈ T ∧ jStar ∉ st.support := by
  set y := A.mulVec x
  set r := y - A.mulVec st.estimate
  set u := x - st.estimate
  have hu_supp : ∀ j, j ∉ T → u j = 0 := fun j hj => by
    simp only [u, Pi.sub_apply, hT0 j hj, hsupp j (fun h => hj (hsub h)), sub_zero]
  have hAu : A.mulVec u = r := by simp only [u, r, y, Matrix.mulVec_sub]
  have hTne : T.Nonempty := by
    by_contra hempty
    have hu0 : u = 0 := funext fun j =>
      hu_supp j (by rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; exact Finset.notMem_empty j)
    exact hr (by rw [← hAu, hu0, Matrix.mulVec_zero])
  obtain ⟨jMax, hjMaxT, hjMax⟩ := Finset.exists_max_image T (fun j => |u j|) hTne
  have hMpos : 0 < |u jMax| := by
    by_contra hle; push Not at hle
    have hM0 : |u jMax| = 0 := le_antisymm hle (abs_nonneg _)
    have hu0 : u = 0 := funext fun j => by
      by_cases hj : j ∈ T
      · exact abs_eq_zero.mp (le_antisymm ((hjMax j hj).trans hM0.le) (abs_nonneg _))
      · exact hu_supp j hj
    exact hr (by rw [← hAu, hu0, Matrix.mulVec_zero])
  obtain ⟨hlow, hhigh⟩ := omp_corr_bounds hunit hu_supp hjMaxT hjMax
  rw [hAu] at hlow hhigh
  set μ := (mutualCoherence A).toReal
  have hμ0 : 0 ≤ μ := ENNReal.toReal_nonneg
  have hμR : 2 * (s : ℝ) * μ < 1 + μ :=
    (two_mul_mutualCoherence_lt_iff hunit.hasNonzeroCols).mp hμ
  have hTμ : (T.card : ℝ) * μ < 1 - ((T.card : ℝ) - 1) * μ := by
    have h1 : (T.card : ℝ) * μ ≤ (s : ℝ) * μ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) hμ0
    linarith
  set jStar := (exists_max_col_corr hN A r).choose
  have hjStar_max := (exists_max_col_corr hN A r).choose_spec
  have hjStar_pos : 0 < |∑ i : Fin m, A i jStar * r i| := by
    have h1 : 0 < (1 - ((T.card : ℝ) - 1) * μ) * |u jMax| :=
      mul_pos (by nlinarith [Nat.cast_nonneg (α := ℝ) T.card]) hMpos
    linarith [hjStar_max jMax]
  refine ⟨by by_contra hnot; nlinarith [hhigh jStar hnot, hjStar_max jMax], fun hmem => ?_⟩
  have hpos' : 0 < |∑ i : Fin m, A i jStar * (y i - A.mulVec st.estimate i)| := by
    simpa only [r, Pi.sub_apply] using hjStar_pos
  rw [hnorm jStar hmem, abs_zero] at hpos'
  exact lt_irrefl 0 hpos'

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
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ T
    · rw [hnorm j hj, mul_zero]
    · rw [hx0 j hj, hz0 j hj, sub_self, zero_mul]
  have h0 := (l2NormSq_eq_zero_iff _).mp hsq0
  rw [Matrix.mulVec_sub] at h0
  exact (sub_eq_zero.mp h0).symm

/-- **Tropp (2004) exact OMP recovery theorem** for `A` with unit-norm columns (`HasUnitCols A`) and
`2 * s * μ(A) < 1 + μ(A)` ([Tropp2004]). Nonzero columns do not suffice, because `ompStep` compares
unnormalized correlations `|⟨a_j, r⟩|`, which favor long columns. -/
theorem ompRun_exact_recovery {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A)
    (hμ : 2 * (s : ℝ≥0∞) * mutualCoherence A < 1 + mutualCoherence A)
    {x : Fin N → ℝ} (hx : IsSparse s x) :
    ompRun A (A.mulVec x) s = x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · funext j; exact Fin.elim0 j
  obtain ⟨T, hTcard, hT0⟩ := hx
  set y := A.mulVec x
  have hnsp : HasNullSpaceProperty A s :=
    (hasL1RobustNSP_of_mutualCoherence hunit hμ).toNullSpaceProperty
  have hinjT : ∀ z : Fin N → ℝ, (∀ j, j ∉ T → z j = 0) → A.mulVec z = y → z = x := by
    intro z hz hAz
    by_contra hne
    have hlt := hnsp (z - x) (by simp only [Matrix.mulVec_sub, hAz, y, sub_self])
      (sub_ne_zero.mpr hne) T hTcard
    have hcompl0 : l1Norm (restrictSupport Tᶜ (z - x)) = 0 := by
      rw [l1Norm_restrictSupport_eq]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjnot := Finset.mem_compl.mp hj
      simp only [Pi.sub_apply, hz j hjnot, hT0 j hjnot, sub_zero, abs_zero]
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
      · rw [ite_eq_left hr]; exact ⟨hsub, hsupp, hnorm, Or.inl hr⟩
      · rw [ite_eq_right hr]
        obtain ⟨hjStarT, hjStar_notS⟩ :=
          omp_step_selects_new_in_support hN hunit hμ hTcard hT0 hsub hsupp hnorm hr
        obtain ⟨hLSsupp, hLSnorm⟩ := leastSquaresOnSupport_spec A
          (insert (exists_max_col_corr hN A (y - A.mulVec st.estimate)).choose st.support) y
        refine ⟨Finset.insert_subset_iff.mpr ⟨hjStarT, hsub⟩, hLSsupp, hLSnorm, Or.inr ?_⟩
        rw [Finset.card_insert_of_notMem hjStar_notS, hterm.resolve_left hr]
  obtain ⟨hsub, hsupp, hnorm, hterm⟩ := hinv s
  set st := (ompStep A y)^[s] ⟨∅, 0⟩
  have hsuppT : ∀ j, j ∉ T → st.estimate j = 0 := fun j hj => hsupp j (fun h => hj (hsub h))
  rcases hterm with hr0 | hcard
  · exact hinjT st.estimate hsuppT (sub_eq_zero.mp hr0).symm
  · have hSeqT : st.support = T := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hinjT st.estimate hsuppT
      (mulVec_eq_of_normalEq_on_support A hT0 hsuppT (hSeqT ▸ hnorm))

/-- Orthonormal Helmert rows spanning `𝟏⊥ ⊂ ℝ^k`. -/
@[expose] noncomputable def helmertRows (k : ℕ) : Matrix (Fin (k - 1)) (Fin k) ℝ :=
  Matrix.of fun i j =>
    let d := Real.sqrt (((i.val + 1 : ℕ) : ℝ) * ((i.val + 2 : ℕ) : ℝ))
    if j.val ≤ i.val then 1 / d
    else if j.val = i.val + 1 then -((i.val + 1 : ℕ) : ℝ) / d
    else 0

/-- Regular-simplex equiangular tight frame of size `(2s - 1) × (2s)` (`s ≥ 1`). -/
@[expose] noncomputable def simplexSensingMatrix (s : ℕ) :
    Matrix (Fin (2 * s - 1)) (Fin (2 * s)) ℝ :=
  Real.sqrt ((2 * (s : ℝ)) / (2 * (s : ℝ) - 1)) • helmertRows (2 * s)

private lemma sum_inv_succ_mul_succ_succ (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (1 : ℝ) / (((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) =
      1 / ((a + 1 : ℕ) : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']
      have h1 : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcast : ((b + 2 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp [h1, h2]
      ring

private noncomputable def helmertEntry (i j : ℕ) : ℝ :=
  let d := Real.sqrt (((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))
  if j ≤ i then 1 / d
  else if j = i + 1 then -((i + 1 : ℕ) : ℝ) / d
  else 0

private lemma helmertEntry_sub_one_self {b : ℕ} (hb : 1 ≤ b) :
    helmertEntry (b - 1) b = -((b : ℕ) : ℝ) / Real.sqrt ((b : ℝ) * ((b + 1 : ℕ) : ℝ)) := by
  rw [helmertEntry, ite_eq_right (by omega : ¬ b ≤ b - 1), ite_eq_left (by omega : b = b - 1 + 1),
    show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega]

private lemma helmert_tail_sum {k a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k - 1) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico b (k - 1), helmertEntry i a * helmertEntry i b =
      1 / ((b + 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
  have hcongr : ∑ i ∈ Finset.Ico b (k - 1), helmertEntry i a * helmertEntry i b =
      ∑ i ∈ Finset.Ico b (k - 1),
        (1 : ℝ) / (((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hbi : b ≤ i := (Finset.mem_Ico.mp hi).1
    have hai : a ≤ i := hab.trans hbi
    simp only [helmertEntry, hai, hbi, ↓reduceIte, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ))]
  rw [hcongr, sum_inv_succ_mul_succ_succ b (k - 1) hbk, show k - 1 + 1 = k by omega]

private lemma helmert_split_at {k a b : ℕ} (hb : 1 ≤ b) (hbk : b ≤ k - 1) :
    ∑ i ∈ Finset.Ico 0 (k - 1), helmertEntry i a * helmertEntry i b =
      helmertEntry (b - 1) a * helmertEntry (b - 1) b +
        ∑ i ∈ Finset.Ico b (k - 1), helmertEntry i a * helmertEntry i b := by
  have hlow : ∑ i ∈ Finset.Ico 0 (b - 1), helmertEntry i a * helmertEntry i b = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i < b - 1 := (Finset.mem_Ico.mp hi).2
    simp only [helmertEntry, show ¬ b ≤ i by omega, show ¬ b = i + 1 by omega, ↓reduceIte, mul_zero]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (b - 1)) (by omega : b - 1 ≤ k - 1),
    hlow, zero_add]
  have hset : Finset.Ico (b - 1) (k - 1) = insert (b - 1) (Finset.Ico b (k - 1)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]

private lemma colInner_helmertRows_eq_sum {k : ℕ} (a b : Fin k) :
    colInner (helmertRows k) a b =
      ∑ i ∈ Finset.Ico 0 (k - 1), helmertEntry i a.val * helmertEntry i b.val := by
  have hfun : ∀ i : Fin (k - 1),
      helmertRows k i a * helmertRows k i b =
        helmertEntry i.val a.val * helmertEntry i.val b.val := fun _ => rfl
  simp only [colInner, hfun]
  rw [Fin.sum_univ_eq_sum_range (fun i => helmertEntry i a.val * helmertEntry i b.val) (k - 1),
    ← Nat.Ico_zero_eq_range]

private lemma colInner_helmertRows_lt {k : ℕ} (hk : 2 ≤ k) {a b : Fin k} (hab : a.val < b.val) :
    colInner (helmertRows k) a b = -(1 / (k : ℝ)) := by
  have hb1 : 1 ≤ b.val := by omega
  have hbk : b.val ≤ k - 1 := by omega
  rw [colInner_helmertRows_eq_sum, helmert_split_at hb1 hbk, helmert_tail_sum hab.le hbk (by omega)]
  have h1 : helmertEntry (b.val - 1) a.val =
      1 / Real.sqrt ((b.val : ℝ) * ((b.val + 1 : ℕ) : ℝ)) := by
    rw [helmertEntry, ite_eq_left (by omega : a.val ≤ b.val - 1),
      show b.val - 1 + 1 = b.val by omega, show b.val - 1 + 2 = b.val + 1 by omega]
  have hbpos : (0 : ℝ) < (b.val : ℝ) := Nat.cast_pos.mpr hb1
  have hbp1 : (0 : ℝ) < ((b.val + 1 : ℕ) : ℝ) := by positivity
  have hmid : helmertEntry (b.val - 1) a.val * helmertEntry (b.val - 1) b.val =
      -(1 / ((b.val + 1 : ℕ) : ℝ)) := by
    rw [h1, helmertEntry_sub_one_self hb1, div_mul_div_comm,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (b.val : ℝ) * ((b.val + 1 : ℕ) : ℝ))]
    field_simp [hbpos.ne', hbp1.ne']
  rw [hmid]; ring

private lemma colInner_helmertRows_eq {k : ℕ} (hk : 2 ≤ k) (j₁ j₂ : Fin k) :
    colInner (helmertRows k) j₁ j₂ =
      if j₁ = j₂ then 1 - 1 / (k : ℝ) else -(1 / (k : ℝ)) := by
  rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
  · rw [ite_eq_right (fun h => by subst h; omega)]
    exact colInner_helmertRows_lt hk hlt
  · have hjeq : j₁ = j₂ := Fin.ext heq
    subst hjeq
    rw [ite_eq_left rfl, colInner_helmertRows_eq_sum]
    by_cases hj0 : j₁.val = 0
    · rw [hj0, helmert_tail_sum le_rfl (Nat.zero_le _) (by omega)]; norm_num
    · have hj1 : 1 ≤ j₁.val := by omega
      have hjk : j₁.val ≤ k - 1 := by omega
      rw [helmert_split_at hj1 hjk, helmert_tail_sum le_rfl hjk (by omega)]
      have hjpos : (0 : ℝ) < (j₁.val : ℝ) := Nat.cast_pos.mpr hj1
      have hmid : helmertEntry (j₁.val - 1) j₁.val * helmertEntry (j₁.val - 1) j₁.val =
          1 - 1 / ((j₁.val + 1 : ℕ) : ℝ) := by
        rw [helmertEntry_sub_one_self hj1, div_mul_div_comm,
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (j₁.val : ℝ) * ((j₁.val + 1 : ℕ) : ℝ))]
        have hcast : ((j₁.val + 1 : ℕ) : ℝ) = (j₁.val : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [hjpos.ne', (show (j₁.val : ℝ) + 1 ≠ 0 by positivity)]
        ring
      rw [hmid]; ring
  · rw [ite_eq_right (fun h => by subst h; omega), colInner_comm]
    exact colInner_helmertRows_lt hk hgt

/-- Squared Euclidean norm of `helmertRows k * u`: `‖H_k u‖₂² = ∑ u_j² - (∑ u_j)² / k`
(`k ≥ 1`). -/
theorem l2NormSq_helmertRows_mulVec {k : ℕ} (hk : 1 ≤ k) (u : Fin k → ℝ) :
    l2NormSq ((helmertRows k).mulVec u) =
      (∑ j : Fin k, u j ^ 2) - (∑ j : Fin k, u j) ^ 2 / (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [l2NormSq, Fin.sum_univ_one, Nat.cast_one, div_one, sub_self]
    exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
  · rw [l2NormSq_mulVec_eq_sum_colInner]
    have hterm : ∀ j₁ j₂ : Fin k,
        colInner (helmertRows k) j₁ j₂ * (u j₁ * u j₂) =
          (if j₁ = j₂ then u j₁ ^ 2 else 0) - (1 / (k : ℝ)) * (u j₁ * u j₂) := fun j₁ j₂ => by
      rw [colInner_helmertRows_eq hk2]
      split_ifs with h
      · subst h
        ring
      · ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring

private lemma colInner_simplexSensingMatrix {s : ℕ} (hs : 1 ≤ s) (j₁ j₂ : Fin (2 * s)) :
    colInner (simplexSensingMatrix s) j₁ j₂ =
      if j₁ = j₂ then 1 else -(1 / (2 * (s : ℝ) - 1)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  have hscale : colInner (simplexSensingMatrix s) j₁ j₂ =
      (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) * colInner (helmertRows (2 * s)) j₁ j₂ := by
    simp only [colInner, simplexSensingMatrix, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hsq : Real.sqrt (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) *
        Real.sqrt (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) = 2 * (s : ℝ) / (2 * (s : ℝ) - 1) :=
      Real.mul_self_sqrt (div_nonneg (by positivity) h2s1_pos.le)
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (Real.sqrt (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) * helmertRows (2 * s) i j₁) *
          (Real.sqrt (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) * helmertRows (2 * s) i j₂)
        = (Real.sqrt (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) *
            Real.sqrt (2 * (s : ℝ) / (2 * (s : ℝ) - 1))) *
          (helmertRows (2 * s) i j₁ * helmertRows (2 * s) i j₂) := by ring
      _ = (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) *
          (helmertRows (2 * s) i j₁ * helmertRows (2 * s) i j₂) := by rw [hsq]
  rw [hscale, colInner_helmertRows_eq (by omega : 2 ≤ 2 * s)]
  split_ifs <;> (push_cast; field_simp [hs_pos.ne', h2s1_pos.ne'])

/-- Every column of `simplexSensingMatrix s` (`s ≥ 1`) has unit Euclidean norm. -/
theorem simplexSensingMatrix_hasUnitCols {s : ℕ} (hs : 1 ≤ s) :
    HasUnitCols (simplexSensingMatrix s) := fun j => by
  rw [← colInner_self_eq_sum_sq, colInner_simplexSensingMatrix hs, ite_eq_left rfl]

/-- Exact mutual coherence of `simplexSensingMatrix s` (`s ≥ 1`): `μ = 1 / (2s - 1)`. -/
theorem mutualCoherence_simplexSensingMatrix {s : ℕ} (hs : 1 ≤ s) :
    mutualCoherence (simplexSensingMatrix s) = (1 : ℝ≥0∞) / ((2 * s - 1 : ℕ) : ℝ≥0∞) := by
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  have hnat : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * s), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hoff : ∀ j k : Fin (2 * s), j ≠ k →
      ENNReal.ofReal |colInner (simplexSensingMatrix s) j k| =
        (1 : ℝ≥0∞) / ((2 * s - 1 : ℕ) : ℝ≥0∞) := fun j k hjk => by
    rw [colInner_simplexSensingMatrix hs j k, ite_eq_right hjk, abs_neg,
      abs_of_pos (div_pos zero_lt_one h2s1_pos)]
    simpa only [hnat, Nat.cast_one] using ENNReal.ofReal_div_natCast 1 (2 * s - 1) (by omega)
  refine le_antisymm (mutualCoherence_le_of_unit (simplexSensingMatrix_hasUnitCols hs)
    fun j k hjk => (hoff j k hjk).le) ?_
  have hne : (⟨0, by omega⟩ : Fin (2 * s)) ≠ ⟨1, by omega⟩ :=
    fun h => Nat.zero_ne_one (congrArg Fin.val h)
  rw [← hoff ⟨0, by omega⟩ ⟨1, by omega⟩ hne]
  exact abs_colInner_le_mutualCoherence (simplexSensingMatrix_hasUnitCols hs) hne

private lemma l2NormSq_mulVec_simplexSensingMatrix {s : ℕ} (hs : 1 ≤ s) (v : Fin (2 * s) → ℝ) :
    l2NormSq ((simplexSensingMatrix s).mulVec v) =
      (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) *
        (∑ j : Fin (2 * s), (v j - (∑ k : Fin (2 * s), v k) / (2 * (s : ℝ))) ^ 2) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  have hscale : l2NormSq ((simplexSensingMatrix s).mulVec v) =
      (2 * (s : ℝ) / (2 * (s : ℝ) - 1)) * l2NormSq ((helmertRows (2 * s)).mulVec v) := by
    simp only [simplexSensingMatrix, Matrix.smul_mulVec, l2NormSq, Pi.smul_apply, smul_eq_mul,
      mul_pow, ← Finset.mul_sum]
    rw [Real.sq_sqrt (div_nonneg (by positivity) h2s1_pos.le)]
  rw [hscale, l2NormSq_helmertRows_mulVec (by omega : 1 ≤ 2 * s)]
  set c := (∑ k : Fin (2 * s), v k) / (2 * (s : ℝ))
  have hvar : ∑ j : Fin (2 * s), (v j - c) ^ 2 =
      (∑ j : Fin (2 * s), v j ^ 2) - (∑ k : Fin (2 * s), v k) ^ 2 / (2 * (s : ℝ)) := by
    have hexp : ∀ j : Fin (2 * s), (v j - c) ^ 2 = v j ^ 2 - 2 * c * v j + c ^ 2 := fun j => by
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [c]
    push_cast
    field_simp [hs_pos.ne']
    ring
  rw [hvar]
  push_cast
  ring

private lemma simplexSensingMatrix_ker_iff {s : ℕ} (hs : 1 ≤ s) :
    (simplexSensingMatrix s).mulVec (fun _ => (1 : ℝ)) = 0 ∧
      ∀ v : Fin (2 * s) → ℝ, (simplexSensingMatrix s).mulVec v = 0 →
        ∃ c : ℝ, ∀ j : Fin (2 * s), v j = c := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  refine ⟨?_, fun v hv => ?_⟩
  · rw [← l2NormSq_eq_zero_iff, l2NormSq_mulVec_simplexSensingMatrix hs]
    have hsum1 : ∑ _k : Fin (2 * s), (1 : ℝ) = 2 * (s : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [hsum1, div_self (by positivity : (2 * (s : ℝ)) ≠ 0)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero]
  · have h0 : l2NormSq ((simplexSensingMatrix s).mulVec v) = 0 := (l2NormSq_eq_zero_iff _).mpr hv
    rw [l2NormSq_mulVec_simplexSensingMatrix hs] at h0
    have hsum0 : ∑ j : Fin (2 * s),
        (v j - (∑ k : Fin (2 * s), v k) / (2 * (s : ℝ))) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (div_pos (by positivity) h2s1_pos).ne'
    refine ⟨(∑ k : Fin (2 * s), v k) / (2 * (s : ℝ)), fun j => ?_⟩
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 j
      (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)

private lemma simplexSensingMatrix_corr_abs {s : ℕ} (hs : 1 ≤ s)
    {T : Finset (Fin (2 * s))} (hTcard : T.card = s) :
    let A := simplexSensingMatrix s
    let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
    ∀ j : Fin (2 * s),
      |∑ i : Fin (2 * s - 1), A i j * A.mulVec x i| = (s : ℝ) / (2 * (s : ℝ) - 1) := by
  dsimp only
  set A := simplexSensingMatrix s
  let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
  intro j
  rw [colInner_mulVec]
  have hsumT : ∑ k : Fin (2 * s), colInner A j k * x k = ∑ k ∈ T, colInner A j k := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun k hk => by simp only [x, hk, ↓reduceIte, mul_one]
    · intro k _ hk; simp only [x, hk, ↓reduceIte, mul_zero]
  rw [hsumT]
  by_cases hj : j ∈ T
  · rw [← Finset.add_sum_erase T (fun k => colInner A j k) hj,
      colInner_simplexSensingMatrix hs j j, ite_eq_left rfl]
    have her : ∑ k ∈ T.erase j, colInner A j k = ((s : ℝ) - 1) * -(1 / (2 * (s : ℝ) - 1)) := by
      have : ∀ k ∈ T.erase j, colInner A j k = -(1 / (2 * (s : ℝ) - 1)) := fun k hk => by
        rw [colInner_simplexSensingMatrix hs j k, ite_eq_right (Finset.mem_erase.mp hk).1.symm]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hj, hTcard, Nat.cast_sub hs, Nat.cast_one]
    rw [her, show 1 + ((s : ℝ) - 1) * -(1 / (2 * (s : ℝ) - 1)) = (s : ℝ) / (2 * (s : ℝ) - 1) by
      rw [mul_neg, mul_one_div, ← sub_eq_add_neg, one_sub_div h2s1_pos.ne']; ring,
      abs_of_pos (div_pos hs_pos h2s1_pos)]
  · have hval : ∑ k ∈ T, colInner A j k = -((s : ℝ) / (2 * (s : ℝ) - 1)) := by
      have : ∀ k ∈ T, colInner A j k = -(1 / (2 * (s : ℝ) - 1)) := fun k hk => by
        rw [colInner_simplexSensingMatrix hs j k, ite_eq_right (fun h : j = k => hj (h ▸ hk))]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hTcard]; ring
    rw [hval, abs_neg, abs_of_pos (div_pos hs_pos h2s1_pos)]

private lemma simplexSensingMatrix_bp_min {s : ℕ} (hs : 1 ≤ s)
    {T : Finset (Fin (2 * s))} (hTcard : T.card = s) (hTccard : Tᶜ.card = s) :
    let A := simplexSensingMatrix s
    let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
    let z : Fin (2 * s) → ℝ := fun j => if j ∈ T then 0 else -1
    IsBasisPursuitSol A (A.mulVec x) x ∧ IsBasisPursuitSol A (A.mulVec x) z := by
  dsimp only
  set A := simplexSensingMatrix s
  let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
  let z : Fin (2 * s) → ℝ := fun j => if j ∈ T then 0 else -1
  obtain ⟨hones_ker, hker_const⟩ := simplexSensingMatrix_ker_iff hs
  have hAz : A.mulVec z = A.mulVec x := by
    have hdiff : x - z = fun _ => (1 : ℝ) := funext fun j => by
      simp only [x, z, Pi.sub_apply]
      by_cases hj : j ∈ T <;> simp only [hj, ↓reduceIte, sub_zero, zero_sub, neg_neg]
    exact (sub_eq_zero.mp (by rw [← Matrix.mulVec_sub, hdiff, hones_ker])).symm
  have hl1_x : l1Norm x = (s : ℝ) := by
    rw [← l1Norm_split T x, l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq]
    have h1 : ∑ j ∈ T, |x j| = (s : ℝ) := by
      have : ∀ j ∈ T, |x j| = 1 := fun j hj => by simp only [x, hj, ↓reduceIte, abs_one]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, hTcard]
    have h2 : ∑ j ∈ Tᶜ, |x j| = 0 :=
      Finset.sum_eq_zero fun j hj => by simp only [x, Finset.mem_compl.mp hj, ↓reduceIte, abs_zero]
    linarith
  have hl1_z : l1Norm z = (s : ℝ) := by
    rw [← l1Norm_split T z, l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq]
    have h1 : ∑ j ∈ T, |z j| = 0 :=
      Finset.sum_eq_zero fun j hj => by simp only [z, hj, ↓reduceIte, abs_zero]
    have h2 : ∑ j ∈ Tᶜ, |z j| = (s : ℝ) := by
      have : ∀ j ∈ Tᶜ, |z j| = 1 := fun j hj => by
        simp only [z, Finset.mem_compl.mp hj, ↓reduceIte, abs_neg, abs_one]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, hTccard]
    linarith
  have hl1_min : ∀ w : Fin (2 * s) → ℝ, A.mulVec w = A.mulVec x → (s : ℝ) ≤ l1Norm w := by
    intro w hw
    obtain ⟨c, hc⟩ := hker_const (w - x) (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hw)
    rw [← l1Norm_split T w, l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq]
    have h1 : ∑ j ∈ T, |w j| = (s : ℝ) * |1 + c| := by
      have : ∀ j ∈ T, |w j| = |1 + c| := fun j hj => by
        have hcj := hc j; simp only [Pi.sub_apply, x, hj, ↓reduceIte] at hcj
        rw [show w j = 1 + c by linarith]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hTcard]
    have h2 : ∑ j ∈ Tᶜ, |w j| = (s : ℝ) * |c| := by
      have : ∀ j ∈ Tᶜ, |w j| = |c| := fun j hj => by
        have hcj := hc j; simp only [Pi.sub_apply, x, Finset.mem_compl.mp hj, ↓reduceIte,
          sub_zero] at hcj; rw [hcj]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hTccard]
    have htri : (1 : ℝ) ≤ |1 + c| + |c| := by
      have h := abs_add_le (1 + c) (-c)
      rwa [show (1 + c) + -c = 1 by ring, abs_one, abs_neg] at h
    rw [h1, h2]; nlinarith
  exact ⟨⟨rfl, fun w hw => hl1_x.symm ▸ hl1_min w hw⟩,
    ⟨hAz, fun w hw => hl1_z.symm ▸ hl1_min w hw⟩⟩

/-- **Sharpness of `2 s < 1 + μ(A)⁻¹` for both Basis Pursuit and OMP** (`s ≥ 1`)
([DonohoElad2003], [Tropp2004], [FoucartRauhut2013]). -/
theorem simplexSensingMatrix_sharp_failure {s : ℕ} (hs : 1 ≤ s) :
    let A := simplexSensingMatrix s
    HasUnitCols A ∧
      mutualCoherence A = (1 : ℝ≥0∞) / ((2 * s - 1 : ℕ) : ℝ≥0∞) ∧
      2 * (s : ℝ≥0∞) = 1 + (mutualCoherence A)⁻¹ ∧
      ¬ HasNullSpaceProperty A s ∧
      ∃ x z : Fin (2 * s) → ℝ,
        IsSparse s x ∧ IsSparse s z ∧ x ≠ z ∧
          IsBasisPursuitSol A (A.mulVec x) x ∧
          IsBasisPursuitSol A (A.mulVec x) z ∧
          (∃ jBad : Fin (2 * s), x jBad = 0 ∧
            (∀ j : Fin (2 * s),
              |∑ i, A i j * A.mulVec x i| ≤ |∑ i, A i jBad * A.mulVec x i|) ∧
            ∀ S : Finset (Fin (2 * s)), jBad ∈ S → S.card ≤ s →
              leastSquaresOnSupport A S (A.mulVec x) ≠ x) := by
  dsimp only
  set A := simplexSensingMatrix s
  have hunit : HasUnitCols A := simplexSensingMatrix_hasUnitCols hs
  have hμ_eq := mutualCoherence_simplexSensingMatrix hs
  have hthresh : 2 * (s : ℝ≥0∞) = 1 + (mutualCoherence A)⁻¹ := by
    rw [hμ_eq, one_div, inv_inv]
    exact_mod_cast (show 2 * s = 1 + (2 * s - 1) by omega)
  let T : Finset (Fin (2 * s)) := Finset.univ.filter fun j => j.val < s
  have hTcard : T.card = s := by
    have hbij : T = (Finset.univ : Finset (Fin s)).map
        ⟨fun i => ⟨i.val, by omega⟩, fun i₁ i₂ h => Fin.ext (Fin.mk.inj h)⟩ := by
      ext j
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hTccard : Tᶜ.card = s := by
    have h := Finset.card_add_card_compl T; rw [Fintype.card_fin, hTcard] at h; omega
  have hnotNSP : ¬ HasNullSpaceProperty A s := fun hnsp => by
    have hne : (fun _ : Fin (2 * s) => (1 : ℝ)) ≠ 0 := fun h0 => by
      have := congrFun h0 ⟨0, by omega⟩; norm_num at this
    have hlt := hnsp (fun _ => 1) (simplexSensingMatrix_ker_iff hs).1 hne T hTcard.le
    rw [l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq] at hlt
    simp only [abs_one, Finset.sum_const, nsmul_eq_mul, mul_one, hTcard, hTccard] at hlt
    exact lt_irrefl _ hlt
  let x : Fin (2 * s) → ℝ := fun j => if j ∈ T then 1 else 0
  let z : Fin (2 * s) → ℝ := fun j => if j ∈ T then 0 else -1
  obtain ⟨hx_sol, hz_sol⟩ := simplexSensingMatrix_bp_min hs hTcard hTccard
  have hcorr_abs := simplexSensingMatrix_corr_abs hs hTcard
  let jBad : Fin (2 * s) := ⟨s, by omega⟩
  have hjBad_notT : jBad ∉ T := by
    simp only [T, jBad, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
      not_false_eq_true]
  refine ⟨hunit, hμ_eq, hthresh, hnotNSP, x, z,
    ⟨T, hTcard.le, fun j hj => by simp only [x, hj, ↓reduceIte]⟩,
    ⟨Tᶜ, hTccard.le, fun j hj => by simp only [z, Finset.notMem_compl.mp hj, ↓reduceIte]⟩,
    fun heq => by
      have h0 : x ⟨0, by omega⟩ = z ⟨0, by omega⟩ := congrFun heq ⟨0, by omega⟩
      have hmem : (⟨0, by omega⟩ : Fin (2 * s)) ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp only [x, z, hmem, ↓reduceIte] at h0; norm_num at h0,
    hx_sol, hz_sol, jBad, by simp only [x, hjBad_notT, ↓reduceIte],
    fun j => by rw [hcorr_abs j, hcorr_abs jBad], fun S hjBadS hScard heq => ?_⟩
  have hTsub : T ⊆ S := fun j hj => by
    by_contra hnot
    have h0 := (leastSquaresOnSupport_spec A S (A.mulVec x)).1 j hnot
    rw [heq] at h0; simp only [x, hj, ↓reduceIte, one_ne_zero] at h0
  finset_card

end Cslib.CompressedSensing
