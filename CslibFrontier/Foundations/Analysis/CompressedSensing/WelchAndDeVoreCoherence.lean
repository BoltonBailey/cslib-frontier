/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Foundations.LinearAlgebra.Matrix.WelchBound
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Welch Coherence Bound Bridge and DeVore Prime-Field Reed–Solomon Sensing Matrices

This module connects Welch's coherence lower bound and equiangular tight frame (ETF)
characterization ([Welch1974]) to `Cslib.CompressedSensing.mutualCoherence`, and formalizes
DeVore's explicit deterministic prime-field Reed–Solomon compressed sensing matrices
([DeVore2007]):

1. **Welch lower bound and ETF equality characterization (`welch_le_mutualCoherence`,
   `mutualCoherence_eq_welch_iff_etf`):** Bridges `Cslib.ForMathlib.Matrix.welchBound_coherence`
   and `Cslib.ForMathlib.Matrix.welchBound_coherence_eq_iff_etf` ([Welch1974]) directly to
   `mutualCoherence`.
2. **DeVore explicit prime-field Reed–Solomon `{0, 1}` sensing matrix (`devorePoly`,
   `devoreBinaryMatrix`, `devoreMatrix`):** Constructs the purely real `p² × p^{r+1}` matrix
   whose columns encode graphs of degree-`≤ r` polynomials over `ZMod p` ([DeVore2007]). Every
   column has unit Euclidean norm for all `0 < p` (`devoreMatrix_hasUnitCols`). For prime `p`,
   `Cslib.Code.card_filter_eval_eq_eval_le` over `Field (ZMod p)` yields
   `mutualCoherence (devoreMatrix p r) ≤ r / p` (`devoreMatrix_mutualCoherence_le`), with exact
   equality `= r / p` when `r < p` (`devoreMatrix_mutualCoherence_eq`), giving deterministic RIP
   and exact Basis Pursuit (via `HasNullSpaceProperty`) and OMP recovery whenever
   `2 * s * r < p + r` (`devoreMatrix_rip_and_recovery`).

## Main definitions

* `Cslib.CompressedSensing.devorePoly`: degree-`≤ r` polynomial over `ZMod p` encoded by base-`p`
  digits of `j : Fin (p ^ (r + 1))`.
* `Cslib.CompressedSensing.devoreBinaryMatrix`: DeVore's `{0, 1}` measurement matrix of size
  `p² × p^{r+1}` ([DeVore2007]).
* `Cslib.CompressedSensing.devoreMatrix`: column-normalized DeVore sensing matrix
  `(1 / √p) • devoreBinaryMatrix p r` ([DeVore2007]).

## Main results

* `Cslib.CompressedSensing.welch_le_mutualCoherence`,
  `Cslib.CompressedSensing.mutualCoherence_eq_welch_iff_etf`: Welch lower bound and ETF equality
  characterization for `mutualCoherence` ([Welch1974]).
* `Cslib.CompressedSensing.devoreBinaryMatrix_entry_zero_or_one`,
  `Cslib.CompressedSensing.devoreMatrix_hasUnitCols`: binary entry and unit-column properties.
* `Cslib.CompressedSensing.devoreMatrix_mutualCoherence_le`,
  `Cslib.CompressedSensing.devoreMatrix_mutualCoherence_eq`: coherence upper bound `≤ r / p` and
  exact value `= r / p` for `r < p` ([DeVore2007]).
* `Cslib.CompressedSensing.devoreMatrix_rip_and_recovery`: deterministic RIP, null-space property
  (equivalent to unique Basis Pursuit recovery via `hasNullSpaceProperty_iff_basisPursuit_unique`),
  and exact OMP recovery for `devoreMatrix p r` ([DeVore2007]).

## References

* [R. A. DeVore, *Deterministic constructions of compressed sensing matrices*][DeVore2007]
* [L. R. Welch, *Lower Bounds on the Maximum Cross Correlation of Signals*][Welch1974]
-/

public section

namespace Cslib.CompressedSensing

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Welch coherence lower bound and ETF characterization bridge -/

private noncomputable def colVec {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (j : Fin N) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => A i j

private lemma norm_colVec_eq_one {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) (j : Fin N) : ‖colVec A j‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hterm : ∀ i : Fin m, ‖(colVec A j).ofLp i‖ ^ 2 = A i j ^ 2 := fun i => by
    simp only [colVec, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [hunit j, Real.sqrt_one]

private lemma norm_inner_colVec_eq {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (j k : Fin N) :
    ‖inner ℝ (colVec A j) (colVec A k)‖ = |colInner A j k| := by
  rw [PiLp.inner_apply, Real.norm_eq_abs]
  congr 1
  simp only [colInner, colVec, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma frameOp_colVec_eq {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) :
    ∑ j : Fin N, Matrix.vecMulVec (colVec A j).ofLp (star (colVec A j).ofLp) =
      A * A.transpose := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, colVec,
    Matrix.mul_apply, Matrix.transpose_apply]
  rfl

/-- **Welch lower bound on `mutualCoherence`** ([Welch1974]). -/
theorem welch_le_mutualCoherence {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) (hmN : m < N) :
    ENNReal.ofReal (Real.sqrt (((N : ℝ) - m) / ((m : ℝ) * ((N : ℝ) - 1)))) ≤
      mutualCoherence A := by
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin N) := by
    simpa only [Fintype.card_fin] using hmN
  obtain ⟨j, k, hjk, hbound⟩ := Cslib.ForMathlib.Matrix.welchBound_coherence (colVec A)
    (norm_colVec_eq_one hunit) hcard
  simp only [Fintype.card_fin, norm_inner_colVec_eq] at hbound
  exact (ENNReal.ofReal_le_ofReal hbound).trans (abs_colInner_le_mutualCoherence hunit hjk)

/-- **Equiangular tight frame equality characterization for `mutualCoherence`** ([Welch1974]). -/
theorem mutualCoherence_eq_welch_iff_etf {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    (hunit : HasUnitCols A) (hmN : m < N) :
    mutualCoherence A =
        ENNReal.ofReal (Real.sqrt (((N : ℝ) - m) / ((m : ℝ) * ((N : ℝ) - 1)))) ↔
      A * A.transpose = ((N : ℝ) / m) • (1 : Matrix (Fin m) (Fin m) ℝ) ∧
        ∀ j k : Fin N, j ≠ k →
          |colInner A j k| = Real.sqrt (((N : ℝ) - m) / ((m : ℝ) * ((N : ℝ) - 1))) := by
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin N) := by
    simpa only [Fintype.card_fin] using hmN
  have hiff := Cslib.ForMathlib.Matrix.welchBound_coherence_eq_iff_etf (colVec A)
    (norm_colVec_eq_one hunit) hcard
  simp only [Fintype.card_fin, norm_inner_colVec_eq, frameOp_colVec_eq,
    RCLike.ofReal_real_eq_id, id_eq] at hiff
  rw [← hiff]
  constructor
  · intro heq j k hjk
    have hle := abs_colInner_le_mutualCoherence hunit hjk
    rw [heq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle
  · intro hle
    exact le_antisymm
      (mutualCoherence_le_of_unit hunit fun j k hjk => ENNReal.ofReal_le_ofReal (hle j k hjk))
      (welch_le_mutualCoherence hunit hmN)

/-! ### 2. DeVore prime-field Reed–Solomon sensing matrix -/

/-- Degree-`≤ r` polynomial over `ZMod p` encoded by base-`p` digits of `j : Fin (p ^ (r + 1))`. -/
@[expose] noncomputable def devorePoly (p r : ℕ) (j : Fin (p ^ (r + 1))) : Polynomial (ZMod p) :=
  ∑ d : Fin (r + 1),
    Polynomial.C (((j.val / p ^ d.val) % p : ℕ) : ZMod p) * Polynomial.X ^ d.val

/-- DeVore's explicit `{0, 1}` measurement matrix of size `p² × p^{r+1}` ([DeVore2007]). -/
@[expose] noncomputable def devoreBinaryMatrix (p r : ℕ) :
    Matrix (Fin (p ^ 2)) (Fin (p ^ (r + 1))) ℝ :=
  Matrix.of fun i j =>
    if (devorePoly p r j).eval ((i.val / p : ℕ) : ZMod p) = ((i.val % p : ℕ) : ZMod p)
    then 1 else 0

/-- Column-normalized DeVore Reed–Solomon sensing matrix `(1 / √p) • devoreBinaryMatrix p r`
([DeVore2007]). -/
@[expose] noncomputable def devoreMatrix (p r : ℕ) :
    Matrix (Fin (p ^ 2)) (Fin (p ^ (r + 1))) ℝ :=
  (1 / Real.sqrt p) • devoreBinaryMatrix p r

/-- Every entry of `devoreBinaryMatrix p r` is either `0` or `1`. -/
theorem devoreBinaryMatrix_entry_zero_or_one (p r : ℕ)
    (i : Fin (p ^ 2)) (j : Fin (p ^ (r + 1))) :
    devoreBinaryMatrix p r i j = 0 ∨ devoreBinaryMatrix p r i j = 1 := by
  simp only [devoreBinaryMatrix, Matrix.of_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma devorePoly_coeff (p r : ℕ) (j : Fin (p ^ (r + 1))) (d : ℕ) :
    (devorePoly p r j).coeff d =
      if d ≤ r then (((j.val / p ^ d) % p : ℕ) : ZMod p) else 0 := by
  rw [devorePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hd : d ≤ r
  · rw [ite_eq_left hd, Finset.sum_eq_single (⟨d, by omega⟩ : Fin (r + 1))]
    · simp only [↓reduceIte]
    · intro k _ hk
      have hne : d ≠ k.val := fun h => hk (Fin.ext h.symm)
      exact ite_eq_right hne
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : d ≠ k.val := by omega
    exact ite_eq_right hne

private lemma devorePoly_natDegree_le (p r : ℕ) (j : Fin (p ^ (r + 1))) :
    (devorePoly p r j).natDegree ≤ r := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
  rw [devorePoly_coeff, ite_eq_right (by omega)]

private lemma devorePoly_injective {p : ℕ} (hp : 0 < p) (r : ℕ) :
    Function.Injective (devorePoly p r) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro j₁ j₂ h
  refine Fin.ext (Nat.eq_of_div_pow_mod_eq j₁.isLt j₂.isLt fun d hd => ?_)
  have hc := congrArg (fun P : Polynomial (ZMod p) => P.coeff d) h
  rw [devorePoly_coeff, devorePoly_coeff, ite_eq_left (by omega : d ≤ r),
    ite_eq_left (by omega : d ≤ r)] at hc
  have hval := congrArg ZMod.val hc
  rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)] at hval

/-- Row-index pairing `(x, y) ↦ x * p + y` from `Fin p × Fin p` to `Fin (p ^ 2)`. -/
private def devoreRowIdx {p : ℕ} (xy : Fin p × Fin p) : Fin (p ^ 2) :=
  ⟨xy.1.val * p + xy.2.val, by
    have h1 : xy.1.val + 1 ≤ p := xy.1.isLt
    have h2 : (xy.1.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p h1
    have h3 : xy.1.val * p + xy.2.val < (xy.1.val + 1) * p := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [sq]
    omega⟩

private lemma devoreRowIdx_div_mod {p : ℕ} (hp : 0 < p) (x y : Fin p) :
    (devoreRowIdx (x, y)).val / p = x.val ∧ (devoreRowIdx (x, y)).val % p = y.val := by
  dsimp only [devoreRowIdx]
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt y.isLt, add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt]

private lemma colInner_devoreBinaryMatrix_eq_sum_prod {p : ℕ} (hp : 0 < p) (r : ℕ)
    (j₁ j₂ : Fin (p ^ (r + 1))) :
    colInner (devoreBinaryMatrix p r) j₁ j₂ =
      ∑ x : Fin p, ∑ y : Fin p,
        devoreBinaryMatrix p r (devoreRowIdx (x, y)) j₁ *
          devoreBinaryMatrix p r (devoreRowIdx (x, y)) j₂ := by
  rw [colInner, show (∑ x : Fin p, ∑ y : Fin p,
        devoreBinaryMatrix p r (devoreRowIdx (x, y)) j₁ *
          devoreBinaryMatrix p r (devoreRowIdx (x, y)) j₂) =
      ∑ xy : Fin p × Fin p,
        devoreBinaryMatrix p r (devoreRowIdx xy) j₁ *
          devoreBinaryMatrix p r (devoreRowIdx xy) j₂ from
      (Fintype.sum_prod_type fun xy : Fin p × Fin p =>
        devoreBinaryMatrix p r (devoreRowIdx xy) j₁ *
          devoreBinaryMatrix p r (devoreRowIdx xy) j₂).symm]
  symm
  refine Finset.sum_bij (fun xy _ => devoreRowIdx xy) (fun _ _ => Finset.mem_univ _)
    (fun xy₁ _ xy₂ _ heq => ?_) (fun i _ => ?_) (fun _ _ => rfl)
  · have hval : (devoreRowIdx xy₁).val = (devoreRowIdx xy₂).val := congrArg Fin.val heq
    have h1 := devoreRowIdx_div_mod hp xy₁.1 xy₁.2
    have h2 := devoreRowIdx_div_mod hp xy₂.1 xy₂.2
    exact Prod.ext (Fin.ext (by rw [← h1.1, hval, h2.1])) (Fin.ext (by rw [← h1.2, hval, h2.2]))
  · have hdiv_lt : i.val / p < p := Nat.div_lt_of_lt_mul (by simpa only [sq] using i.isLt)
    refine ⟨(⟨i.val / p, hdiv_lt⟩, ⟨i.val % p, Nat.mod_lt _ hp⟩), Finset.mem_univ _, ?_⟩
    ext
    dsimp only [devoreRowIdx]
    rw [Nat.mul_comm, Nat.div_add_mod]

private lemma sum_devoreBinaryMatrix_fiber {p : ℕ} (hp : 0 < p) (r : ℕ)
    (j₁ j₂ : Fin (p ^ (r + 1))) (x : Fin p) :
    ∑ y : Fin p,
        devoreBinaryMatrix p r (devoreRowIdx (x, y)) j₁ *
          devoreBinaryMatrix p r (devoreRowIdx (x, y)) j₂ =
      if (devorePoly p r j₁).eval (x.val : ZMod p) = (devorePoly p r j₂).eval (x.val : ZMod p)
      then (1 : ℝ) else 0 := by
  have : NeZero p := ⟨hp.ne'⟩
  have hterm (y : Fin p) :
      devoreBinaryMatrix p r (devoreRowIdx (x, y)) j₁ *
        devoreBinaryMatrix p r (devoreRowIdx (x, y)) j₂ =
      if (devorePoly p r j₁).eval (x.val : ZMod p) = (y.val : ZMod p) ∧
          (devorePoly p r j₂).eval (x.val : ZMod p) = (y.val : ZMod p)
      then (1 : ℝ) else 0 := by
    obtain ⟨hd, hm⟩ := devoreRowIdx_div_mod hp x y
    simp only [devoreBinaryMatrix, Matrix.of_apply, hd, hm]
    split_ifs <;> simp_all
  simp_rw [hterm]
  by_cases heq : (devorePoly p r j₁).eval (x.val : ZMod p) =
      (devorePoly p r j₂).eval (x.val : ZMod p)
  · rw [ite_eq_left heq]
    let y₀ : Fin p := ⟨((devorePoly p r j₁).eval (x.val : ZMod p)).val, ZMod.val_lt _⟩
    rw [Finset.sum_eq_single y₀]
    · have hy₀ : ((y₀.val : ℕ) : ZMod p) = (devorePoly p r j₁).eval (x.val : ZMod p) :=
        ZMod.natCast_zmod_val _
      rw [ite_eq_left ⟨hy₀.symm, heq ▸ hy₀.symm⟩]
    · intro y _ hyne
      refine ite_eq_right fun h => hyne (Fin.ext ?_)
      have hv := congrArg ZMod.val h.1
      rw [ZMod.val_natCast_of_lt y.isLt] at hv
      exact hv.symm
    · intro h
      exact absurd (Finset.mem_univ y₀) h
  · rw [ite_eq_right heq]
    refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => heq (h.1.trans h.2.symm)

private lemma colInner_devoreBinaryMatrix (p r : ℕ) [NeZero p]
    (j₁ j₂ : Fin (p ^ (r + 1))) :
    colInner (devoreBinaryMatrix p r) j₁ j₂ =
      ((Finset.univ.filter fun x : ZMod p =>
        (devorePoly p r j₁).eval x = (devorePoly p r j₂).eval x).card : ℝ) := by
  have hp : 0 < p := NeZero.pos p
  rw [colInner_devoreBinaryMatrix_eq_sum_prod hp r j₁ j₂]
  simp_rw [sum_devoreBinaryMatrix_fiber hp r j₁ j₂]
  have hcast_sum : ∑ x : Fin p,
      (if (devorePoly p r j₁).eval (x.val : ZMod p) = (devorePoly p r j₂).eval (x.val : ZMod p)
       then (1 : ℝ) else 0) =
      ∑ x : ZMod p,
        (if (devorePoly p r j₁).eval x = (devorePoly p r j₂).eval x then (1 : ℝ) else 0) := by
    refine Finset.sum_bij (fun (x : Fin p) _ => (x.val : ZMod p))
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => Fin.ext (by
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt x₁.isLt, ZMod.val_natCast_of_lt x₂.isLt] at hv))
      (fun z _ => ⟨⟨z.val, ZMod.val_lt z⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩)
      (fun _ _ => rfl)
  rw [hcast_sum, Finset.sum_boole]

private lemma colInner_devoreMatrix (p r : ℕ) [NeZero p]
    (j₁ j₂ : Fin (p ^ (r + 1))) :
    colInner (devoreMatrix p r) j₁ j₂ =
      ((Finset.univ.filter fun x : ZMod p =>
        (devorePoly p r j₁).eval x = (devorePoly p r j₂).eval x).card : ℝ) / (p : ℝ) := by
  have hscale : colInner (devoreMatrix p r) j₁ j₂ =
      (1 / Real.sqrt p) ^ 2 * colInner (devoreBinaryMatrix p r) j₁ j₂ := by
    sum_ring [colInner, devoreMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [hscale, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p),
    colInner_devoreBinaryMatrix p r j₁ j₂]
  ring

/-- Every column of `devoreMatrix p r` has unit Euclidean norm for all `0 < p`. -/
theorem devoreMatrix_hasUnitCols (p r : ℕ) (hp : 0 < p) :
    HasUnitCols (devoreMatrix p r) := by
  have : NeZero p := ⟨hp.ne'⟩
  intro j
  simp_rw [sq]
  change colInner (devoreMatrix p r) j j = 1
  rw [colInner_devoreMatrix p r j j]
  simp only [Finset.filter_true, Finset.card_univ, ZMod.card]
  exact div_self (Nat.cast_ne_zero.mpr hp.ne')

/-- **DeVore coherence upper bound** ([DeVore2007]): `mutualCoherence (devoreMatrix p r) ≤ r / p`.
-/
theorem devoreMatrix_mutualCoherence_le (p r : ℕ) [Fact p.Prime] :
    mutualCoherence (devoreMatrix p r) ≤ (r : ℝ≥0∞) / p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  refine mutualCoherence_le_of_unit (devoreMatrix_hasUnitCols p r hp.pos) fun j₁ j₂ hne => ?_
  rw [← ENNReal.ofReal_div_natCast r p hp.pos, colInner_devoreMatrix p r j₁ j₂,
    abs_of_nonneg (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpoly_ne : devorePoly p r j₁ ≠ devorePoly p r j₂ :=
    fun h => hne (devorePoly_injective hp.pos r h)
  have hcard := Cslib.Code.card_filter_eval_eq_eval_le (α := id) Function.injective_id
    (devorePoly_natDegree_le p r j₁) (devorePoly_natDegree_le p r j₂) hpoly_ne
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg p)

private lemma base_digits_sum_lt {p : ℕ} :
    ∀ k : ℕ, ∀ c : ℕ → ℕ, (∀ d < k, c d < p) →
      ∑ d : Fin k, c d.val * p ^ d.val < p ^ k := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, Nat.zero_lt_one]
  | succ k ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih c (fun d hd => hc d (Nat.lt_succ_of_lt hd))
    have h2 : c k + 1 ≤ p := hc k (Nat.lt_succ_self k)
    have h3 : (c k + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    rw [pow_succ']
    omega

private lemma base_digits_extract {p : ℕ} (hp : 0 < p) :
    ∀ k : ℕ, ∀ c : ℕ → ℕ, (∀ d < k, c d < p) →
      ∀ d : ℕ, d < k → ((∑ t : Fin k, c t.val * p ^ t.val) / p ^ d) % p = c d := by
  intro k
  induction k with
  | zero =>
    intro _ _ d hd
    omega
  | succ k ih =>
    intro c hc d hd
    have hsplit : ∑ t : Fin (k + 1), c t.val * p ^ t.val =
        c 0 + p * ∑ t : Fin k, c (t.val + 1) * p ^ t.val := by
      rw [Fin.sum_univ_succ]
      sum_ring [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · rw [pow_zero, Nat.div_one, hsplit, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hc 0 (Nat.succ_pos k))]
    · have hd' : d - 1 < k := by omega
      have hpow : p ^ d = p * p ^ (d - 1) := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul, hsplit, Nat.add_mul_div_left _ _ hp,
        Nat.div_eq_of_lt (hc 0 (Nat.succ_pos k)), zero_add]
      have hrec := ih (fun t => c (t + 1)) (fun t ht => hc (t + 1) (Nat.succ_lt_succ ht))
        (d - 1) hd'
      have hidx : d - 1 + 1 = d := by omega
      rwa [hidx] at hrec

/-- Every polynomial `Q : Polynomial (ZMod p)` of degree `≤ r` is realized by some column index
`j : Fin (p ^ (r + 1))` of `devorePoly p r`. -/
private lemma exists_devorePoly_eq {p r : ℕ} (hp : 0 < p) {Q : Polynomial (ZMod p)}
    (hQ : Q.natDegree ≤ r) :
    ∃ j : Fin (p ^ (r + 1)), devorePoly p r j = Q := by
  have : NeZero p := ⟨hp.ne'⟩
  let c : ℕ → ℕ := fun d => (Q.coeff d).val
  have hc_lt : ∀ d < r + 1, c d < p := fun d _ => ZMod.val_lt _
  let j_nat : ℕ := ∑ d : Fin (r + 1), c d.val * p ^ d.val
  refine ⟨⟨j_nat, base_digits_sum_lt (r + 1) c hc_lt⟩, ?_⟩
  ext d
  rw [devorePoly_coeff]
  by_cases hd : d ≤ r
  · rw [ite_eq_left hd]
    have hext := base_digits_extract hp (r + 1) c hc_lt d (by omega)
    change (((j_nat / p ^ d) % p : ℕ) : ZMod p) = Q.coeff d
    rw [hext]
    exact ZMod.natCast_zmod_val (Q.coeff d)
  · rw [ite_eq_right hd]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < d)).symm

/-- The monic polynomial `∏ t : Fin r, (X - t)` has at least `r` distinct roots in `ZMod p`
whenever `r < p`. -/
private lemma card_roots_prod_X_sub_C_ge {p r : ℕ} [NeZero p] (hr : r < p) :
    let Q : Polynomial (ZMod p) :=
      ∏ t : Fin r, (Polynomial.X - Polynomial.C ((t.val : ℕ) : ZMod p))
    r ≤ (Finset.univ.filter fun x : ZMod p =>
      Q.eval x = (0 : Polynomial (ZMod p)).eval x).card := by
  intro Q
  let emb : Fin r ↪ ZMod p :=
    ⟨fun t => ((t.val : ℕ) : ZMod p), fun t₁ t₂ h => Fin.ext (by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (t₁.isLt.trans hr),
        ZMod.val_natCast_of_lt (t₂.isLt.trans hr)] at hv)⟩
  have hsub : (Finset.univ : Finset (Fin r)).map emb ⊆
      Finset.univ.filter fun x : ZMod p => Q.eval x = (0 : Polynomial (ZMod p)).eval x := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Polynomial.eval_zero, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_self _
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc

/-- **DeVore exact coherence** ([DeVore2007]): when `r < p`,
`mutualCoherence (devoreMatrix p r) = r / p`. -/
theorem devoreMatrix_mutualCoherence_eq (p r : ℕ) [Fact p.Prime] (hr : r < p) :
    mutualCoherence (devoreMatrix p r) = (r : ℝ≥0∞) / p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  refine le_antisymm (devoreMatrix_mutualCoherence_le p r) ?_
  rcases Nat.eq_zero_or_pos r with rfl | _
  · simp only [Nat.cast_zero, ENNReal.zero_div, zero_le]
  · let Q : Polynomial (ZMod p) :=
      ∏ t : Fin r, (Polynomial.X - Polynomial.C ((t.val : ℕ) : ZMod p))
    have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ =>
      Polynomial.monic_X_sub_C _
    have hQ_deg : Q.natDegree = r := by
      have h := Polynomial.natDegree_prod_of_monic (Finset.univ : Finset (Fin r))
        (fun t => Polynomial.X - Polynomial.C ((t.val : ℕ) : ZMod p))
        (fun _ _ => Polynomial.monic_X_sub_C _)
      simpa only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] using h
    obtain ⟨jQ, hpoly_jQ⟩ := exists_devorePoly_eq hp.pos hQ_deg.le
    obtain ⟨j0, hpoly_j0⟩ := exists_devorePoly_eq hp.pos (Q := (0 : Polynomial (ZMod p)))
      (by simp only [Polynomial.natDegree_zero, Nat.zero_le])
    have hjne : jQ ≠ j0 := fun h => hQ_monic.ne_zero (by rw [← hpoly_jQ, h, hpoly_j0])
    have hle := abs_colInner_le_mutualCoherence (devoreMatrix_hasUnitCols p r hp.pos) hjne
    rw [colInner_devoreMatrix p r jQ j0, abs_of_nonneg (by positivity), hpoly_jQ,
      hpoly_j0] at hle
    rw [← ENNReal.ofReal_div_natCast r p hp.pos]
    refine (ENNReal.ofReal_le_ofReal ?_).trans hle
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_roots_prod_X_sub_C_ge hr)
      (Nat.cast_nonneg p)

/-- **DeVore deterministic RIP, null-space property, and exact OMP recovery** ([DeVore2007]):
for any prime `p` and degree `r`, `devoreMatrix p r` satisfies `HasRIP` of order `s` with constant
`(s - 1) * r / p` for `1 ≤ s`, and whenever `2 * s * r < p + r`, it satisfies
`HasNullSpaceProperty` (equivalent to unique exact Basis Pursuit recovery via
`hasNullSpaceProperty_iff_basisPursuit_unique`) and exact `ompRun` recovery for all `s`-sparse
signals. -/
theorem devoreMatrix_rip_and_recovery (p r s : ℕ) [Fact p.Prime] :
    (1 ≤ s → HasRIP (devoreMatrix p r) s (((s : ℝ) - 1) * r / p)) ∧
      (2 * s * r < p + r →
        HasNullSpaceProperty (devoreMatrix p r) s ∧
          ∀ x : Fin (p ^ (r + 1)) → ℝ, IsSparse s x →
            ompRun (devoreMatrix p r) ((devoreMatrix p r).mulVec x) s = x) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hunit := devoreMatrix_hasUnitCols p r hp.pos
  have hμ_le := devoreMatrix_mutualCoherence_le p r
  have hμ_toReal_le : (mutualCoherence (devoreMatrix p r)).toReal ≤ (r : ℝ) / p :=
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((ENNReal.ofReal_div_natCast r p hp.pos).symm ▸ hμ_le)
  constructor
  · intro hs
    obtain ⟨_, hripB⟩ := hasRIP_of_mutualCoherence (s := s) hunit hs
    have hs1 : (0 : ℝ) ≤ (s : ℝ) - 1 := by cast_linarith
    have hδ_le : ((s : ℝ) - 1) * (mutualCoherence (devoreMatrix p r)).toReal ≤
        ((s : ℝ) - 1) * r / p := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hμ_toReal_le hs1
    refine ⟨div_nonneg (mul_nonneg hs1 (Nat.cast_nonneg r)) hp_pos.le, fun x hx => ?_⟩
    obtain ⟨hlo, hhi⟩ := hripB x hx
    have hnn : 0 ≤ l2NormSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor <;> nlinarith
  · intro hsr
    have hμ_condR : 2 * (s : ℝ) * (mutualCoherence (devoreMatrix p r)).toReal <
        1 + (mutualCoherence (devoreMatrix p r)).toReal := by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · have h0 : 0 ≤ (mutualCoherence (devoreMatrix p r)).toReal := ENNReal.toReal_nonneg
        simp only [Nat.cast_zero, mul_zero, zero_mul]
        linarith
      · have h2s1_pos : (0 : ℝ) < 2 * (s : ℝ) - 1 := by cast_linarith
        have h1 : (2 * (s : ℝ) - 1) * (mutualCoherence (devoreMatrix p r)).toReal ≤
            (2 * (s : ℝ) - 1) * ((r : ℝ) / p) :=
          mul_le_mul_of_nonneg_left hμ_toReal_le h2s1_pos.le
        have h2 : (2 * (s : ℝ) - 1) * ((r : ℝ) / p) < 1 := by
          rw [mul_div_assoc', div_lt_one hp_pos]
          cast_linarith
        linarith
    have hμ_cond := (two_mul_mutualCoherence_lt_iff hunit.hasNonzeroCols).mpr hμ_condR
    exact ⟨(hasL1RobustNSP_of_mutualCoherence hunit hμ_cond).toNullSpaceProperty,
      fun x hx => ompRun_exact_recovery hunit hμ_cond hx⟩

end Cslib.CompressedSensing
