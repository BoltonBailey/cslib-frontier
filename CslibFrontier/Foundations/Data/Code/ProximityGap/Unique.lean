/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.BerlekampWelch
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolynomialDegree
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateResultant
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Content

/-!
# Proximity gaps for Reed–Solomon codes in the unique-decoding regime

This module proves correlated agreement and proximity gaps for Reed–Solomon codes in the
unique-decoding regime `2 * e + k ≤ |ι|` over arbitrary fields, following Ben-Sasson, Carmon,
Ishai, Kopparty, and Saraf [BenSassonCarmonIshaiKoppartySaraf2020], Theorem 4.1 (affine lines),
Theorem 6.1 (parameterized curves), and Theorem 1.2 (the finite-field proximity-gap dichotomy).

## Mathematical overview

Let `α : ι → F` be distinct evaluation points with `n = |ι|` and let `e, k : ℕ` satisfy
`2 * e + k ≤ n`. Given `d + 1` words `u : Fin (d + 1) → (ι → F)` and a finite set `S : Finset F`
of size strictly greater than `d * n` such that every curve point `∑ j, z ^ (j : ℕ) • u j`
(`z ∈ S`) lies within Hamming distance `e` of `reedSolomon α k`, there exists a single shared
coordinate subset `D' : Finset ι` of size at least `n - e` together with codewords
`v : Fin (d + 1) → (ι → F)` in `reedSolomon α k` such that `u j i = v j i` for all `i ∈ D'` and
all `j` (`Cslib.Code.exists_correlatedAgreement_curve_unique`). Specializing `d = 1` yields
correlated agreement on affine lines `u₀ + z • u₁` above the exact threshold `n < #S`
(`Cslib.Code.exists_correlatedAgreement_unique`).

The proof follows the bivariate Berlekamp–Welch interpolation strategy of
[BenSassonCarmonIshaiKoppartySaraf2020, Section 4]:
1. Form the `n × (2 * e + k + 1)` Berlekamp–Welch linear system over `F[Z]` whose first `k + e`
   columns have `Z`-degree `0` and whose last `e + 1` columns have `Z`-degree at most `d`.
2. Show the system has nontrivial kernel over `FractionRing F[Z]` (using
   `Cslib.Code.BerlekampWelch.exists_isSolution` at every `z ∈ S` to annihilate any square full
   minor of `Z`-degree at most `d * (e + 1) < #S`) and extract a nonzero polynomial kernel vector
   `(A, B) ∈ F[Z][X] × F[Z][X]` via `Matrix.cramer` on a maximal independent column subset, giving
   `deg_X A < k + e`, `deg_X B ≤ e`, `deg_Z A ≤ d * (e + 1)`, and `deg_Z B ≤ d * e`.
3. Divide out the `F[Z]`-content of `B` (using Lagrange interpolation on `k + e` points to show it
   also divides `A`), obtaining primitive `B` so that `B(X, z) ≠ 0` for every `z : F`.
4. Factor out `g = gcd A B` in the GCD domain `F[Z][X]` to obtain relatively prime `A₀, B₀`, and
   apply a padded Sylvester resultant multiplicity bound symmetrically in both `X` and `Z` (via
   `Polynomial.Bivariate.swap`). The two resultant degree bounds force `deg_Z B₀ ≤ d * deg_X B₀`
   and `deg_X B₀ * #S ≤ d * n * deg_X B₀`, forcing `B₀` to be a nonzero scalar in `F`.
5. Thus `B ∣ A` in `F[Z][X]`, and the quotient `P = A / B` has `X`-degree `< k` and agrees with
   `∑ j, u j i * Z ^ j` on `D' = {i | B(α i, Z) ≠ 0}` of size at least `n - e`.

## Main results

* `Cslib.Code.hammingDist_curve_le_of_eq_on`: shared agreement of `d + 1` words on a subset of
  size at least `|ι| - e` implies Hamming distance at most `e` at every point on the curve.
* `Cslib.Code.hammingDist_add_smul_le_of_eq_on`: line specialization of
  `Cslib.Code.hammingDist_curve_le_of_eq_on`.
* `Cslib.Code.exists_correlatedAgreement_curve_unique`: correlated agreement on parameterized
  curves of degree `d` in the unique-decoding regime when `d * |ι| < #S`
  ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 6.1]).
* `Cslib.Code.exists_correlatedAgreement_unique`: correlated agreement on affine lines
  `u₀ + z • u₁` in the unique-decoding regime when `|ι| < #S`
  ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 4.1]).
* `Cslib.Code.exists_uniqueMaximal_correlatedAgreement_of_exists`: generic uniqueness step in the
  unique-decoding regime: given an existing correlated-agreement witness for any indexed word
  family, upgrades it to the unique maximal shared agreement set and unique codewords.
* `Cslib.Code.exists_uniqueMaximal_correlatedAgreement_curve_unique`: unique maximal agreement set
  and unique codewords on degree-`d` parameterized curves in the unique-decoding regime
  ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.5 & Theorem 6.1]).
* `Cslib.Code.exists_uniqueMaximal_correlatedAgreement_unique`: unique maximal agreement set and
  unique codewords on affine lines in the unique-decoding regime
  ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.4, Theorem 4.1 & Remark 4.1]).
* `Cslib.Code.proximityGap_curve_unique`: finite-field proximity-gap dichotomy for parameterized
  curves in the unique-decoding regime.
* `Cslib.Code.proximityGap_unique`: finite-field proximity-gap dichotomy for affine lines in the
  unique-decoding regime ([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.2]).

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

public section

namespace Cslib.Code

open Finset Polynomial
open Cslib.ForMathlib.Matrix (natDegree_det_le_sum)
open Cslib.ForMathlib.Polynomial.Bivariate
open scoped Polynomial.Bivariate

variable {F ι : Type*} [Field F]

/-! ### Private algebraic helpers: degree bounds, Gauss coprimality, and Sylvester resultants -/

section Helpers

private lemma card_filter_eval_ne_zero_ge {R : Type*} [CommRing R] [IsDomain R]
    [Fintype ι] [DecidableEq R] {β : ι → R} (hβ : Function.Injective β)
    {p : R[X]} (hp : p ≠ 0) :
    Fintype.card ι - p.natDegree ≤ (Finset.univ.filter fun i => p.eval (β i) ≠ 0).card := by
  have h1 := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hp hβ.injOn
    (s := Finset.univ.filter fun i => p.eval (β i) = 0) fun _ hi => (mem_filter.1 hi).2
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun i => p.eval (β i) = 0)
  rw [card_univ] at h2
  exact Nat.sub_le_of_le_add
    ((h2.symm.trans_le (Nat.add_le_add_right h1 _)).trans_eq (add_comm _ _))

private noncomputable def curveCoordPoly [DecidableEq F] {d : ℕ} (u : Fin (d + 1) → (ι → F))
    (i : ι) : F[X] :=
  ofFn (d + 1) fun j => u j i

private lemma eval_curveCoordPoly [DecidableEq F] {d : ℕ} (u : Fin (d + 1) → (ι → F)) (i : ι)
    (z : F) :
    (curveCoordPoly u i).eval z = (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) i := by
  simp only [curveCoordPoly, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma natDegree_curveCoordPoly_le [DecidableEq F] {d : ℕ} (u : Fin (d + 1) → (ι → F))
    (i : ι) : (curveCoordPoly u i).natDegree ≤ d :=
  Nat.lt_succ_iff.1 (ofFn_natDegree_lt (Nat.succ_pos d) _)

private lemma coeff_curveCoordPoly [DecidableEq F] {d : ℕ} (u : Fin (d + 1) → (ι → F)) (i : ι)
    (j : Fin (d + 1)) : (curveCoordPoly u i).coeff (j : ℕ) = u j i :=
  ofFn_coeff_eq_val_of_lt _ j.isLt

private lemma degree_coeff_swap_lt {p : F[X][Y]} {k : ℕ} (hp : p.degree < k) (d : ℕ) :
    ((Bivariate.swap p).coeff d).degree < k :=
  (degree_lt_iff_coeff_zero _ _).2 fun t ht => by
    rw [Bivariate.coeff_coeff_swap,
      coeff_eq_zero_of_degree_lt (hp.trans_le (Nat.cast_le.2 ht)), coeff_zero]

private lemma natDegree_swap_right_le_of_mul {p q r : F[X][Y]} (hr : r ≠ 0) (heq : p = r * q) :
    (Bivariate.swap q).natDegree ≤ (Bivariate.swap p).natDegree := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [heq, Bivariate.natDegree_swap_mul hr hq]
    exact Nat.le_add_left _ _

/-! ### Linear algebra helper: invertible submatrix and Cramer kernel extraction -/

private lemma exists_det_ne_zero_submatrix_of_linearIndependent_cols {κ ι' : Type*}
    [Fintype κ] [DecidableEq κ] [Finite ι']
    {K : Type*} [Field K] (A : Matrix ι' κ K)
    (hli : LinearIndependent K fun j : κ => fun i : ι' => A i j) :
    ∃ ρ : κ → ι', (A.submatrix ρ id).det ≠ 0 := by
  classical
  have hspan : Submodule.span K (Set.range fun i : ι' => A i) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    exact hφ_ne <| (Pi.basisFun K κ).ext fun j => by
      simpa [Pi.basisFun_apply] using Fintype.linearIndependent_iff.1 hli
        (fun j => φ (Pi.single j 1)) (funext fun i => by
          have h0 : φ (A i) = 0 := hφ_le (Submodule.subset_span ⟨i, rfl⟩)
          rw [← (Pi.basisFun K κ).sum_repr (A i), map_sum] at h0
          simpa [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_repr, Pi.basisFun_apply,
            map_smul, mul_comm] using h0) j
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range fun i : ι' => A i)
  let _ : Fintype s := ((Set.finite_range fun i : ι' => A i).subset hs_sub).fintype
  let e : κ ≃ s := Fintype.equivOfCardEq <| by
    simpa [Module.finrank_pi] using Module.finrank_eq_card_basis
      (Module.Basis.mk hs_li (by simpa [Subtype.range_coe_subtype] using (hs_span.trans hspan).ge))
  choose ρ hρ using fun j : κ => hs_sub (e j).property
  exact ⟨ρ, isUnit_iff_ne_zero.1 <| (Matrix.isUnit_iff_isUnit_det _).1 <|
    Matrix.linearIndependent_row_iff_isUnit.1 <| by
      convert hs_li.comp e e.injective using 1
      exact funext hρ⟩

private lemma natDegree_cramer_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Finset κ} {j₀ : κ} (hj₀ : j₀ ∉ C) (N : Matrix C C F[X]) (v : C → F[X])
    (colDeg : κ → ℕ) (hN : ∀ a b : C, (N a b).natDegree ≤ colDeg b.val)
    (hv : ∀ a : C, (v a).natDegree ≤ colDeg j₀) (c : C) :
    (N.cramer v c).natDegree ≤ ∑ t ∈ Finset.univ.erase c.val, colDeg t := by
  rw [Matrix.cramer_apply]
  have hdet := natDegree_det_le_sum (N.updateCol c v)
    (fun b => if b = c then colDeg j₀ else colDeg b.val) fun a b => by
      by_cases hbc : b = c <;> simp [hbc, hN, hv]
  have h1 : ∑ b : C, (if b = c then colDeg j₀ else colDeg b.val) + colDeg c.val =
      colDeg j₀ + ∑ t ∈ C, colDeg t := by
    rw [← Finset.add_sum_erase _ _ (mem_univ c),
      Finset.sum_congr rfl fun b hb => ite_eq_right (mem_erase.1 hb).1, ite_eq_left rfl,
      ← Finset.sum_coe_sort C colDeg,
      ← Finset.add_sum_erase _ (fun b : C => colDeg b.val) (mem_univ c)]
    omega
  have h2 : colDeg j₀ + ∑ t ∈ C, colDeg t ≤
      colDeg c.val + ∑ t ∈ Finset.univ.erase c.val, colDeg t := by
    rw [← Finset.sum_insert hj₀, Finset.add_sum_erase _ colDeg (mem_univ c.val)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

private lemma exists_max_indep_cols {κ ι' : Type*} [Finite κ]
    {K : Type*} [Field K]
    (MK : Matrix ι' κ K) (hdep : ¬ LinearIndependent K fun j : κ => fun r : ι' => MK r j) :
    ∃ (C : Finset κ) (j₀ : κ) (w : C → K),
      LinearIndependent K (fun c : C => fun r : ι' => MK r c.val) ∧
      j₀ ∉ C ∧ ∑ c : C, w c • (fun r : ι' => MK r c.val) = fun r : ι' => MK r j₀ := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image
    (Finset.univ.filter fun C : Finset κ =>
      LinearIndependent K fun c : C => fun r : ι' => MK r c.val)
    Finset.card ⟨∅, mem_filter.2 ⟨mem_univ _, linearIndependent_empty_type⟩⟩
  have hC_li : LinearIndependent K fun c : C => fun r : ι' => MK r c.val := (mem_filter.1 hC_mem).2
  have ⟨j₀, hj₀⟩ : ∃ j₀ : κ, j₀ ∉ C := by
    by_contra! hall
    exact hdep (hC_li.comp (fun j : κ => (⟨j, hall j⟩ : C)) fun _ _ h => congrArg Subtype.val h)
  have hspan : (fun r : ι' => MK r j₀) ∈
      Submodule.span K (Set.range fun c : C => fun r : ι' => MK r c.val) := by
    by_contra hnot
    have hC_on : LinearIndepOn K (fun j r => MK r j) (C : Set κ) := hC_li
    have hli' : LinearIndependent K
        fun c : (insert j₀ C : Finset κ) => fun r : ι' => MK r c.val := by
      have h := hC_on.insert (by rwa [Set.image_eq_range])
      rwa [← Finset.coe_insert] at h
    have hle := hC_max (insert j₀ C) (mem_filter.2 ⟨mem_univ _, hli'⟩)
    rw [card_insert_of_notMem hj₀] at hle
    omega
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hspan
  exact ⟨C, j₀, w, hC_li, hj₀, hw⟩

/-- Extract a nonzero vector in the kernel of a matrix over `F[X]` with linearly dependent columns
over `FractionRing F[X]`, bounding each entry's degree by the sum of all *other* column degrees. -/
private lemma exists_cramer_kernel_vec {κ ι' : Type*} [Fintype κ] [DecidableEq κ] [Finite ι']
    (M : Matrix ι' κ F[X]) (colDeg : κ → ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ colDeg j)
    (hdep : ¬ LinearIndependent (FractionRing F[X])
      fun j => fun i => algebraMap F[X] (FractionRing F[X]) (M i j)) :
    ∃ x : κ → F[X], x ≠ 0 ∧ M.mulVec x = 0 ∧
      ∀ j, (x j).natDegree ≤ ∑ c ∈ Finset.univ.erase j, colDeg c := by
  let K := FractionRing F[X]
  let iK : F[X] →+* K := algebraMap F[X] K
  let MK : Matrix ι' κ K := M.map iK
  obtain ⟨C, j₀, w, hC_li, hj₀, hw⟩ := exists_max_indep_cols MK hdep
  obtain ⟨ρ, hρ_det⟩ := exists_det_ne_zero_submatrix_of_linearIndependent_cols
    (MK.submatrix id (fun c : C => c.val)) hC_li
  let N : Matrix C C F[X] := M.submatrix ρ (·.val)
  have hN_det : N.det ≠ 0 := fun h0 => hρ_det <|
    (RingHom.map_det iK N).symm.trans (by rw [h0, map_zero])
  let v : C → F[X] := fun c => M (ρ c) j₀
  let x : κ → F[X] := fun j =>
    if j = j₀ then N.det else if hj : j ∈ C then -(N.cramer v ⟨j, hj⟩) else 0
  have hNw : (N.map iK).mulVec w = fun c => iK (v c) := funext fun c => by
    simpa [Matrix.mulVec, dotProduct, N, MK, v, mul_comm] using congrFun hw (ρ c)
  have hcramer_eq (c : C) : iK (N.cramer v c) = iK N.det * w c :=
    congrFun (Matrix.map_cramer_eq_det_smul iK hNw) c
  have hMx : M.mulVec x = 0 := funext fun r => IsFractionRing.injective F[X] K <| by
    rw [Pi.zero_apply, map_zero]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (insert j₀ C)) fun j _ hj => by simp_all [x],
      Finset.sum_insert hj₀, ← Finset.sum_coe_sort C]
    have hsum : ∑ c : C, iK (M r c.val) * iK (x c.val) =
        -(iK N.det * ∑ c : C, w c * MK r c.val) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hne : c.val ≠ j₀ := fun h => hj₀ (h ▸ c.property)
      simp only [x, hne, ↓reduceIte, c.property, ↓reduceDIte, map_neg, hcramer_eq c, MK,
        Matrix.map_apply]
      ring
    have hrw : ∑ c : C, w c * MK r c.val = MK r j₀ := by
      simpa [Finset.sum_apply, Pi.smul_apply] using congrFun hw r
    rw [hsum, hrw]
    simp only [x, ↓reduceIte, MK, Matrix.map_apply]
    ring
  refine ⟨x, fun hx0 => hN_det (by simpa [x] using congrFun hx0 j₀), hMx, fun j => ?_⟩
  by_cases hj : j = j₀
  · subst hj
    simp only [x, ↓reduceIte]
    exact ((natDegree_det_le_sum N (fun c => colDeg c.val)
      fun a b => hM (ρ a) b.val).trans_eq
      (Finset.sum_coe_sort C colDeg)).trans
      (Finset.sum_le_sum_of_subset fun c hc => mem_erase.2 ⟨fun h => hj₀ (h ▸ hc), mem_univ c⟩)
  · by_cases hm : j ∈ C
    · simpa [x, hj, hm] using
        natDegree_cramer_le hj₀ N v colDeg
          (fun a b => hM (ρ a) b.val) (fun a => hM (ρ a) j₀) ⟨j, hm⟩
    · simp [x, hj, hm]

/-! ### Stage 1: primitive bivariate Berlekamp–Welch interpolant -/

private noncomputable def bwMatrix [DecidableEq F] {d : ℕ} (α : ι → F)
    (u : Fin (d + 1) → (ι → F)) (k e : ℕ) : Matrix ι (Fin (k + e) ⊕ Fin (e + 1)) F[X] :=
  fun i => Sum.elim (fun t => C (α i ^ (t : ℕ)))
    (fun t => -(curveCoordPoly u i * C (α i ^ (t : ℕ))))

private lemma bwMatrix_natDegree_le [DecidableEq F] {d : ℕ} (α : ι → F)
    (u : Fin (d + 1) → (ι → F)) (k e : ℕ) (i : ι) (j : Fin (k + e) ⊕ Fin (e + 1)) :
    (bwMatrix α u k e i j).natDegree ≤ Sum.elim (fun _ => 0) (fun _ => d) j := by
  cases j with
  | inl t => exact (natDegree_C _).le
  | inr t =>
    change (-(curveCoordPoly u i * C (α i ^ (t : ℕ)))).natDegree ≤ d
    have := natDegree_curveCoordPoly_le u i
    nat_degree

private lemma berlekampWelch_cols_not_linearIndependent [Fintype ι] [DecidableEq F]
    {α : ι → F} {e k d : ℕ}
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hde_lt_S : d * (e + 1) < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e)
    (hk1 : 1 ≤ k) :
    ¬ LinearIndependent (FractionRing F[X])
      fun j => fun i => algebraMap F[X] (FractionRing F[X]) (bwMatrix α u k e i j) := by
  intro hli
  let Col := Fin (k + e) ⊕ Fin (e + 1)
  let iK := algebraMap F[X] (FractionRing F[X])
  obtain ⟨ρ, hρ_det⟩ := exists_det_ne_zero_submatrix_of_linearIndependent_cols
    ((bwMatrix α u k e).map iK) hli
  let N : Matrix Col Col F[X] := (bwMatrix α u k e).submatrix ρ id
  have hN_det : N.det ≠ 0 := fun h0 => hρ_det <|
    (RingHom.map_det iK N).symm.trans (by rw [h0, map_zero])
  have hN_deg : N.det.natDegree ≤ d * (e + 1) :=
    (natDegree_det_le_sum N (Sum.elim (fun _ => 0) (fun _ => d))
      fun a b => bwMatrix_natDegree_le α u k e (ρ a) b).trans_eq <| by
        rw [Fintype.sum_sum_type]
        simp [mul_comm]
  have hN_eval_zero : ∀ z ∈ S, N.det.eval z = 0 := fun z hz => by
    obtain ⟨c, hcRS, hdist⟩ := hclose z hz
    obtain ⟨p, hp_deg, rfl⟩ := mem_reedSolomon.1 hcRS
    obtain ⟨E, Q, hsol⟩ := BerlekampWelch.exists_isSolution (α := α)
      (w := ∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) hp_deg
      ((hammingDist_comm _ _).trans_le hdist)
    let y : Col → F := Sum.elim (fun t => Q.coeff t.val) (fun t => E.coeff t.val)
    have hy_ne : y ≠ 0 := fun hy0 => (one_ne_zero : (1 : F) ≠ 0) <| by
      simpa [y, ← hsol.natDegree_eq, hsol.monic.coeff_natDegree] using
        congrFun hy0 (Sum.inr ⟨e, Nat.lt_succ_self e⟩)
    have hNy : (N.map (evalRingHom z)).mulVec y = 0 := funext fun a => by
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have hdegQ : Q.natDegree < k + e := by
        have := hsol.degree_lt
        nat_degree
      have hQsum : ∑ t : Fin (k + e), (N.map (evalRingHom z)) a (.inl t) * y (.inl t) =
          Q.eval (α (ρ a)) := by
        rw [eval_eq_sum_range' hdegQ, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun t _ => by
          simp only [N, bwMatrix, y, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Sum.elim_inl,
            coe_evalRingHom, eval_C, mul_comm]
      have hEsum : ∑ t : Fin (e + 1), (N.map (evalRingHom z)) a (.inr t) * y (.inr t) =
          -((∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) (ρ a) * E.eval (α (ρ a))) := by
        rw [eval_eq_sum_range' (hsol.natDegree_eq.le.trans_lt (Nat.lt_succ_self e)),
          ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        change eval z (-(curveCoordPoly u (ρ a) * C (α (ρ a) ^ (t : ℕ)))) * E.coeff (t : ℕ) = _
        rw [eval_neg, eval_mul, eval_C, eval_curveCoordPoly]
        ring
      rw [hQsum, hEsum, hsol.eval_eq (ρ a), add_neg_cancel]
    have hdet0 : (N.map (evalRingHom z)).det = 0 := by
      by_contra hnz
      exact hy_ne <| by
        simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hnz),
          Matrix.one_mulVec, Matrix.mulVec_zero] using congrArg (N.map (evalRingHom z))⁻¹.mulVec hNy
    simpa only [coe_evalRingHom] using (RingHom.map_det (evalRingHom z) N).trans hdet0
  exact hN_det (eq_zero_of_degree_lt_of_eval_finset_eq_zero S (by nat_degree) hN_eval_zero)

private lemma exists_div_C_of_dvd_eval {α : ι → F} (hα : Function.Injective α)
    {J : Finset ι} (hJ_ne : 0 < J.card) {Araw : F[X][Y]} {h : F[X]}
    (hdeg : Araw.degree < (J.card : ℕ)) (hdvd : ∀ i ∈ J, h ∣ Araw.eval (C (α i))) :
    ∃ A : F[X][Y], A.degree < (J.card : ℕ) ∧ Araw = C h * A := by
  classical
  let qJ : ι → F[X] := fun i => if hi : i ∈ J then (hdvd i hi).choose else 0
  let A : F[X][Y] := ∑ j ∈ J, C (qJ j) * (Lagrange.basis J α j).map C
  have hA_deg : A.degree < (J.card : ℕ) := by
    have _ (j : ι) (hj : j ∈ J) := Lagrange.natDegree_basis hα.injOn hj
    nat_degree
  refine ⟨A, hA_deg, sub_eq_zero.1 <| eq_zero_of_degree_lt_of_eval_finset_eq_zero
    (J.image (C ∘ α)) (by
      rw [card_image_of_injective _ (C_injective.comp hα)]
      nat_degree) fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
  have hAeval : A.eval (C (α i)) = qJ i := by
    simp only [A, eval_finsetSum, eval_mul, eval_C, eval_map_apply]
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [Lagrange.eval_basis_of_ne hji hi])
      (fun hni => absurd hi hni), Lagrange.eval_basis_self hα.injOn hi, C_1, mul_one]
  simp [hAeval, qJ, hi, ← (hdvd i hi).choose_spec]

private lemma exists_primitive_bivariate_solution [Fintype ι] [DecidableEq F]
    {α : ι → F} {e k d : ℕ} (hα : Function.Injective α)
    (he : 2 * e + k ≤ Fintype.card ι) (hd : 1 ≤ d) (he1 : 1 ≤ e) (hk1 : 1 ≤ k)
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hS : d * Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e) :
    ∃ A B : F[X][Y], B.IsPrimitive ∧ A.degree < (k + e : ℕ) ∧ B.natDegree ≤ e ∧
      (Bivariate.swap A).natDegree ≤ d * (e + 1) ∧
      (Bivariate.swap B).natDegree ≤ d * e ∧
      ∀ i : ι, A.eval (C (α i)) = curveCoordPoly u i * B.eval (C (α i)) := by
  classical
  let colDeg : Fin (k + e) ⊕ Fin (e + 1) → ℕ := Sum.elim (fun _ => 0) (fun _ => d)
  obtain ⟨x, hx_ne, hMx, hx_deg⟩ := exists_cramer_kernel_vec (bwMatrix α u k e) colDeg
    (bwMatrix_natDegree_le α u k e)
    (berlekampWelch_cols_not_linearIndependent u S
      ((Nat.mul_lt_mul_of_pos_left (by omega : e + 1 < Fintype.card ι) (by omega)).trans hS)
      hclose hk1)
  have hsum_colDeg : ∑ c, colDeg c = d * (e + 1) := by
    simp [colDeg, Fintype.sum_sum_type, mul_comm]
  let Araw : F[X][Y] := ofFn (k + e) fun t => x (.inl t)
  let Braw : F[X][Y] := ofFn (e + 1) fun t => x (.inr t)
  have hraw_eval (i : ι) : Araw.eval (C (α i)) = curveCoordPoly u i * Braw.eval (C (α i)) := by
    have hi := congrFun hMx i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_sum_type, bwMatrix,
      Sum.elim_inl, Sum.elim_inr] at hi
    rw [← sub_eq_zero, ← hi]
    sum_ring [Araw, Braw, ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial, ← C_pow]
  have hdegZ_ofFn {m bd : ℕ} (f : Fin m → F[X]) (hf : ∀ t, (f t).natDegree ≤ bd) :
      (Bivariate.swap (ofFn m f)).natDegree ≤ bd :=
    (Bivariate.natDegree_swap_le_iff _ _).2 fun t => by
      by_cases ht : t < m
      · simpa [ofFn_coeff_eq_val_of_lt _ ht] using hf ⟨t, ht⟩
      · simp [ofFn_coeff_eq_zero_of_ge _ (not_lt.1 ht)]
  have hAraw_degZ : (Bivariate.swap Araw).natDegree ≤ d * (e + 1) :=
    hdegZ_ofFn _ fun t => (hx_deg (.inl t)).trans
      (hsum_colDeg ▸ Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
  have hBraw_degZ : (Bivariate.swap Braw).natDegree ≤ d * e :=
    hdegZ_ofFn _ fun t => (hx_deg (.inr t)).trans_eq <| Nat.add_left_cancel (n := d) <|
      (Finset.add_sum_erase Finset.univ colDeg (mem_univ (Sum.inr t))).trans
        (hsum_colDeg.trans (by ring))
  have hBraw_ne : Braw ≠ 0 := fun hB0 => by
    have hA0 : Araw = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero
      (Finset.univ.image (C ∘ α))
      (by
        rw [card_image_of_injective _ (C_injective.comp hα), card_univ]
        exact (ofFn_degree_lt _).trans_le (Nat.cast_le.2 (by omega)))
      fun _ hy => by
        obtain ⟨i, _, rfl⟩ := mem_image.1 hy
        simp [hraw_eval i, hB0]
    exact hx_ne <| funext fun
      | .inl t => congrFun (injective_ofFn (k + e) (hA0.trans (map_zero _).symm)) t
      | .inr t => congrFun (injective_ofFn (e + 1) (hB0.trans (map_zero _).symm)) t
  have hh0 : Braw.content ≠ 0 := content_eq_zero_iff.not.2 hBraw_ne
  obtain ⟨J, -, hJ_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := k + e) (by simpa using (by omega : k + e ≤ Fintype.card ι))
  obtain ⟨A, hA_deg, hAraw_eq⟩ := exists_div_C_of_dvd_eval (Araw := Araw) hα (by omega : 0 < J.card)
    ((ofFn_degree_lt _).trans_eq (congrArg Nat.cast hJ_card.symm)) fun i _ => by
      rw [hraw_eval i, Braw.eq_C_content_mul_primPart, eval_mul, eval_C]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  refine ⟨A, Braw.primPart, Braw.isPrimitive_primPart, hJ_card ▸ hA_deg,
    (natDegree_primPart Braw).symm ▸ Nat.lt_succ_iff.1 (ofFn_natDegree_lt (Nat.succ_pos e) _),
    (natDegree_swap_right_le_of_mul (C_ne_zero.2 hh0) hAraw_eq).trans hAraw_degZ,
    (natDegree_swap_right_le_of_mul (C_ne_zero.2 hh0)
      Braw.eq_C_content_mul_primPart).trans hBraw_degZ,
    fun i => mul_left_cancel₀ hh0 ?_⟩
  have h1 := hraw_eval i
  rw [hAraw_eq] at h1
  nth_rw 2 [Braw.eq_C_content_mul_primPart] at h1
  simpa only [eval_mul, eval_C, mul_left_comm] using h1

/-! ### Stage 2: symmetric Sylvester resultant elimination forces `B ∣ A` -/

private lemma bivariate_slice_resultant_bounds {P Q : F[X][Y]} {W : Finset F} {m : ℕ}
    (hrel : IsRelPrime P Q) (hQ : Q ≠ 0) (hswapP : (Bivariate.swap P).natDegree < W.card)
    (hslice : ∀ z ∈ W, ∃ q : F[X], q.natDegree ≤ m ∧
      P.map (evalRingHom z) = Q.map (evalRingHom z) * q) :
    P.natDegree ≤ m + Q.natDegree ∧
      Q.natDegree * W.card ≤
        Q.natDegree * (Bivariate.swap P).natDegree +
          (m + Q.natDegree) * (Bivariate.swap Q).natDegree := by
  have hdeg : P.natDegree ≤ m + Q.natDegree :=
    natDegree_le_of_map_eval_eq_mul hswapP hslice
  exact ⟨hdeg, card_mul_natDegree_le_of_isRelPrime_resultant hrel hQ hdeg
    (Bivariate.natDegree_coeff_le_natDegree_swap P)
    (Bivariate.natDegree_coeff_le_natDegree_swap Q)
    fun z hz => let ⟨q, hq, hm⟩ := hslice z hz; ⟨q, Nat.add_le_add_right hq _, hm⟩⟩

private lemma resultant_degree_collapse {n k e d aX bX cX aZ bZ sCard iCard : ℕ}
    (he : 2 * e + k ≤ n) (he1 : 1 ≤ e) (hk1 : 1 ≤ k)
    (hS : d * n < sCard) (hbcX : bX + cX ≤ e) (hI : n - cX ≤ iCard)
    (haX : aX ≤ k - 1 + bX) (haZ : aZ ≤ d + bZ)
    (hresX : bX * sCard ≤ bX * aZ + (k - 1 + bX) * bZ)
    (hresZ : bZ * iCard ≤ bZ * aX + (d + bZ) * bX) :
    bX = 0 ∧ bZ = 0 := by
  have hbZ_le : bZ ≤ d * bX := by
    zify [show cX ≤ n by omega, hk1] at hI haX hresZ ⊢
    nlinarith
  have hbX_zero : bX = 0 := by
    by_contra hbX_ne
    zify [hk1] at haZ hresX hS hbZ_le
    nlinarith [show (1 : ℤ) ≤ bX by omega]
  rw [hbX_zero, mul_zero] at hbZ_le
  exact ⟨hbX_zero, Nat.eq_zero_of_le_zero hbZ_le⟩

private lemma exists_quotient_of_bivariate_solution [Fintype ι]
    {α : ι → F} {e k d : ℕ} (hα : Function.Injective α)
    (he : 2 * e + k ≤ Fintype.card ι) (hd : 1 ≤ d) (he1 : 1 ≤ e) (hk1 : 1 ≤ k)
    (wPoly : ι → F[X]) (hwPoly_deg : ∀ i, (wPoly i).natDegree ≤ d)
    (S : Finset F) (hS : d * Fintype.card ι < S.card)
    {A B : F[X][Y]} (hB_prim : B.IsPrimitive) (hB_deg : B.natDegree ≤ e)
    (hA_degZ : (Bivariate.swap A).natDegree ≤ d * (e + 1))
    (hAB_eval : ∀ i : ι, A.eval (C (α i)) = wPoly i * B.eval (C (α i)))
    (hslice : ∀ z ∈ S, ∃ Pz : F[X], Pz.degree < k ∧
      A.map (evalRingHom z) = Pz * B.map (evalRingHom z)) :
    ∃ P : F[X][Y], P.degree < k ∧ A = P * B := by
  classical
  have hB_map_ne (z : F) : B.map (evalRingHom z) ≠ 0 := fun h0 => (one_ne_zero : (1 : ℕ) ≠ 0) <| by
    simpa [natDegree_X_sub_C] using natDegree_eq_zero_of_isUnit <|
      (isPrimitive_iff_isUnit_of_C_dvd.1 hB_prim) _
        (C_X_sub_C_dvd_of_map_evalRingHom_eq_zero h0)
  set g : F[X][Y] := gcd A B
  obtain ⟨A₀, hA_eq⟩ : g ∣ A := gcd_dvd_left A B
  obtain ⟨B₀, hB_eq⟩ : g ∣ B := gcd_dvd_right A B
  have hg_ne : g ≠ 0 := fun h0 => hB_prim.ne_zero (by rw [hB_eq, h0, zero_mul])
  have hB₀_ne : B₀ ≠ 0 := fun h0 => hB_prim.ne_zero (by rw [hB_eq, h0, mul_zero])
  have hrel : IsRelPrime A₀ B₀ := fun r hrA hrB => by
    obtain ⟨s, hs⟩ := dvd_gcd (hA_eq ▸ mul_dvd_mul_left g hrA) (hB_eq ▸ mul_dvd_mul_left g hrB)
    exact isUnit_iff_exists_inv.2 ⟨s, mul_left_cancel₀ hg_ne (by rw [← mul_assoc, ← hs, mul_one])⟩
  have hbcX : B₀.natDegree + g.natDegree ≤ e := by
    have := hB_eq ▸ natDegree_mul hg_ne hB₀_ne
    omega
  have hslice₀ : ∀ z ∈ S, ∃ Pz : F[X], Pz.natDegree ≤ k - 1 ∧
      A₀.map (evalRingHom z) = B₀.map (evalRingHom z) * Pz := fun z hz => by
    obtain ⟨Pz, hPz_deg, hABz⟩ := hslice z hz
    have hgz_ne : g.map (evalRingHom z) ≠ 0 := fun h0 =>
      hB_map_ne z (by rw [hB_eq, Polynomial.map_mul, h0, zero_mul])
    rw [hA_eq, hB_eq, Polynomial.map_mul, Polynomial.map_mul] at hABz
    exact ⟨Pz, by nat_degree,
      (mul_left_cancel₀ hgz_ne (by simpa only [mul_left_comm] using hABz)).trans (mul_comm _ _)⟩
  obtain ⟨haX_le, hres_X⟩ := bivariate_slice_resultant_bounds hrel hB₀_ne
    (((natDegree_swap_right_le_of_mul hg_ne hA_eq).trans hA_degZ).trans_lt
      ((Nat.mul_lt_mul_of_pos_left
        (by omega : e + 1 < Fintype.card ι) (by omega)).trans hS)) hslice₀
  let I : Finset ι := Finset.univ.filter fun i => g.eval (C (α i)) ≠ 0
  have hI_card : Fintype.card ι - g.natDegree ≤ I.card :=
    card_filter_eval_ne_zero_ge (C_injective.comp hα) hg_ne
  have hI_map : ∀ x ∈ I.image α, ∃ p : F[X], p.natDegree ≤ d ∧
      (Bivariate.swap A₀).map (evalRingHom x) =
        (Bivariate.swap B₀).map (evalRingHom x) * p := fun _ hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    refine ⟨wPoly i, hwPoly_deg i, ?_⟩
    rw [← Bivariate.eval_C_eq_map_swap, ← Bivariate.eval_C_eq_map_swap]
    have h1 := hAB_eval i
    rw [hA_eq, hB_eq, eval_mul, eval_mul] at h1
    exact (mul_left_cancel₀ (mem_filter.1 hi).2 (by simpa only [mul_left_comm] using h1)).trans
      (mul_comm _ _)
  obtain ⟨haZ_le, hres_Z⟩ := bivariate_slice_resultant_bounds
    (IsRelPrime.of_map Bivariate.swap (by simpa only [Bivariate.swap_swap_apply] using hrel))
    ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).2 hB₀_ne)
    (by
      rw [Bivariate.swap_swap_apply, card_image_of_injective _ hα]
      omega) hI_map
  simp only [Bivariate.swap_swap_apply, card_image_of_injective _ hα] at hres_Z
  obtain ⟨hbX_zero, hbZ_zero⟩ :=
    resultant_degree_collapse he he1 hk1 hS hbcX hI_card haX_le haZ_le hres_X hres_Z
  set c₀ : F := (B₀.coeff 0).coeff 0
  have hB₀_eq_CC : B₀ = C (C c₀) := by
    have h2 := Nat.eq_zero_of_le_zero
      ((Bivariate.natDegree_coeff_le_natDegree_swap B₀ 0).trans_eq hbZ_zero)
    conv_lhs => rw [eq_C_of_natDegree_eq_zero hbX_zero, eq_C_of_natDegree_eq_zero h2]
  have hc₀_ne : c₀ ≠ 0 := fun h0 => hB₀_ne (by simp [hB₀_eq_CC, h0])
  refine ⟨C (C c₀⁻¹) * A₀, by nat_degree, ?_⟩
  rw [hA_eq, hB_eq, hB₀_eq_CC]
  linear_combination (g * A₀) * (show C (C c₀⁻¹) * C (C c₀) = (1 : F[X][Y]) by
    simp [← C_mul, inv_mul_cancel₀ hc₀_ne]).symm

/-! ### Stage 3: assembling the positive-regime curve theorem -/

private lemma exists_correlatedAgreement_curve_unique_pos [Fintype ι] [DecidableEq F]
    {α : ι → F} {e k d : ℕ} (hα : Function.Injective α)
    (he : 2 * e + k ≤ Fintype.card ι) (hd : 1 ≤ d) (he1 : 1 ≤ e) (hk1 : 1 ≤ k)
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hS : d * Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v : Fin (d + 1) → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        ∀ i ∈ D', ∀ j, u j i = v j i := by
  classical
  obtain ⟨A, B, hB_prim, hA_deg, hB_deg, hA_degZ, _, hAB_eval⟩ :=
    exists_primitive_bivariate_solution hα he hd he1 hk1 u S hS hclose
  let D' : Finset ι := Finset.univ.filter fun i => B.eval (C (α i)) ≠ 0
  have hD'_card : Fintype.card ι - e ≤ D'.card :=
    (Nat.sub_le_sub_left hB_deg _).trans
      (card_filter_eval_ne_zero_ge (C_injective.comp hα) hB_prim.ne_zero)
  obtain ⟨P, hP_deg, hA_eq_PB⟩ := exists_quotient_of_bivariate_solution hα he hd he1 hk1
    (curveCoordPoly u) (natDegree_curveCoordPoly_le u) S hS hB_prim hB_deg hA_degZ hAB_eval
    fun z hz => by
      obtain ⟨c, hcRS, hdist⟩ := hclose z hz
      obtain ⟨Pz, hPz_deg, rfl⟩ := mem_reedSolomon.1 hcRS
      refine ⟨Pz, hPz_deg, BerlekampWelch.eq_mul_of_eval_eq hα he hPz_deg
        ((hammingDist_comm _ _).trans_le hdist) (natDegree_map_le.trans hB_deg)
        (degree_map_le.trans_lt (by rw [Nat.add_comm]; exact hA_deg)) fun i => ?_⟩
      rw [Polynomial.map_evalRingHom_eval, Polynomial.evalEval, Polynomial.map_evalRingHom_eval,
        Polynomial.evalEval, hAB_eval i, eval_mul, eval_curveCoordPoly]
  refine ⟨D', hD'_card, fun j i => ((Bivariate.swap P).coeff (j : ℕ)).eval (α i),
    fun j => eval_mem_reedSolomon α (degree_coeff_swap_lt hP_deg j), fun i hi j => ?_⟩
  have hPi : P.eval (C (α i)) = curveCoordPoly u i :=
    mul_right_cancel₀ (mem_filter.1 hi).2 (by simpa [hA_eq_PB, eval_mul] using hAB_eval i)
  have hcoeff := congrArg (fun q : F[X] => q.coeff (j : ℕ)) hPi
  rw [Bivariate.eval_C_eq_map_swap, coeff_map, coe_evalRingHom, coeff_curveCoordPoly] at hcoeff
  exact hcoeff.symm

end Helpers

/-! ### Public correlated agreement and proximity-gap theorems -/

variable [Fintype ι] [DecidableEq F]

/-- If `d + 1` words `u j` agree with `v j` on a shared subset `D'` of size at least `|ι| - e`,
then every linear combination `∑ j, z ^ j • u j` on the parameterized curve is within Hamming
distance `e` of `∑ j, z ^ j • v j`. -/
theorem hammingDist_curve_le_of_eq_on {e d : ℕ} {D' : Finset ι}
    {u v : Fin (d + 1) → (ι → F)} (hD' : Fintype.card ι - e ≤ D'.card)
    (hagree : ∀ i ∈ D', ∀ j, u j i = v j i) (z : F) :
    hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j)
      (∑ j : Fin (d + 1), z ^ (j : ℕ) • v j) ≤ e :=
  (Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn (s := D') fun i hi => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hagree i hi j]).trans (by omega)

/-- If two words `u₀, u₁` agree with `v₀, v₁` on a shared subset `D'` of size at least `|ι| - e`,
then `u₀ + z • u₁` is within Hamming distance `e` of `v₀ + z • v₁` for every scalar `z : F`. -/
theorem hammingDist_add_smul_le_of_eq_on {e : ℕ} {D' : Finset ι}
    {u₀ u₁ v₀ v₁ : ι → F} (hD' : Fintype.card ι - e ≤ D'.card)
    (hagree : ∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i) (z : F) :
    hammingDist (u₀ + z • u₁) (v₀ + z • v₁) ≤ e :=
  (Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn (s := D') fun i hi => by
    simp [(hagree i hi).1, (hagree i hi).2]).trans (by omega)

/-- **Correlated agreement on parameterized curves in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 6.1]).

Let `α : ι → F` be distinct evaluation points, `2 * e + k ≤ |ι|`, and `u : Fin (d + 1) → (ι → F)`.
If strictly more than `d * |ι|` scalars `z ∈ S` satisfy that the curve point
`∑ j : Fin (d + 1), z ^ (j : ℕ) • u j` lies within Hamming distance `e` of `reedSolomon α k`,
then there exist a single shared coordinate subset `D' : Finset ι` with `|ι| - e ≤ #D'` and
codewords `v : Fin (d + 1) → (ι → F)` in `reedSolomon α k` agreeing with `u` at every
coordinate in `D'`. -/
theorem exists_correlatedAgreement_curve_unique {α : ι → F} {e k d : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hS : d * Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v : Fin (d + 1) → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        ∀ i ∈ D', ∀ j, u j i = v j i := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨z, hz⟩ := Finset.card_pos.1 (by simpa using hS)
    obtain ⟨c, hcRS, hdist⟩ := hclose z hz
    rw [show (∑ j : Fin 1, z ^ (j : ℕ) • u j) = u 0 by simp] at hdist
    have htot := card_filter_eq_add_hammingDist (u 0) c
    exact ⟨Finset.univ.filter fun i => u 0 i = c i, by omega, fun _ => c, fun _ => hcRS,
      fun i hi j => Fin.eq_zero j ▸ (mem_filter.1 hi).2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · let D' : Finset ι := Finset.univ.filter fun i => ∀ j, u j i = 0
    refine ⟨D', ?_, fun _ => 0, fun _ => Submodule.zero_mem _, fun i hi j => (mem_filter.1 hi).2 j⟩
    by_contra hlt
    have hS_sub : S ⊆ Finset.univ.biUnion fun i => (curveCoordPoly u i).roots.toFinset :=
      fun z hz => by
      obtain ⟨c, hcRS, hdist⟩ := hclose z hz
      obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.1 hcRS
      have hp0 : p = 0 := by_contra fun h => Nat.not_lt_zero _ ((natDegree_lt_iff_degree_lt h).2 hp)
      simp only [hp0, eval_zero] at hdist
      change hammingDist _ 0 ≤ e at hdist
      let zeros := Finset.univ.filter fun i =>
        (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) i = (0 : ι → F) i
      have htot : zeros.card + hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) 0 =
          Fintype.card ι := card_filter_eq_add_hammingDist _ _
      obtain ⟨i, hiZ, hiD'⟩ := Finset.not_subset.1 (show ¬ zeros ⊆ D' from fun hsub => by
        have := card_le_card hsub
        omega)
      have hw_ne : curveCoordPoly u i ≠ 0 := fun h0 => hiD' <| mem_filter.2 ⟨mem_univ i, fun j => by
        rw [← coeff_curveCoordPoly u i j, h0, coeff_zero]⟩
      exact mem_biUnion.2 ⟨i, mem_univ i, Multiset.mem_toFinset.2 <|
        (mem_roots hw_ne).2 (by simpa [IsRoot.def, eval_curveCoordPoly] using (mem_filter.1 hiZ).2)⟩
    have hcard_le : S.card ≤ d * Fintype.card ι :=
      (card_le_card hS_sub).trans <| (card_biUnion_le_card_mul _ _ _ fun i _ =>
        (Polynomial.card_roots_toFinset_le _).trans (natDegree_curveCoordPoly_le u i)).trans_eq
        (by simp [mul_comm])
    omega
  rcases Nat.eq_zero_or_pos e with rfl | he1
  · obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq (s := S) (n := d + 1) (by
      have := Nat.le_mul_of_pos_right d (by omega : 1 ≤ Fintype.card ι)
      omega)
    have hT_mem (z : F) (hz : z ∈ T) : (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) ∈ reedSolomon α k :=
      let ⟨c, hcRS, hdist⟩ := hclose z (hTS hz)
      hammingDist_eq_zero.1 (Nat.eq_zero_of_le_zero hdist) ▸ hcRS
    refine ⟨Finset.univ, by simp, u, fun j => ?_, fun _ _ _ => rfl⟩
    have hu_eq : u j = ∑ z ∈ T, (Lagrange.basis T id z).coeff (j : ℕ) •
        ∑ j' : Fin (d + 1), z ^ (j' : ℕ) • u j' := funext fun i => by
      let fi (z : F) : F := (∑ j' : Fin (d + 1), z ^ (j' : ℕ) • u j') i
      have hpq : curveCoordPoly u i = Lagrange.interpolate T id fi :=
        sub_eq_zero.1 <| eq_zero_of_degree_lt_of_eval_finset_eq_zero T
          ((degree_sub_le _ _).trans_lt <| max_lt (hT_card ▸ ofFn_degree_lt _)
            (Lagrange.degree_interpolate_lt _ Function.injective_id.injOn))
          fun z hz => by
            rw [eval_sub, eval_curveCoordPoly]
            exact sub_eq_zero.2
              (Lagrange.eval_interpolate_at_node fi Function.injective_id.injOn hz).symm
      have hcoeff := congrArg (fun p : F[X] => p.coeff (j : ℕ)) hpq
      simp only [coeff_curveCoordPoly, Lagrange.interpolate_apply, finsetSum_coeff,
        coeff_C_mul] at hcoeff
      simpa [Finset.sum_apply, Pi.smul_apply, mul_comm, fi] using hcoeff
    exact hu_eq ▸ Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (hT_mem z hz)
  · exact exists_correlatedAgreement_curve_unique_pos hα he hd he1 hk u S hS hclose

/-- **Correlated agreement on affine lines in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 4.1]).

Let `α : ι → F` be distinct evaluation points, `2 * e + k ≤ |ι|`, and `u₀, u₁ : ι → F`. If
strictly more than `|ι|` scalars `z ∈ S` satisfy that `u₀ + z • u₁` lies within Hamming distance
`e` of `reedSolomon α k`, then there exist a single shared coordinate subset `D' : Finset ι` with
`|ι| - e ≤ #D'` and codewords `v₀, v₁ ∈ reedSolomon α k` agreeing with `u₀, u₁` on `D'`. -/
theorem exists_correlatedAgreement_unique {α : ι → F} {e k : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u₀ u₁ : ι → F) (S : Finset F) (hS : Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v₀ ∈ reedSolomon α k, ∃ v₁ ∈ reedSolomon α k,
        ∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i := by
  obtain ⟨D', hD', v, hvRS, hagree⟩ := exists_correlatedAgreement_curve_unique (d := 1) hα he
    ![u₀, u₁] S (by simpa only [one_mul] using hS) fun z hz => by
      simpa only [show (∑ j : Fin 2, z ^ (j : ℕ) • ![u₀, u₁] j) = u₀ + z • u₁ by
        simp [Fin.sum_univ_two]] using hclose z hz
  exact ⟨D', hD', v 0, hvRS 0, v 1, hvRS 1, fun i hi => ⟨hagree i hi 0, hagree i hi 1⟩⟩

/-- **Proximity-gap dichotomy for parameterized curves in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 6.1]).

Over a finite field `F`, for any `d + 1` words `u : Fin (d + 1) → (ι → F)` and `2 * e + k ≤ |ι|`,
either every point on the curve `∑ j, z ^ j • u j` lies within Hamming distance `e` of
`reedSolomon α k`, or at most `d * |ι|` scalars `z : F` do. -/
theorem proximityGap_curve_unique [Fintype F] {α : ι → F} {e k d : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u : Fin (d + 1) → (ι → F))
    [DecidablePred fun z : F => ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e] :
    (∀ z : F, ∃ c ∈ reedSolomon α k,
        hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e) ∨
      (Finset.univ.filter fun z : F => ∃ c ∈ reedSolomon α k,
        hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e).card ≤
          d * Fintype.card ι := by
  refine or_iff_not_imp_right.2 fun hle => ?_
  obtain ⟨D', hD', v, hvRS, hagree⟩ := exists_correlatedAgreement_curve_unique hα he u _
    (not_le.1 hle) fun _ hz => (mem_filter.1 hz).2
  exact fun z => ⟨∑ j : Fin (d + 1), z ^ (j : ℕ) • v j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hvRS j),
    hammingDist_curve_le_of_eq_on hD' hagree z⟩

/-- **Proximity-gap dichotomy for affine lines in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.2]).

Over a finite field `F`, for any two words `u₀, u₁ : ι → F` and `2 * e + k ≤ |ι|`, either every
point `u₀ + z • u₁` on the affine line lies within Hamming distance `e` of `reedSolomon α k`, or
at most `|ι|` scalars `z : F` do. -/
theorem proximityGap_unique [Fintype F] {α : ι → F} {e k : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u₀ u₁ : ι → F)
    [DecidablePred fun z : F => ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e] :
    (∀ z : F, ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e) ∨
      (Finset.univ.filter fun z : F =>
        ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e).card ≤ Fintype.card ι := by
  refine or_iff_not_imp_right.2 fun hle => ?_
  obtain ⟨D', hD', v₀, hv₀, v₁, hv₁, hagree⟩ := exists_correlatedAgreement_unique hα he u₀ u₁ _
    (not_le.1 hle) fun _ hz => (mem_filter.1 hz).2
  exact fun z => ⟨v₀ + z • v₁, Submodule.add_mem _ hv₀ (Submodule.smul_mem _ z hv₁),
    hammingDist_add_smul_le_of_eq_on hD' hagree z⟩

/-! ### Unique maximal agreement set and unique codewords (Theorems 1.4–1.6) -/

omit [DecidableEq F] in
/-- **Generic uniqueness step in the unique-decoding regime:** given an existing
correlated-agreement witness `(D₀, v)` in the unique-decoding regime `2 * e + k ≤ |ι|`, upgrades it
to the unique maximal shared agreement set and unique codewords (used to prove the uniqueness
clauses of [BenSassonCarmonIshaiKoppartySaraf2020, Theorems 1.4, 1.5, and 1.6], accepted JACM 2023
manuscript pp. 5–6; Remark 4.1, p. 13).

Let `α : ι → F` be distinct evaluation points and `2 * e + k ≤ |ι|`. For any indexed family of
words `u : κ → (ι → F)` whose premise already supplies a shared agreement set `D₀` of size at least
`|ι| - e` with codewords `v : κ → (ι → F)` in `reedSolomon α k`, there exist a greatest (hence
unique maximal) shared agreement set `D' : Finset ι` of size at least `|ι| - e` and unique
codewords `v : κ → (ι → F)` in `reedSolomon α k`: every qualifying pair `(D'', w)` satisfies
`D'' ⊆ D'` and `w = v`. -/
theorem exists_uniqueMaximal_correlatedAgreement_of_exists
    {α : ι → F} {e k : ℕ} {κ : Type*}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    {u : κ → (ι → F)}
    (hex : ∃ D₀ : Finset ι, Fintype.card ι - e ≤ D₀.card ∧
      ∃ v : κ → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        ∀ i ∈ D₀, ∀ j, u j i = v j i) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v : κ → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        (∀ i ∈ D', ∀ j, u j i = v j i) ∧
        ∀ (D'' : Finset ι) (w : κ → (ι → F)),
          Fintype.card ι - e ≤ D''.card → (∀ j, w j ∈ reedSolomon α k) →
          (∀ i ∈ D'', ∀ j, u j i = w j i) →
          D'' ⊆ D' ∧ w = v := by
  classical
  obtain ⟨D₀, hD₀, v, hvRS, hagree₀⟩ := hex
  let D' : Finset ι := Finset.univ.filter fun i => ∀ j, u j i = v j i
  have hD'_card := hD₀.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ i, hagree₀ i hi⟩)
  refine ⟨D', hD'_card, v, hvRS, fun i hi => (mem_filter.1 hi).2, fun D'' w hD'' hwRS hag'' => ?_⟩
  have hw_eq : w = v := funext fun j =>
    eq_of_hammingDist_le_reedSolomon hα he (hwRS j) (hvRS j)
      ((Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn (s := D'') fun i hi =>
        hag'' i hi j).trans (by omega))
      ((Cslib.ForMathlib.hammingDist_le_card_sub_of_eqOn (s := D₀) fun i hi =>
        hagree₀ i hi j).trans (by omega))
  exact ⟨fun i hi => mem_filter.2 ⟨mem_univ i, fun j => hw_eq ▸ hag'' i hi j⟩, hw_eq⟩

/-- **Unique maximal correlated agreement on parameterized curves in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.5 & Theorem 6.1], accepted JACM 2023 manuscript
pp. 6 and 28).

Extends `Cslib.Code.exists_correlatedAgreement_curve_unique` with the unique-decoding uniqueness
clause: the maximal shared agreement set `D'` of size at least `|ι| - e` and the codewords
`v : Fin (d + 1) → (ι → F)` are uniquely determined, with every qualifying `(D'', w)` satisfying
`D'' ⊆ D'` and `w = v`. -/
theorem exists_uniqueMaximal_correlatedAgreement_curve_unique {α : ι → F} {e k d : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u : Fin (d + 1) → (ι → F)) (S : Finset F) (hS : d * Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k,
      hammingDist (∑ j : Fin (d + 1), z ^ (j : ℕ) • u j) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v : Fin (d + 1) → (ι → F), (∀ j, v j ∈ reedSolomon α k) ∧
        (∀ i ∈ D', ∀ j, u j i = v j i) ∧
        ∀ (D'' : Finset ι) (w : Fin (d + 1) → (ι → F)),
          Fintype.card ι - e ≤ D''.card → (∀ j, w j ∈ reedSolomon α k) →
          (∀ i ∈ D'', ∀ j, u j i = w j i) →
          D'' ⊆ D' ∧ w = v :=
  exists_uniqueMaximal_correlatedAgreement_of_exists hα he
    (exists_correlatedAgreement_curve_unique hα he u S hS hclose)

/-- **Unique maximal correlated agreement on affine lines in the unique-decoding regime**
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 1.4, Theorem 4.1 & Remark 4.1], accepted JACM 2023
manuscript pp. 5 and 13).

Extends `Cslib.Code.exists_correlatedAgreement_unique` with the unique-decoding uniqueness clause:
the maximal shared agreement set `D'` of size at least `|ι| - e` and the codewords `v₀, v₁` are
uniquely determined, with every qualifying `(D'', w₀, w₁)` satisfying `D'' ⊆ D'`, `w₀ = v₀`, and
`w₁ = v₁`. -/
theorem exists_uniqueMaximal_correlatedAgreement_unique {α : ι → F} {e k : ℕ}
    (hα : Function.Injective α) (he : 2 * e + k ≤ Fintype.card ι)
    (u₀ u₁ : ι → F) (S : Finset F) (hS : Fintype.card ι < S.card)
    (hclose : ∀ z ∈ S, ∃ c ∈ reedSolomon α k, hammingDist (u₀ + z • u₁) c ≤ e) :
    ∃ D' : Finset ι, Fintype.card ι - e ≤ D'.card ∧
      ∃ v₀ ∈ reedSolomon α k, ∃ v₁ ∈ reedSolomon α k,
        (∀ i ∈ D', u₀ i = v₀ i ∧ u₁ i = v₁ i) ∧
        ∀ (D'' : Finset ι) (w₀ w₁ : ι → F),
          Fintype.card ι - e ≤ D''.card →
          w₀ ∈ reedSolomon α k → w₁ ∈ reedSolomon α k →
          (∀ i ∈ D'', u₀ i = w₀ i ∧ u₁ i = w₁ i) →
          D'' ⊆ D' ∧ w₀ = v₀ ∧ w₁ = v₁ := by
  obtain ⟨D', hD', v, hvRS, hagree, hmax⟩ := exists_uniqueMaximal_correlatedAgreement_curve_unique
    (d := 1) hα he ![u₀, u₁] S (by simpa only [one_mul] using hS) fun z hz => by
      simpa only [show (∑ j : Fin 2, z ^ (j : ℕ) • ![u₀, u₁] j) = u₀ + z • u₁ by
        simp [Fin.sum_univ_two]] using hclose z hz
  refine ⟨D', hD', v 0, hvRS 0, v 1, hvRS 1, fun i hi => ⟨hagree i hi 0, hagree i hi 1⟩,
    fun D'' w₀ w₁ hD'' hw₀ hw₁ hag => ?_⟩
  obtain ⟨hsub, hweq⟩ := hmax D'' ![w₀, w₁] hD'' (Fin.forall_fin_two.2 ⟨hw₀, hw₁⟩) fun i hi =>
    Fin.forall_fin_two.2 (hag i hi)
  exact ⟨hsub, congrFun hweq 0, congrFun hweq 1⟩

end Cslib.Code
