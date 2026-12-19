/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
import CslibFrontier.Foundations.Algebra.Polynomial.RealStable
import CslibFrontier.Tactic.NatDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Real-Rootedness and Real-Stable Mixed Characteristic Polynomials

Convex real-rooted max-root principle and regularity-free real-rootedness of product-weighted
signed adjacency characteristic polynomials via determinantal real stability.

## Main results

* `Cslib.Ramanujan.exists_roots_le_of_convex_splits`: convex real-rooted max-root principle.
* `Cslib.Ramanujan.weighted_signedAdj_charpoly_roots_card`: regularity-free real-rootedness of
  product-weighted signed adjacency characteristic polynomials.

## References

* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

namespace Cslib.Ramanujan

open Matrix Polynomial Finset
open scoped BigOperators

section ConvexRealRooted

open Cslib.InterlacingFamilies

/-- **Convex real-rooted max-root principle**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
if `p₀, p₁ ∈ ℝ[X]` are monic of the same degree `n` and every convex combination
`C (1 - t) * p₀ + C t * p₁` (`t ∈ [0, 1]`) splits over `ℝ` (`roots.card = n`), then for any
`t₀ ∈ [0, 1]` and upper bound `B`, if every root of `(1 - t₀) • p₀ + t₀ • p₁` is `≤ B`, then
either every root of `p₀` is `≤ B` or every root of `p₁` is `≤ B`. -/
public theorem exists_roots_le_of_convex_splits {n : ℕ} {p₀ p₁ : Polynomial ℝ} {B : ℝ}
    (hm₀ : p₀.Monic) (hm₁ : p₁.Monic)
    (hd₀ : p₀.natDegree = n) (hd₁ : p₁.natDegree = n)
    (hsplit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).roots.card = n)
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀1 : t₀ ≤ 1)
    (hB : ∀ r ∈ (Polynomial.C (1 - t₀) * p₀ + Polynomial.C t₀ * p₁).roots, r ≤ B) :
    (∀ r ∈ p₀.roots, r ≤ B) ∨ (∀ r ∈ p₁.roots, r ≤ B) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl fun r hr =>
      absurd (Multiset.card_eq_zero.mp (by simpa using hsplit 0 le_rfl zero_le_one) ▸ hr)
        (Multiset.notMem_zero r)
  · let ps : Fin 2 → Polynomial ℝ := ![p₀, p₁]
    have hdeg : ∀ i, (ps i).natDegree = n := fun i => by fin_cases i <;> assumption
    have hcomb (t : ℝ) :
        (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).Monic ∧
        (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = n := by
      have hcn : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).coeff n = 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          ← hd₀, hm₀.coeff_natDegree, hd₀, ← hd₁, hm₁.coeff_natDegree]
        ring
      have hdeg_eq : (Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁).natDegree = n :=
        le_antisymm (by nat_degree)
          (Polynomial.le_natDegree_of_ne_zero (by rw [hcn]; exact one_ne_zero))
      exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcn], hdeg_eq⟩
    have hci : HasCommonInterlacer ps :=
      (hasCommonInterlacer_iff_convex_isRealRooted ps hdeg).2 fun α hα hsum => by
        have hs : 0 < α 0 + α 1 := by simpa [Fin.sum_univ_two] using hsum
        let t := α 1 / (α 0 + α 1)
        rw [show Polynomial.C (∑ i, α i)⁻¹ * ∑ i, Polynomial.C (α i) * ps i =
            Polynomial.C (1 - t) * p₀ + Polynomial.C t * p₁ by
          simp only [Fin.sum_univ_two, ps, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_add, ← mul_assoc, ← map_mul, ← div_eq_inv_mul]
          rw [show α 0 / (α 0 + α 1) = 1 - t by
            dsimp only [t]
            rw [eq_sub_iff_add_eq, ← add_div, div_self hs.ne']]]
        exact ⟨(hcomb t).1,
          (hsplit t (div_nonneg (hα 1) hs.le) ((div_le_one hs).2 (by linarith [hα 0]))).trans
            (hcomb t).2.symm⟩
    obtain ⟨⟨i, -, hi_le⟩, -⟩ :=
      exists_orderedRoot_le_and_ge_of_hasCommonInterlacer hci hdeg
        (α := ![1 - t₀, t₀]) (fun i => by fin_cases i <;> dsimp <;> linarith)
        (by simp [Fin.sum_univ_two]) (k := n - 1) (by omega)
    rw [show ∑ j : Fin 2, Polynomial.C ((![1 - t₀, t₀] : Fin 2 → ℝ) j) * ps j =
        Polynomial.C (1 - t₀) * p₀ + Polynomial.C t₀ * p₁ by simp [Fin.sum_univ_two, ps]] at hi_le
    have hmax_le_B : orderedRoot (ps i) (n - 1) ≤ B :=
      hi_le.trans (hB _ (mem_roots_orderedRoot
        ⟨(hcomb t₀).1, (hsplit t₀ ht₀0 ht₀1).trans (hcomb t₀).2.symm⟩
        (by rw [(hcomb t₀).2]; omega)))
    have hreal_i : IsRealRooted (ps i) := by
      fin_cases i
      · exact ⟨hm₀, by simpa [ps, hd₀] using hsplit 0 le_rfl zero_le_one⟩
      · exact ⟨hm₁, by simpa [ps, hd₁] using hsplit 1 zero_le_one le_rfl⟩
    have hall : ∀ r ∈ (ps i).roots, r ≤ B := fun r hr =>
      (minRoot_le_and_le_maxRoot hr).2.trans <|
        (by simpa [hdeg i] using
          (mem_roots_minRoot_and_maxRoot hreal_i (by rw [hdeg i]; omega)).2.2.2 :
          maxRoot (ps i) = orderedRoot (ps i) (n - 1)) ▸ hmax_le_B
    fin_cases i
    · exact Or.inl hall
    · exact Or.inr hall

end ConvexRealRooted

section RealStability

/-- A real rank-1 outer product `u uᵀ` gives a nonnegative real quadratic form on `ℂ^V`. -/
private theorem rankOne_hermitian_form {V : Type*} [Fintype V] (u : V → ℝ) (v : V → ℂ) :
    let w : ℂ := ∑ a : V, (u a : ℂ) * v a
    star v ⬝ᵥ (Matrix.vecMulVec (fun a => (u a : ℂ)) (fun a => (u a : ℂ)) *ᵥ v) =
      (Complex.normSq w : ℂ) := by
  intro w
  rw [Matrix.vecMulVec_mulVec, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    ← mul_assoc, ← Finset.sum_mul, w, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Determinantal real stability of `w I - diag(d₀) + ∑_i c_i z_{k_i} u_i u_iᵀ` for arbitrary real
diagonal `d₀ : V → ℝ` and nonnegative weights `c_i ≥ 0`. -/
private theorem isRealStable_det_diag_sub_add_rankOne {V ι κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (d₀ : V → ℝ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (u : ι → V → ℝ)
    (k : ι → Option κ) :
    let M : Matrix V V (MvPolynomial (Option κ) ℝ) :=
      (MvPolynomial.X none : MvPolynomial (Option κ) ℝ) •
        (1 : Matrix V V (MvPolynomial (Option κ) ℝ)) -
      (Matrix.diagonal d₀).map MvPolynomial.C +
      ∑ i : ι, (MvPolynomial.C (c i) * MvPolynomial.X (k i) : MvPolynomial (Option κ) ℝ) •
        Matrix.vecMulVec (fun a => (MvPolynomial.C (u i a) : MvPolynomial (Option κ) ℝ))
          (fun a => (MvPolynomial.C (u i a) : MvPolynomial (Option κ) ℝ))
    Cslib.ForMathlib.MvPolynomial.IsRealStable M.det := by
  intro M
  refine Or.inr fun z hz hzero => ?_
  have hdet : (M.map (MvPolynomial.aeval z)).det = 0 := by
    change ((MvPolynomial.aeval z).toRingHom.mapMatrix M).det = 0
    rwa [← RingHom.map_det]
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMmap : M.map (MvPolynomial.aeval z) =
      z none • (1 : Matrix V V ℂ) - Matrix.diagonal (fun a => (d₀ a : ℂ)) +
      ∑ i : ι, ((c i : ℂ) * z (k i)) •
        Matrix.vecMulVec (fun a => (u i a : ℂ)) (fun a => (u i a : ℂ)) := Matrix.ext fun a b => by
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, map_add, map_sub, map_sum, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Complex.coe_algebraMap]
    congr 1
    congr 1 <;> (split_ifs <;> simp)
  have hqf : star v ⬝ᵥ ((M.map (MvPolynomial.aeval z)) *ᵥ v) =
      z none * ((∑ a : V, Complex.normSq (v a) : ℝ) : ℂ) -
      ((∑ a : V, d₀ a * Complex.normSq (v a) : ℝ) : ℂ) +
      ∑ i : ι, (c i : ℂ) * z (k i) * (Complex.normSq (∑ a : V, (u i a : ℂ) * v a) : ℂ) := by
    rw [hMmap, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
      dotProduct_sum, Complex.ofReal_sum, Complex.ofReal_sum]
    congr 1
    · congr 1
      · exact congrArg _ (Finset.sum_congr rfl fun _ _ => by
          simp [Complex.conj_mul', Complex.normSq_eq_norm_sq])
      · simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ => by
          rw [mul_left_comm, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
            Complex.ofReal_mul, Complex.ofReal_pow]
    · exact Finset.sum_congr rfl fun _ _ => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, rankOne_hermitian_form]
  have him_zero : (star v ⬝ᵥ ((M.map (MvPolynomial.aeval z)) *ᵥ v)).im = 0 := by
    rw [hv_ker, dotProduct_zero, Complex.zero_im]
  rw [hqf, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, Complex.ofReal_im, sub_zero, Complex.im_sum] at him_zero
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv_ne
  have hmain_pos : 0 < (z none).im * ∑ a : V, Complex.normSq (v a) :=
    mul_pos (hz none) (Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨a₀, Finset.mem_univ _, Complex.normSq_pos.mpr ha₀⟩)
  have htail_nn : 0 ≤ ∑ i : ι,
      ((c i : ℂ) * z (k i) * (Complex.normSq (∑ a : V, (u i a : ℂ) * v a) : ℂ)).im :=
    Finset.sum_nonneg fun i _ => by
      simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
        zero_mul, add_zero]
      exact mul_nonneg (mul_nonneg (hc i) (hz (k i)).le) (Complex.normSq_nonneg _)
  linarith

/-- Matrix formed by adding columns of `D` indexed by `S` onto `M`. -/
private def addCols {V R : Type*} [DecidableEq V] [AddZeroClass R] (M D : Matrix V V R)
    (S : Finset V) : Matrix V V R :=
  Matrix.of fun i j => M i j + if j ∈ S then D i j else 0

private lemma addCols_empty {V R : Type*} [DecidableEq V] [AddZeroClass R]
    (M D : Matrix V V R) : addCols M D ∅ = M :=
  Matrix.ext fun _ _ => by simp [addCols]

private lemma addCols_univ {V R : Type*} [Fintype V] [DecidableEq V] [AddZeroClass R]
    (M D : Matrix V V R) : addCols M D Finset.univ = M + D :=
  Matrix.ext fun _ _ => by simp [addCols]

private lemma addCols_insert {V R : Type*} [DecidableEq V] [AddZeroClass R]
    (M D : Matrix V V R) {j₀ : V} {S : Finset V} :
    addCols M D (insert j₀ S) =
      (addCols M D S).updateCol j₀ ((fun i => M i j₀) + fun i => D i j₀) :=
  Matrix.ext fun _ j => by by_cases hj : j = j₀ <;> simp [addCols, hj]

private lemma addCols_updateCol_self {V R : Type*} [DecidableEq V] [AddZeroClass R]
    (M D : Matrix V V R) {j₀ : V} {S : Finset V} (hj₀ : j₀ ∉ S) :
    (addCols M D S).updateCol j₀ (fun i => M i j₀) = addCols M D S :=
  Matrix.ext fun _ j => by by_cases hj : j = j₀ <;> simp [addCols, hj, hj₀]

/-- Zeroth and first coefficients of `det(M + X • D|_S)` via column multilinearity. -/
private lemma det_add_cols_coeff {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M D : Matrix V V R) (S : Finset V) :
    let A := addCols (M.map Polynomial.C) ((Polynomial.X : Polynomial R) • D.map Polynomial.C) S
    A.det.coeff 0 = M.det ∧ A.det.coeff 1 = ∑ j ∈ S, (M.updateCol j (fun i => D i j)).det := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    dsimp only
    rw [addCols_empty]
    change ((Polynomial.C.mapMatrix M).det).coeff 0 = M.det ∧
      ((Polynomial.C.mapMatrix M).det).coeff 1 = 0
    rw [← RingHom.map_det (Polynomial.C (R := R)) M]
    simp
  | @insert j₀ S hj₀ ih =>
    dsimp only at ih ⊢
    set AS := addCols (M.map Polynomial.C) ((Polynomial.X : Polynomial R) • D.map Polynomial.C) S
    have hdet_eq : (addCols (M.map Polynomial.C)
          ((Polynomial.X : Polynomial R) • D.map Polynomial.C) (insert j₀ S)).det =
        AS.det + Polynomial.X * (AS.updateCol j₀ (fun i => Polynomial.C (D i j₀))).det := by
      rw [addCols_insert, Matrix.det_updateCol_add,
        show (fun i => ((Polynomial.X : Polynomial R) • D.map Polynomial.C) i j₀) =
          (Polynomial.X : Polynomial R) • fun i => Polynomial.C (D i j₀) by rfl,
        Matrix.det_updateCol_smul, addCols_updateCol_self _ _ hj₀]
    have heval0 : (AS.updateCol j₀ (fun i => Polynomial.C (D i j₀))).det.coeff 0 =
        (M.updateCol j₀ (fun i => D i j₀)).det := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      change Polynomial.evalRingHom 0 _ = _
      rw [RingHom.map_det]
      congr 1
      exact Matrix.ext fun _ j => by
        by_cases hj : j = j₀
        · subst hj
          simp
        · by_cases hS : j ∈ S <;> simp [AS, addCols, Matrix.updateCol_ne hj, hS]
    rw [hdet_eq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_X_mul, add_zero, Finset.sum_insert hj₀, ih.1, ih.2, heval0, add_comm]
    exact ⟨rfl, rfl⟩

/-- Adding multiples of column `j₀` to other columns in `S` leaves the determinant unchanged. -/
private lemma det_add_rankOne_cols_updateCol {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (a b : V → R) {j₀ : V} {S : Finset V} (hj₀ : j₀ ∉ S) :
    ((addCols M (Matrix.vecMulVec a b) S).updateCol j₀ a).det = (M.updateCol j₀ a).det := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [addCols_empty]
  | @insert j₁ S hj₁ ih =>
    have hj10 : j₁ ≠ j₀ := fun h => hj₀ (h ▸ Finset.mem_insert_self _ _)
    have hcol : (fun i => Matrix.vecMulVec a b i j₁) = b j₁ • a :=
      funext fun _ => by simp [Matrix.vecMulVec_apply, mul_comm]
    have hzero : (((addCols M (Matrix.vecMulVec a b) S).updateCol j₀ a).updateCol j₁ a).det = 0 :=
      Matrix.det_zero_of_column_eq hj10 fun _ => by simp [Matrix.updateCol_ne hj10.symm]
    rw [addCols_insert, hcol, Matrix.updateCol_comm _ hj10, Matrix.det_updateCol_add,
      Matrix.det_updateCol_smul, ← Matrix.updateCol_comm _ hj10, addCols_updateCol_self _ _ hj₁,
      hzero, mul_zero, add_zero]
    exact ih fun h => hj₀ (Finset.mem_insert_of_mem h)

/-- Column-by-column rank-1 determinant expansion (`M + a bᵀ` restricted to columns `S`). -/
private lemma det_add_rankOne_cols {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (M : Matrix V V R) (a b : V → R) (S : Finset V) :
    (addCols M (Matrix.vecMulVec a b) S).det = M.det + ∑ j ∈ S, b j * (M.updateCol j a).det := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [addCols_empty]
  | @insert j₀ S hj₀ ih =>
    rw [addCols_insert,
      show (fun i => Matrix.vecMulVec a b i j₀) = b j₀ • a from
        funext fun _ => by simp [Matrix.vecMulVec_apply, mul_comm],
      Matrix.det_updateCol_add, Matrix.det_updateCol_smul, addCols_updateCol_self _ _ hj₀, ih,
      det_add_rankOne_cols_updateCol M a b hj₀, Finset.sum_insert hj₀]
    ring

/-- Key rank-1 mixed-characteristic step: for any two rank-1 matrices `B₁ = a₁ b₁ᵀ` and
`B₂ = a₂ b₂ᵀ` and `t : R`, the `0`-th plus `1`-st coefficients of
`det(M + X • ((1 - t) • B₁ + t • B₂))` equal `(1 - t) * (M + B₁).det + t * (M + B₂).det`. -/
private theorem coeff0_add_coeff1_det_convex_rankOne {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (M : Matrix V V R) (a₁ b₁ a₂ b₂ : V → R) (t : R) :
    let B₁ := Matrix.vecMulVec a₁ b₁
    let B₂ := Matrix.vecMulVec a₂ b₂
    let P := (M.map Polynomial.C +
      (Polynomial.X : Polynomial R) • (((1 - t) • B₁ + t • B₂).map Polynomial.C)).det
    P.coeff 0 + P.coeff 1 = (1 - t) * (M + B₁).det + t * (M + B₂).det := by
  intro B₁ B₂ P
  let D : Matrix V V R := (1 - t) • B₁ + t • B₂
  have hcoeff := det_add_cols_coeff M D Finset.univ
  have hlin : ∑ j : V, (M.updateCol j (fun i => D i j)).det =
      (1 - t) * (∑ j : V, b₁ j * (M.updateCol j a₁).det) +
      t * (∑ j : V, b₂ j * (M.updateCol j a₂).det) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcol : (fun i => D i j) = ((1 - t) * b₁ j) • a₁ + (t * b₂ j) • a₂ := funext fun _ => by
      simp only [D, B₁, B₂, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]
    ring
  rw [show P = (addCols (M.map Polynomial.C)
        ((Polynomial.X : Polynomial R) • D.map Polynomial.C) Finset.univ).det by
      rw [addCols_univ],
    hcoeff.1, hcoeff.2, hlin, ← addCols_univ M B₁, ← addCols_univ M B₂,
    det_add_rankOne_cols M a₁ b₁, det_add_rankOne_cols M a₂ b₂]
  ring

/-- Rank-1 edge vector associated to an edge `e ∈ G.edgeFinset` and sign `b : Bool`
(`false ↦ e_u - e_v`, `true ↦ e_u + e_v`). -/
private noncomputable def edgeVec {V : Type*} [DecidableEq V] (e : Sym2 V) (b : Bool) :
    V → ℝ :=
  Pi.single e.out.fst 1 + (if b then (1 : ℝ) else -1) • Pi.single e.out.snd 1

/-- Rank-1 edge matrix `(edgeVec e b)(edgeVec e b)ᵀ`. -/
private noncomputable def edgeMat {V : Type*} [DecidableEq V] (e : Sym2 V) (b : Bool) :
    Matrix V V ℝ :=
  Matrix.vecMulVec (edgeVec e b) (edgeVec e b)

/-- Regularity-free edge-Laplacian identity: summing the signed rank-1 edge matrices of any simple
graph `G` yields `diag(deg G) - signedAdjMatrix G s`. -/
private theorem sum_edgeMat_eq_degDiag_sub_signedAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) :
    ∑ e : {e : Sym2 V // e ∈ G.edgeFinset}, edgeMat e.val (s e.val) =
      Matrix.diagonal (fun v => (G.degree v : ℝ)) - signedAdjMatrix G s := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    signedAdjMatrix, Matrix.of_apply, edgeMat, Matrix.vecMulVec_apply]
  have hout (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
      s(e.val.out.fst, e.val.out.snd) = e.val ∧ e.val.out.fst ≠ e.val.out.snd := by
    have hmk : s(e.val.out.fst, e.val.out.snd) = e.val := Quot.out_eq e.val
    have hmem := G.mem_edgeFinset.mp e.property
    rw [← hmk] at hmem
    exact ⟨hmk, G.ne_of_adj hmem⟩
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, G.loopless.irrefl, sub_zero]
    have hterm (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
        edgeVec e.val (s e.val) x * edgeVec e.val (s e.val) x =
          if x ∈ e.val then (1 : ℝ) else 0 := by
      obtain ⟨hmk, hne⟩ := hout e
      have hmem : x ∈ e.val ↔ x = e.val.out.fst ∨ x = e.val.out.snd := by
        conv_lhs => rw [← hmk]
        exact Sym2.mem_iff
      simp only [edgeVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hmem]
      by_cases hx1 : x = e.val.out.fst <;> by_cases hx2 : x = e.val.out.snd <;>
        cases s e.val <;> simp_all
    simp_rw [hterm]
    rw [Finset.sum_coe_sort G.edgeFinset (fun e => if x ∈ e then (1 : ℝ) else 0), Finset.sum_boole,
      show G.edgeFinset.filter (fun e => x ∈ e) = G.incidenceFinset x from Finset.ext fun _ => by
        simp only [Finset.mem_filter, SimpleGraph.mem_incidenceFinset, G.mem_edgeFinset]
        exact Iff.rfl,
      G.card_incidenceFinset_eq_degree x]
  · simp only [hxy, ↓reduceIte, zero_sub]
    have hterm (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
        edgeVec e.val (s e.val) x * edgeVec e.val (s e.val) y =
          if e.val = s(x, y) then -(if s s(x, y) then (-1 : ℝ) else 1) else 0 := by
      obtain ⟨hmk, hne⟩ := hout e
      have heq_iff : e.val = s(x, y) ↔
          (x = e.val.out.fst ∧ y = e.val.out.snd) ∨ (x = e.val.out.snd ∧ y = e.val.out.fst) := by
        conv_lhs => rw [← hmk, eq_comm]
        exact Sym2.eq_iff
      simp only [edgeVec, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, heq_iff]
      by_cases hx1 : x = e.val.out.fst
      · subst hx1
        by_cases hy2 : y = e.val.out.snd
        · subst hy2
          rw [hmk]
          cases s e.val <;> simp [hne, Ne.symm hne]
        · simp [hne, hy2, Ne.symm hxy]
      · by_cases hx2 : x = e.val.out.snd
        · subst hx2
          by_cases hy1 : y = e.val.out.fst
          · subst hy1
            rw [← Sym2.eq_swap, hmk]
            cases s e.val <;> simp [hne, Ne.symm hne]
          · simp [Ne.symm hne, hy1, Ne.symm hxy]
        · simp [hx1, hx2]
    simp_rw [hterm]
    rw [Finset.sum_coe_sort G.edgeFinset
      (fun e => if e = s(x, y) then -(if s s(x, y) then (-1 : ℝ) else 1) else 0),
      Finset.sum_ite_eq' G.edgeFinset s(x, y)]
    by_cases hadj : G.Adj x y <;> simp [G.mem_edgeFinset, hadj]

/-- Convex combination of the two rank-one edge matrices for a single edge. -/
private noncomputable def mixedCmat {V E : Type*} [DecidableEq V]
    (edge : E → Sym2 V) (t : E → ℝ) (e : E) : Matrix V V ℝ :=
  (1 - t e) • edgeMat (edge e) false + t e • edgeMat (edge e) true

/-- Partially-evaluated matrix after resolving edges in `S` according to sign set `T ⊆ S`. -/
private noncomputable def mixedPartialMat {V E : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
    (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ) (S T : Finset E) :
    Matrix V V (MvPolynomial (Option E) ℝ) :=
  (MvPolynomial.X none : MvPolynomial (Option E) ℝ) • 1 - (Matrix.diagonal d₀).map MvPolynomial.C +
    (∑ e ∈ S, (edgeMat (edge e) (decide (e ∈ T))).map MvPolynomial.C) +
    (∑ e ∈ Sᶜ, (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
      (mixedCmat edge t e).map MvPolynomial.C)

/-- Single differential operator `P ↦ P + ∂/∂X_{some e} P`. -/
private noncomputable def mixedStepOp {E : Type*} (e : E)
    (P : MvPolynomial (Option E) ℝ) : MvPolynomial (Option E) ℝ :=
  P + MvPolynomial.pderiv (some e) P

/-- Iterated application of `1 + ∂/∂X_{some e}` over a list of edges `l`. -/
private noncomputable def mixedPiter {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ) :
    List E → MvPolynomial (Option E) ℝ
  | [] => (mixedPartialMat d₀ edge t ∅ ∅).det
  | e :: l => mixedStepOp e (mixedPiter d₀ edge t l)

/-- Algebra endomorphism zeroing all edge variables in `S`. -/
private noncomputable def mixedZeroPre {E : Type*} [DecidableEq E] (S : Finset E) :
    MvPolynomial (Option E) ℝ →ₐ[ℝ] MvPolynomial (Option E) ℝ :=
  MvPolynomial.aeval fun
    | none => MvPolynomial.X none
    | some e => if e ∈ S then 0 else MvPolynomial.X (some e)

private lemma mixedPiter_isRealStable {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ)
    (ht0 : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (l : List E) :
    Cslib.ForMathlib.MvPolynomial.IsRealStable (mixedPiter d₀ edge t l) := by
  induction l with
  | nil =>
    let idx_c : E × Bool → ℝ := fun p => if p.2 then t p.1 else 1 - t p.1
    let idx_u : E × Bool → V → ℝ := fun p => edgeVec (edge p.1) p.2
    have hM₀_eq : mixedPartialMat d₀ edge t ∅ ∅ =
        (MvPolynomial.X none : MvPolynomial (Option E) ℝ) •
            (1 : Matrix V V (MvPolynomial (Option E) ℝ)) -
          (Matrix.diagonal d₀).map MvPolynomial.C +
        ∑ p : E × Bool, (MvPolynomial.C (idx_c p) * MvPolynomial.X (some p.1) :
            MvPolynomial (Option E) ℝ) •
          Matrix.vecMulVec (fun a => (MvPolynomial.C (idx_u p a) : MvPolynomial (Option E) ℝ))
            (fun a => (MvPolynomial.C (idx_u p a) : MvPolynomial (Option E) ℝ)) :=
      Matrix.ext fun _ _ => by
        simp only [mixedPartialMat, mixedCmat, edgeMat, Finset.sum_empty, add_zero,
          Finset.compl_empty, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.map_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          Fintype.sum_prod_type, Fintype.sum_bool, idx_c, idx_u, map_add, map_mul]
        congr 1
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [ite_true, Bool.false_eq_true, ite_false, map_sub, map_one]
        ring
    change Cslib.ForMathlib.MvPolynomial.IsRealStable (mixedPartialMat d₀ edge t ∅ ∅).det
    rw [hM₀_eq]
    exact isRealStable_det_diag_sub_add_rankOne d₀ idx_c
      (fun ⟨e, b⟩ => match b with | false => sub_nonneg.mpr (ht1 e) | true => ht0 e)
      idx_u (some ·.1)
  | cons e l ih =>
    simpa [mixedPiter, mixedStepOp] using
      Cslib.RealStable.isRealStable_add_mul_pderiv ih (some e) 1

/-- Partial differentiation with respect to an auxiliary variable `some e` commutes with taking the
`r`-th polynomial coefficient in the main variable `none` under `MvPolynomial.optionEquivLeft`. -/
private theorem optionEquivLeft_pderiv_coeff {E : Type*} (e : E)
    (P : MvPolynomial (Option E) ℝ) (r : ℕ) :
    ((MvPolynomial.optionEquivLeft ℝ E) (MvPolynomial.pderiv (some e) P)).coeff r =
      MvPolynomial.pderiv e (((MvPolynomial.optionEquivLeft ℝ E) P).coeff r) := by
  classical
  let toPoly := MvPolynomial.optionEquivLeft ℝ E
  change (toPoly (MvPolynomial.pderiv (some e) P)).coeff r =
    MvPolynomial.pderiv e ((toPoly P).coeff r)
  induction P using MvPolynomial.induction_on generalizing r with
  | C a =>
    simp only [MvPolynomial.pderiv_C, map_zero, Polynomial.coeff_zero, toPoly,
      MvPolynomial.optionEquivLeft_C, Polynomial.coeff_C]
    split_ifs <;> simp
  | add _ _ ihp ihq => simp only [map_add, Polynomial.coeff_add, ihp r, ihq r]
  | mul_X p j ihp =>
    cases j with
    | none =>
      cases r with
      | zero =>
        simp [toPoly, Derivation.leibniz,
          MvPolynomial.pderiv_X_of_ne (Option.some_ne_none e).symm]
      | succ r' =>
        simp [toPoly, Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none e).symm,
          ihp r', mul_comm]
    | some e' =>
      by_cases hee' : e = e'
      · subst hee'
        simp [toPoly, Derivation.leibniz, ihp r]
      · simp [toPoly, Derivation.leibniz, ihp r, MvPolynomial.pderiv_X_of_ne (Ne.symm hee'),
          MvPolynomial.pderiv_X_of_ne (fun h => hee' (Option.some.inj h).symm)]

private lemma mixedPiter_monic_deg {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ) (l : List E) :
    ((MvPolynomial.optionEquivLeft ℝ E) (mixedPiter d₀ edge t l)).Monic ∧
      ((MvPolynomial.optionEquivLeft ℝ E) (mixedPiter d₀ edge t l)).natDegree =
        Fintype.card V := by
  let toPoly := MvPolynomial.optionEquivLeft ℝ E
  change (toPoly (mixedPiter d₀ edge t l)).Monic ∧
    (toPoly (mixedPiter d₀ edge t l)).natDegree = Fintype.card V
  induction l with
  | nil =>
    let A : Matrix V V (MvPolynomial E ℝ) :=
      (Matrix.diagonal d₀).map MvPolynomial.C -
        ∑ e : E, (MvPolynomial.X e : MvPolynomial E ℝ) • (mixedCmat edge t e).map MvPolynomial.C
    have htoP₀ : toPoly (mixedPartialMat d₀ edge t ∅ ∅).det = A.charpoly := by
      rw [Matrix.charpoly, Matrix.charmatrix]
      change toPoly.toRingHom (mixedPartialMat d₀ edge t ∅ ∅).det = _
      rw [RingHom.map_det toPoly.toRingHom]
      congr 1
      exact Matrix.ext fun _ _ => by
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mixedPartialMat, Finset.sum_empty,
          add_zero, Finset.compl_empty, A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.sum_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply,
          smul_eq_mul, map_add, map_sub, map_sum, map_mul, toPoly]
        split_ifs <;> simp [sub_eq_add_neg, add_assoc, add_comm]
    change (toPoly (mixedPartialMat d₀ edge t ∅ ∅).det).Monic ∧
      (toPoly (mixedPartialMat d₀ edge t ∅ ∅).det).natDegree = Fintype.card V
    rw [htoP₀]
    exact ⟨Matrix.charpoly_monic A, Matrix.charpoly_natDegree_eq_dim A⟩
  | cons e l ih =>
    obtain ⟨hmon, hdeg⟩ := ih
    have hstep (r : ℕ) : (toPoly (mixedStepOp e (mixedPiter d₀ edge t l))).coeff r =
        (toPoly (mixedPiter d₀ edge t l)).coeff r +
          MvPolynomial.pderiv e ((toPoly (mixedPiter d₀ edge t l)).coeff r) := by
      simp only [mixedStepOp, map_add, Polynomial.coeff_add]
      exact congrArg _ (optionEquivLeft_pderiv_coeff _ _ _)
    have hdeg_le : (toPoly (mixedStepOp e (mixedPiter d₀ edge t l))).natDegree ≤ Fintype.card V :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => by
        rw [hstep, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hr), map_zero, add_zero]
    have hcoeff_n :
        (toPoly (mixedStepOp e (mixedPiter d₀ edge t l))).coeff (Fintype.card V) = 1 := by
      rw [hstep, ← hdeg, hmon.coeff_natDegree, Derivation.map_one_eq_zero, add_zero]
    have hdeg' : (toPoly (mixedStepOp e (mixedPiter d₀ edge t l))).natDegree = Fintype.card V :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero))
    simp only [mixedPiter]
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg', hcoeff_n], hdeg'⟩

private lemma mixedZeroPre_step {E : Type*} [DecidableEq E] {S : Finset E} {ej : E} (hej : ej ∉ S)
    (P : MvPolynomial (Option E) ℝ) :
    mixedZeroPre (insert ej S) (mixedStepOp ej P) =
      mixedZeroPre {ej} (mixedStepOp ej (mixedZeroPre S P)) := by
  have hcomp : mixedZeroPre (insert ej S) = (mixedZeroPre {ej}).comp (mixedZeroPre S) :=
    MvPolynomial.algHom_ext fun v => by
      cases v with
      | none => simp [mixedZeroPre]
      | some e =>
        by_cases he : e = ej
        · subst he
          simp [mixedZeroPre, hej]
        · by_cases hS : e ∈ S <;> simp [mixedZeroPre, he, hS]
  have hcomm_pderiv (R : MvPolynomial (Option E) ℝ) :
      mixedZeroPre S (MvPolynomial.pderiv (some ej) R) =
        MvPolynomial.pderiv (some ej) (mixedZeroPre S R) := by
    induction R using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ ihp ihq => simp [ihp, ihq]
    | mul_X _ j ihp =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, ihp]
      cases j with
      | none => simp [mixedZeroPre, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none ej).symm]
      | some e =>
        by_cases he : e = ej
        · subst he
          simp [mixedZeroPre, hej]
        · have hne : some e ≠ some ej := fun h => he (Option.some.inj h)
          by_cases hS : e ∈ S <;> simp [mixedZeroPre, hS, MvPolynomial.pderiv_X_of_ne hne]
  simp only [mixedStepOp]
  rw [hcomp, AlgHom.comp_apply, map_add, hcomm_pderiv]

private lemma mixedZeroPre_det_step {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ)
    {S : Finset E} {ej : E} (hej : ej ∉ S) {T : Finset E} (hejT : ej ∉ T) :
    mixedZeroPre {ej} (mixedStepOp ej (mixedPartialMat d₀ edge t S T).det) =
      MvPolynomial.C (1 - t ej) * (mixedPartialMat d₀ edge t (insert ej S) T).det +
      MvPolynomial.C (t ej) * (mixedPartialMat d₀ edge t (insert ej S) (insert ej T)).det := by
  let Ms : Matrix V V (MvPolynomial (Option E) ℝ) :=
    (MvPolynomial.X none : MvPolynomial (Option E) ℝ) • 1 -
      (Matrix.diagonal d₀).map MvPolynomial.C +
    (∑ e ∈ S, (edgeMat (edge e) (decide (e ∈ T))).map MvPolynomial.C) +
    (∑ e ∈ (insert ej S)ᶜ, (MvPolynomial.X (some e) : MvPolynomial (Option E) ℝ) •
      (mixedCmat edge t e).map MvPolynomial.C)
  let liftj : MvPolynomial (Option E) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Option E) ℝ) :=
    MvPolynomial.aeval (Function.update (fun v => Polynomial.C (MvPolynomial.X v))
      (some ej) Polynomial.X)
  have hzero_X (v : Option E) :
      mixedZeroPre {ej} (MvPolynomial.X v) = if v = some ej then 0 else MvPolynomial.X v := by
    cases v <;> simp [mixedZeroPre]
  have hlift_coeff (P : MvPolynomial (Option E) ℝ) :
      (liftj P).coeff 0 = mixedZeroPre {ej} P ∧
      (liftj P).coeff 1 = mixedZeroPre {ej} (MvPolynomial.pderiv (some ej) P) := by
    induction P using MvPolynomial.induction_on with
    | C _ => simp [liftj, mixedZeroPre]
    | add _ _ ihp ihq => simp [ihp.1, ihq.1, ihp.2, ihq.2]
    | mul_X p v ihp =>
      by_cases hv : v = some ej
      · subst hv
        simp [liftj, hzero_X, ihp.1, Derivation.leibniz]
      · simp [liftj, hzero_X, hv, ihp.1, ihp.2, Derivation.leibniz,
          MvPolynomial.pderiv_X_of_ne hv, mul_comm]
  let u (b : Bool) (a : V) : MvPolynomial (Option E) ℝ := MvPolynomial.C (edgeVec (edge ej) b a)
  have hmat (b : Bool) : mixedPartialMat d₀ edge t (insert ej S) (if b then insert ej T else T) =
      Ms + Matrix.vecMulVec (u b) (u b) := by
    have hdec {e : E} (he : e ∈ S) :
        decide (e ∈ if b then insert ej T else T) = decide (e ∈ T) := by
      cases b <;> simp [show e ≠ ej from fun h => hej (h ▸ he)]
    dsimp only [mixedPartialMat, Ms]
    rw [Finset.sum_insert hej,
      show decide (ej ∈ if b then insert ej T else T) = b by cases b <;> simp [hejT],
      show (edgeMat (edge ej) b).map (MvPolynomial.C (σ := Option E)) =
        Matrix.vecMulVec (u b) (u b) from Matrix.ext fun _ _ => by
          simp [edgeMat, Matrix.vecMulVec_apply, u],
      Finset.sum_congr rfl fun e he => by rw [hdec he]]
    abel
  have hlift_det : liftj (mixedPartialMat d₀ edge t S T).det =
      (Ms.map Polynomial.C + (Polynomial.X : Polynomial (MvPolynomial (Option E) ℝ)) •
        ((mixedCmat edge t ej).map MvPolynomial.C).map Polynomial.C).det := by
    have hMs_split : mixedPartialMat d₀ edge t S T =
        Ms + (MvPolynomial.X (some ej) : MvPolynomial (Option E) ℝ) •
          (mixedCmat edge t ej).map MvPolynomial.C := by
      have hSc : Sᶜ = insert ej (insert ej S)ᶜ := Finset.ext fun e => by
        by_cases h : e = ej <;> simp [h, hej]
      simp only [mixedPartialMat, Ms, hSc, Finset.sum_insert (by simp : ej ∉ (insert ej S)ᶜ)]
      abel
    change liftj.toRingHom (mixedPartialMat d₀ edge t S T).det = _
    rw [RingHom.map_det liftj.toRingHom]
    congr 1
    change (mixedPartialMat d₀ edge t S T).map liftj = _
    rw [hMs_split, Matrix.map_add (hf := map_add liftj)]
    congr 1
    · refine Matrix.ext fun _ _ => ?_
      have halg (r : ℝ) : algebraMap ℝ (Polynomial (MvPolynomial (Option E) ℝ)) r =
          Polynomial.C (MvPolynomial.C r) := rfl
      simp only [Ms, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_sub, map_sum, map_mul,
        liftj, MvPolynomial.aeval_X, MvPolynomial.aeval_C, halg, apply_ite liftj,
        apply_ite Polynomial.C, map_one, map_zero,
        Function.update_of_ne (Option.some_ne_none ej).symm]
      congr 1
      exact Finset.sum_congr rfl fun e he => by
        simp [Function.update_of_ne (show some e ≠ some ej from fun h =>
          Finset.mem_compl.mp he (Option.some.inj h ▸ Finset.mem_insert_self ej S))]
    · exact Matrix.ext fun _ _ => by simp [liftj]
  have hCmat : (mixedCmat edge t ej).map (MvPolynomial.C (σ := Option E)) =
      ((1 - MvPolynomial.C (t ej)) : MvPolynomial (Option E) ℝ) •
        Matrix.vecMulVec (u false) (u false) +
      (MvPolynomial.C (t ej) : MvPolynomial (Option E) ℝ) •
        Matrix.vecMulVec (u true) (u true) :=
    Matrix.ext fun _ _ => by
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, mixedCmat, edgeMat,
        Matrix.vecMulVec_apply, smul_eq_mul, map_add, map_sub, map_one, map_mul, u]
  rw [mixedStepOp, map_add, ← (hlift_coeff _).1, ← (hlift_coeff _).2, hlift_det, hCmat,
    show mixedPartialMat d₀ edge t (insert ej S) T = Ms + Matrix.vecMulVec (u false) (u false) by
      simpa using hmat false,
    show mixedPartialMat d₀ edge t (insert ej S) (insert ej T) =
      Ms + Matrix.vecMulVec (u true) (u true) by simpa using hmat true]
  simpa only [map_sub, map_one] using
    coeff0_add_coeff1_det_convex_rankOne Ms (u false) (u false) (u true) (u true)
      (MvPolynomial.C (t ej))

private lemma mixedZeroPre_Piter_eq {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (d₀ : V → ℝ) (edge : E → Sym2 V) (t : E → ℝ)
    (l : List E) (hl : l.Nodup) :
    mixedZeroPre l.toFinset (mixedPiter d₀ edge t l) =
      ∑ T ∈ l.toFinset.powerset,
        MvPolynomial.C (∏ e ∈ l.toFinset, if e ∈ T then t e else 1 - t e) *
          (mixedPartialMat d₀ edge t l.toFinset T).det := by
  induction l with
  | nil =>
    have hid : mixedZeroPre (∅ : Finset E) = AlgHom.id ℝ _ :=
      MvPolynomial.algHom_ext fun v => by cases v <;> simp [mixedZeroPre]
    simp [mixedPiter, hid]
  | cons ej l ih =>
    obtain ⟨hej_list, hl'⟩ := List.nodup_cons.mp hl
    set S : Finset E := l.toFinset
    have hej : ej ∉ S := by simpa [S] using hej_list
    simp only [List.toFinset_cons, mixedPiter]
    rw [mixedZeroPre_step hej, ih hl', mixedStepOp, map_add, map_sum, map_sum, map_sum,
      ← Finset.sum_add_distrib]
    have hterm (c : ℝ) (P : MvPolynomial (Option E) ℝ) :
        mixedZeroPre {ej} (MvPolynomial.C c * P) +
          mixedZeroPre {ej} (MvPolynomial.pderiv (some ej) (MvPolynomial.C c * P)) =
          MvPolynomial.C c * mixedZeroPre {ej} (mixedStepOp ej P) := by
      simp only [mixedStepOp, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul,
        map_add, map_mul, map_zero, mixedZeroPre, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      ring
    simp_rw [hterm]
    rw [Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun T hT1 hT2 => by
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT2
      exact hej (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self ej T'))),
      Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq => by
        simpa [Finset.erase_insert (fun h => hej (Finset.mem_powerset.mp hT₁ h)),
          Finset.erase_insert (fun h => hej (Finset.mem_powerset.mp hT₂ h))]
          using congrArg (·.erase ej) heq),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hejT : ej ∉ T := fun h => hej (Finset.mem_powerset.mp hT h)
    have hprod_ins : ∏ e ∈ S, (if e ∈ insert ej T then t e else 1 - t e) =
        ∏ e ∈ S, (if e ∈ T then t e else 1 - t e) :=
      Finset.prod_congr rfl fun e he => by simp [show e ≠ ej from fun h => hej (h ▸ he)]
    rw [mixedZeroPre_det_step d₀ edge t hej hejT, mul_add, Finset.prod_insert hej,
      Finset.prod_insert hej, ite_eq_right hejT, ite_eq_left (Finset.mem_insert_self ej T),
      hprod_ins, map_mul, map_mul]
    ring

/-- **Weighted signed-adjacency characteristic polynomial splits over `ℝ`**
[Marcus, Spielman, and Srivastava][MarcusSpielmanSrivastava2015]:
for any finite simple graph `G` (without regularity assumptions) and any edge probability vector
`t : E → [0, 1]`, the product-weighted expectation of `(signedAdjMatrix G s).charpoly` over all
signings `s : E → Bool` is monic of degree `|V|` and splits completely over `ℝ`. -/
public theorem weighted_signedAdj_charpoly_roots_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : {e : Sym2 V // e ∈ G.edgeFinset} → ℝ) (ht0 : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) :
    let E := {e : Sym2 V // e ∈ G.edgeFinset}
    let extSign : (E → Bool) → Sym2 V → Bool := fun s e =>
      if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false
    let Q : Polynomial ℝ :=
      ∑ s : E → Bool,
        Polynomial.C (∏ e : E, if s e then t e else 1 - t e) *
          (signedAdjMatrix G (extSign s)).charpoly
    Q.Monic ∧ Q.natDegree = Fintype.card V ∧ Q.roots.card = Fintype.card V := by
  intro E extSign Q
  let edge : E → Sym2 V := Subtype.val
  let d₀ : V → ℝ := fun v => (G.degree v : ℝ)
  let l : List E := (Finset.univ : Finset E).toList
  have hl_fin : l.toFinset = Finset.univ := Finset.toList_toFinset _
  let Pfinal := mixedPiter d₀ edge t l
  let evFinal : MvPolynomial (Option E) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (Option.elim' Polynomial.X (fun _ : E => (0 : Polynomial ℝ)))
  have hq₀_mon_deg : (evFinal Pfinal).Monic ∧ (evFinal Pfinal).natDegree = Fintype.card V := by
    have hmap : evFinal Pfinal = ((MvPolynomial.optionEquivLeft ℝ E) Pfinal).map
        (MvPolynomial.aeval (R := ℝ) (0 : E → ℝ)).toRingHom := by
      change evFinal Pfinal =
        ((Polynomial.mapAlgHom (MvPolynomial.aeval (R := ℝ) (0 : E → ℝ))).comp
          (MvPolynomial.optionEquivLeft ℝ E).toAlgHom) Pfinal
      exact AlgHom.congr_fun
        (MvPolynomial.algHom_ext fun j => by cases j <;> simp [evFinal]) Pfinal
    obtain ⟨hmon, hdeg⟩ := mixedPiter_monic_deg d₀ edge t l
    rw [hmap]
    exact ⟨hmon.map _, by rw [hmon.natDegree_map, hdeg]⟩
  have hq₀_roots : (evFinal Pfinal).roots.card = Fintype.card V := by
    have hq₀_line : evFinal Pfinal = Cslib.RealStable.mvLine Pfinal none 0 := by
      simp only [evFinal, Cslib.RealStable.mvLine, MvPolynomial.aeval_def,
        MvPolynomial.coe_eval₂Hom, Polynomial.algebraMap_eq]
      exact congrArg (fun f => MvPolynomial.eval₂ Polynomial.C f Pfinal)
        (funext fun j => by cases j <;> simp)
    exact (Polynomial.splits_iff_card_roots.mp (hq₀_line ▸
      Cslib.RealStable.splits_of_upperHalf_ne_zero
        (Cslib.RealStable.mvLine_upperHalf_ne_zero
          (mixedPiter_isRealStable d₀ edge t ht0 ht1 l) none 0
          (hq₀_line ▸ hq₀_mon_deg.1.ne_zero)))).trans hq₀_mon_deg.2
  have hq₀_eq : evFinal Pfinal = Q := by
    have hzero_eval : evFinal Pfinal = evFinal (mixedZeroPre l.toFinset Pfinal) := by
      change evFinal Pfinal = (evFinal.comp (mixedZeroPre l.toFinset)) Pfinal
      exact AlgHom.congr_fun
        (MvPolynomial.algHom_ext fun j => by cases j <;> simp [evFinal, mixedZeroPre, hl_fin])
        Pfinal
    rw [hzero_eval, mixedZeroPre_Piter_eq d₀ edge t l (Finset.nodup_toList _), hl_fin, map_sum]
    refine Finset.sum_nbij' (fun T e => decide (e ∈ T)) (fun s => Finset.univ.filter (s · = true))
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun T _ => by ext e; simp) (fun s _ => by ext e; simp) fun T _ => ?_
    rw [map_mul]
    congr 1
    · simp only [evFinal, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
      exact congrArg Polynomial.C (Finset.prod_congr rfl fun e _ => by
        by_cases h : e ∈ T <;> simp [h])
    · change evFinal.toRingHom _ = _
      rw [RingHom.map_det evFinal.toRingHom, Matrix.charpoly, Matrix.charmatrix]
      congr 1
      have hsum_e : ∑ e : E, (edgeMat (edge e) (decide (e ∈ T))).map
            (MvPolynomial.C (σ := Option E)) =
          (Matrix.diagonal d₀ - signedAdjMatrix G (extSign (fun e => decide (e ∈ T)))).map
            MvPolynomial.C := by
        rw [← sum_edgeMat_eq_degDiag_sub_signedAdj G (extSign (fun e => decide (e ∈ T)))]
        exact Matrix.ext fun _ _ => by
          simp only [Matrix.sum_apply, Matrix.map_apply, map_sum]
          exact Finset.sum_congr rfl fun e _ => by
            simp only [edge, extSign, e.property, ↓reduceDIte, Subtype.eta]
      exact Matrix.ext fun a b => by
        change evFinal (mixedPartialMat d₀ edge t Finset.univ T a b) = _
        simp only [mixedPartialMat, Finset.compl_univ, Finset.sum_empty, hsum_e,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
          smul_eq_mul, map_add, map_sub, map_mul, evFinal, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Option.elim'_none]
        by_cases hab : a = b <;> simp [hab]
  rw [← hq₀_eq]
  exact ⟨hq₀_mon_deg.1, hq₀_mon_deg.2, hq₀_roots⟩

end RealStability

end Cslib.Ramanujan
