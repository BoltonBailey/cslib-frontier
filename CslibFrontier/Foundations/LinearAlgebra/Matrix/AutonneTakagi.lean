/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Matrix/Takagi.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Polar
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Autonne–Takagi factorization of complex symmetric matrices

A complex symmetric matrix `A : Matrix n n ℂ` (`A.IsSymm`, i.e., `Aᵀ = A`) admits a unitary
congruence diagonalization `A = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᵀ` with
`U ∈ Matrix.unitaryGroup n ℂ` and nonnegative real Takagi values `d : n → ℝ`
(`Cslib.ForMathlib.Matrix.IsSymm.exists_takagi`,
[Autonne1915; Takagi1924; Takagi1925; HornJohnson2013]).

## Main results

* `Cslib.ForMathlib.Matrix.IsSymm.exists_takagi`: every complex symmetric matrix factors as
  `U * diagonal d * Uᵀ` with `U ∈ unitaryGroup n ℂ` and `∀ i, 0 ≤ d i`.
* `Cslib.ForMathlib.Matrix.takagi_conjTranspose_mul_self`,
  `Cslib.ForMathlib.Matrix.takagi_mul_conjTranspose_self`,
  `Cslib.ForMathlib.Matrix.takagi_charpoly_conjTranspose_mul_self`,
  `Cslib.ForMathlib.Matrix.takagi_singularValues_eq`: `Aᴴ * A` and `A * Aᴴ` are unitarily
  diagonalized with diagonal `d ^ 2`, and the singular values of `A` agree as a multiset with `d`.
* `Cslib.ForMathlib.Matrix.takagi_re_trace_conjTranspose_mul_self`,
  `Cslib.ForMathlib.Matrix.takagi_sum_sq_eq_frobenius`,
  `Cslib.ForMathlib.Matrix.takagi_traceNorm_eq_sum`: the Frobenius norm squared and
  `re (Aᴴ * A).trace` equal `∑ i, d i ^ 2`, and `A.traceNorm` equals `∑ i, d i`.
* `Cslib.ForMathlib.Matrix.takagi_det`, `Cslib.ForMathlib.Matrix.takagi_norm_det`,
  `Cslib.ForMathlib.Matrix.norm_det_sq_le_frobenius`, `Cslib.ForMathlib.Matrix.takagi_rank`:
  `A.det = U.det ^ 2 * ∏ i, (d i : ℂ)`, `‖A.det‖ = ∏ i, d i`, the Hadamard–AM–GM Frobenius
  determinant bound for arbitrary `A : Matrix n n ℂ`, and
  `A.rank = (Finset.univ.filter fun i => 0 < d i).card`.
* `Cslib.ForMathlib.Matrix.takagi_dotProduct_mulVec_eq`,
  `Cslib.ForMathlib.Matrix.takagi_norm_dotProduct_mulVec_le`,
  `Cslib.ForMathlib.Matrix.takagi_norm_trace_le`,
  `Cslib.ForMathlib.Matrix.takagi_traceNorm_mul_conjTranspose_mul`,
  `Cslib.ForMathlib.Matrix.takagi_sum_cube_sq_le_frobenius`,
  `Cslib.ForMathlib.Matrix.traceNorm_mul_conjTranspose_mul_sq_le_frobenius`: canonical diagonal
  quadratic form reduction, quadratic-form and trace bounds, Schatten-3 trace-norm identity
  `(A * Aᴴ * A).traceNorm = ∑ i, d i ^ 3`, and Frobenius domination of the cubic Schatten-3 sum
  for Takagi vectors and arbitrary `A : Matrix m n ℂ`.

## References

* [L. Autonne, *Sur les matrices hypohermitiennes et sur les matrices unitaires*][Autonne1915]
* [T. Takagi, *On an Algebraic Problem Related to an Analytic Theorem of Carathéodory and Fejér
  and on an Allied Theorem of Landau*][Takagi1924]
* [T. Takagi, *Remarks on an Algebraic Problem*][Takagi1925]
* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][HornJohnson2013]
-/

open Finset
open scoped MatrixOrder ComplexOrder

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

section Helpers

private theorem map_star_mul_transpose_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    U.map star * Uᵀ = 1 := by
  have h : U.map star = star Uᵀ := by ext i j; rfl
  rw [h]
  exact (mem_unitaryGroup_iff').mp (transpose_mem_unitaryGroup_iff.mpr hU)

private theorem transpose_mul_map_star_of_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    Uᵀ * U.map star = 1 := by
  have h : U.map star = star Uᵀ := by ext i j; rfl
  rw [h]
  exact (mem_unitaryGroup_iff).mp (transpose_mem_unitaryGroup_iff.mpr hU)

private theorem unitaryGroup_norm_det {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) : ‖U.det‖ = 1 := by
  have h : star U.det * U.det = 1 := by
    have hU' : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hU', Matrix.det_one]
  have hsq : ‖U.det‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast (by rw [Complex.normSq_eq_conj_mul_self]; simpa [Complex.star_def] using h :
      ((Complex.normSq U.det : ℝ) : ℂ) = 1)
  nlinarith [norm_nonneg U.det]

private theorem re_trace_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem mul_diagonal_mul_assoc {n : Type*} [Fintype n] [DecidableEq n]
    {L M N R : Matrix n n ℂ} {d₁ d₂ : n → ℝ} (hMN : M * N = 1) :
    L * diagonal (fun i => (d₁ i : ℂ)) * M * N * diagonal (fun i => (d₂ i : ℂ)) * R =
      L * diagonal (fun i => ((d₁ i * d₂ i : ℝ) : ℂ)) * R := by
  rw [Matrix.mul_assoc (L * diagonal _), hMN, Matrix.mul_one, Matrix.mul_assoc L,
    diagonal_mul_diagonal]
  simp [Complex.ofReal_mul]

private theorem sum_cube_sq_le_sum_sq_cube {n : Type*} [Fintype n] (d : n → ℝ) :
    (∑ i, d i ^ 3) ^ 2 ≤ (∑ i, d i ^ 2) ^ 3 := by
  let S : ℝ := ∑ i, d i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hstep : |∑ i, d i ^ 3| ≤ Real.sqrt S * S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm (Real.sqrt S) S, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |d i| ≤ Real.sqrt S := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (d j)) (mem_univ i))
    calc
      |d i ^ 3| = |d i| * d i ^ 2 := by rw [abs_pow, pow_succ', sq_abs]
      _ ≤ Real.sqrt S * d i ^ 2 := mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
      _ = d i ^ 2 * Real.sqrt S := mul_comm _ _
  calc
    (∑ i, d i ^ 3) ^ 2 = |∑ i, d i ^ 3| ^ 2 := (sq_abs _).symm
    _ ≤ (Real.sqrt S * S) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hstep 2
    _ = S ^ 3 := by rw [mul_pow, Real.sq_sqrt hS]; ring

private theorem exists_takagi_vector {n : Type*} [Fintype n] [Nonempty n] (A : Matrix n n ℂ)
    (hA : A.IsSymm) :
    ∃ (u : n → ℂ) (d₀ : ℝ), 0 ≤ d₀ ∧ (∑ i, star (u i) * u i = 1) ∧ A *ᵥ star u = (d₀ : ℂ) • u := by
  classical
  let M : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    fromBlocks (A.map Complex.re) (A.map Complex.im) (A.map Complex.im) (-(A.map Complex.re))
  have hM : M.IsHermitian := by
    ext (i | i) (j | j) <;> simp [M, conjTranspose_apply, hA.apply]
  let i₀ : n ⊕ n := Sum.inl (Classical.arbitrary n)
  let μ : ℝ := hM.eigenvalues i₀
  let w : n ⊕ n → ℝ := ⇑(hM.eigenvectorBasis i₀)
  have hwNorm : ∑ a, w a * w a = 1 := by
    have h1 := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i₀ i₀
    simp only [↓reduceIte, PiLp.inner_apply, RCLike.inner_apply] at h1
    simpa [w, pow_two] using h1
  let u₀ : n → ℂ := fun i => ⟨w (Sum.inl i), w (Sum.inr i)⟩
  have hu₀ : ∑ i, star (u₀ i) * u₀ i = 1 := by
    simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, u₀, ← Complex.ofReal_sum,
      Finset.sum_add_distrib, ← Fintype.sum_sum_type (fun a => w a * w a), hwNorm,
      Complex.ofReal_one]
  have hAu₀ : A *ᵥ star u₀ = (μ : ℂ) • u₀ := by
    refine funext fun i => Complex.ext ?_ ?_
    · simpa [M, fromBlocks_mulVec, mulVec, dotProduct, u₀, Finset.sum_add_distrib,
        sub_eq_add_neg, neg_mul] using congrFun (hM.mulVec_eigenvectorBasis i₀) (Sum.inl i)
    · simpa [M, fromBlocks_mulVec, mulVec, dotProduct, u₀, Finset.sum_add_distrib,
        sub_eq_add_neg, mul_neg, add_comm] using
        congrFun (hM.mulVec_eigenvectorBasis i₀) (Sum.inr i)
  let c : ℂ := if 0 ≤ μ then 1 else Complex.I
  refine ⟨c • u₀, |μ|, abs_nonneg μ, ?_, ?_⟩
  · have hc : star c * c = 1 := by dsimp only [c]; split_ifs <;> simp
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hu₀
    rw [Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul, mul_mul_mul_comm,
      ← Complex.star_def, hc, one_mul]
  · have hc : star c * (μ : ℂ) = ((|μ| : ℝ) : ℂ) * c := by
      dsimp only [c]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h), neg_mul, mul_comm Complex.I]
    rw [show star (c • u₀) = star c • star u₀ from funext fun _ => star_mul' _ _,
      mulVec_smul, hAu₀, smul_smul, hc, ← smul_smul]

end Helpers

section MainTheorems

/-- **Autonne–Takagi factorization**: every complex symmetric matrix `A : Matrix n n ℂ`
(`Aᵀ = A`) factors as `U * diagonal (fun i => (d i : ℂ)) * Uᵀ` for some unitary matrix `U`
and nonnegative real vector `d` ([Autonne1915; Takagi1924; Takagi1925; HornJohnson2013]). -/
theorem IsSymm.exists_takagi {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsSymm) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ),
      U ∈ unitaryGroup n ℂ ∧ (∀ i, 0 ≤ d i) ∧ A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ := by
  suffices ∀ (k : ℕ) {n : Type _} [Fintype n] [DecidableEq n], Fintype.card n = k →
      ∀ {A : Matrix n n ℂ}, A.IsSymm → ∃ (U : Matrix n n ℂ) (d : n → ℝ),
        U ∈ unitaryGroup n ℂ ∧ (∀ i, 0 ≤ d i) ∧ A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ from
    this (Fintype.card n) rfl hA
  intro k
  induction k with
  | zero =>
    intro n _ _ hk A _
    exact ⟨1, 0, one_mem _, fun i => (Fintype.card_eq_zero_iff.mp hk).elim i,
      Matrix.ext fun i => (Fintype.card_eq_zero_iff.mp hk).elim i⟩
  | succ m ih =>
    intro n _ _ hk A hA
    have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u, d₀, hd₀, hu, hAu⟩ := exists_takagi_vector A hA
    let i₀ : n := Classical.arbitrary n
    obtain ⟨V, hV, hVcol⟩ := Matrix.exists_unitary_extension (Matrix.of fun i (_ : Unit) => u i)
      (by ext ⟨⟩ ⟨⟩; simpa [Matrix.mul_apply] using hu) (j := fun _ : Unit => i₀) (fun _ _ _ => rfl)
    let A' : Matrix n n ℂ := Vᴴ * A * V.map star
    have hA'symm : A'.IsSymm := by
      rw [IsSymm, transpose_mul, transpose_mul, hA.eq]
      exact (Matrix.mul_assoc _ _ _).symm
    have hV' : Vᴴ * V = 1 := (star_eq_conjTranspose V).symm ▸ (mem_unitaryGroup_iff').mp hV
    have hcol (i : n) : A' i i₀ = if i = i₀ then (d₀ : ℂ) else 0 := by
      have hAV j : (A * V.map star) j i₀ = (d₀ : ℂ) * V j i₀ := by
        simpa [Matrix.mul_apply, mulVec, dotProduct, hVcol _ ()] using congrFun hAu j
      rw [show A' = Vᴴ * (A * V.map star) from Matrix.mul_assoc _ _ _, Matrix.mul_apply]
      simp_rw [hAV, mul_left_comm _ (d₀ : ℂ), ← Finset.mul_sum, ← Matrix.mul_apply, hV',
        Matrix.one_apply, mul_ite, mul_one, mul_zero]
    let e := Equiv.sumCompl (· = i₀)
    have hcard : Fintype.card {x : n // x ≠ i₀} = m := by simp [hk]
    obtain ⟨U₁, d₁, hU₁, hd₁, hA₁eq⟩ := ih hcard (hA'symm.submatrix Subtype.val)
    let B := _root_.Matrix.fromBlocks (1 : Matrix {x : n // x = i₀} {x : n // x = i₀} ℂ) 0 0 U₁
    let W := B.submatrix e.symm e.symm
    let d' : n → ℝ := Sum.elim (fun _ => d₀) d₁ ∘ e.symm
    let dℂ := Sum.elim (fun _ : {x : n // x = i₀} => (d₀ : ℂ)) (fun j => (d₁ j : ℂ))
    refine ⟨V * W, d', (unitaryGroup n ℂ).mul_mem hV ?_,
      fun i => by cases h : e.symm i <;> simp [d', h, hd₀, hd₁], ?_⟩
    · rw [submatrix_equiv_mem_unitary, mem_unitaryGroup_iff, star_eq_conjTranspose,
        fromBlocks_conjTranspose, fromBlocks_multiply]
      simp [show U₁ * U₁ᴴ = 1 from (mem_unitaryGroup_iff).mp hU₁]
    · have hblk : A'.submatrix e e = B * diagonal dℂ * Bᵀ := by
        rw [← fromBlocks_diagonal, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
        simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← hA₁eq]
        ext (⟨_, rfl⟩ | i) (⟨_, rfl⟩ | j)
        · simp [e, hcol i₀]
        · simp [e, hA'symm.apply j.val i₀, hcol j.val, j.property]
        · simp [e, hcol i.val, i.property]
        · rfl
      have hsub := congrArg (fun M => M.submatrix e.symm e.symm) hblk
      simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, ← transpose_submatrix,
        ← submatrix_mul_equiv _ _ _ e.symm, submatrix_diagonal_equiv] at hsub
      have hAeq : V * A' * Vᵀ = A := by
        simp only [A', Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V Vᴴ,
          ((star_eq_conjTranspose V).symm ▸ (mem_unitaryGroup_iff).mp hV : V * Vᴴ = 1),
          Matrix.one_mul, map_star_mul_transpose_of_unitary hV, Matrix.mul_one]
      rw [← hAeq, hsub, show (fun i => (d' i : ℂ)) = dℂ ∘ e.symm from
          funext fun i => by cases h : e.symm i <;> simp [d', dℂ, h], transpose_mul]
      simp only [W, Matrix.mul_assoc]

end MainTheorems

section Corollaries

variable {n : Type*} [Fintype n] [DecidableEq n] {A U : Matrix n n ℂ} {d : n → ℝ}

/-- Gram matrix `Aᴴ * A` under an Autonne–Takagi factorization:
`Aᴴ * A = (U.map star) * diagonal (d ^ 2) * Uᵀ`. -/
theorem takagi_conjTranspose_mul_self (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    Aᴴ * A = (U.map star) * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᵀ := by
  have hU' : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  rw [hEq, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
    show (Uᵀ)ᴴ = U.map star from rfl,
    show star (fun i => (d i : ℂ)) = fun i => (d i : ℂ) from funext fun _ => by simp]
  simp only [← Matrix.mul_assoc]
  rw [mul_diagonal_mul_assoc hU']
  simp only [← sq]

/-- Left Gram matrix `A * Aᴴ` under an Autonne–Takagi factorization:
`A * Aᴴ = U * diagonal (d ^ 2) * Uᴴ`. -/
theorem takagi_mul_conjTranspose_self (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    A * Aᴴ = U * diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
  rw [hEq, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
    show (Uᵀ)ᴴ = U.map star from rfl,
    show star (fun i => (d i : ℂ)) = fun i => (d i : ℂ) from funext fun _ => by simp]
  simp only [← Matrix.mul_assoc]
  rw [mul_diagonal_mul_assoc (transpose_mul_map_star_of_unitary hU)]
  simp only [← sq]

/-- Characteristic polynomial of `Aᴴ * A` in terms of the Takagi values `d`. -/
theorem takagi_charpoly_conjTranspose_mul_self (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    (Aᴴ * A).charpoly = ∏ i : n, (Polynomial.X - Polynomial.C ((d i ^ 2 : ℝ) : ℂ)) := by
  rw [takagi_conjTranspose_mul_self hU hEq, Matrix.mul_assoc (U.map star),
    Matrix.charpoly_mul_comm, Matrix.mul_assoc, transpose_mul_map_star_of_unitary hU,
    Matrix.mul_one, Matrix.charpoly_diagonal]

/-- **Singular values equal Takagi values**: the square roots of the eigenvalues of `Aᴴ * A`
agree as a multiset with the nonnegative Takagi values `d` ([HornJohnson2013]). -/
theorem takagi_singularValues_eq (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    Multiset.map (fun i => Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i))
        Finset.univ.val =
      Multiset.map d Finset.univ.val := by
  let hAA := isHermitian_conjTranspose_mul_self A
  have hroots :
      Multiset.map (fun i => ((hAA.eigenvalues i : ℝ) : ℂ)) Finset.univ.val =
        Multiset.map (fun i => ((d i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    have h1 := hAA.roots_charpoly_eq_eigenvalues
    have h2 : (Aᴴ * A).charpoly.roots =
        Multiset.map (fun i => ((d i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
      rw [takagi_charpoly_conjTranspose_mul_self hU hEq, Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C]
        ext x
        simp [Multiset.bind_singleton]
      · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
    simpa [hAA, Function.comp_def] using h1.symm.trans h2
  have hsq :
      Multiset.map (fun i => hAA.eigenvalues i) Finset.univ.val =
        Multiset.map (fun i => d i ^ 2) Finset.univ.val := by
    have := congrArg (Multiset.map Complex.re) hroots
    simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] using this
  have hsqrt := congrArg (Multiset.map Real.sqrt) hsq
  simp only [Multiset.map_map, Function.comp_def] at hsqrt
  exact hsqrt.trans (Multiset.map_congr rfl fun i _ => Real.sqrt_sq (hd i))

/-- Sum of squared Takagi values equals `re (Aᴴ * A).trace`. -/
theorem takagi_re_trace_conjTranspose_mul_self (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    (Aᴴ * A).trace.re = ∑ i, d i ^ 2 := by
  have htr : (Aᴴ * A).trace = (diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ))).trace := by
    rw [takagi_conjTranspose_mul_self hU hEq, Matrix.mul_assoc (U.map star),
      Matrix.trace_mul_comm, Matrix.mul_assoc, transpose_mul_map_star_of_unitary hU,
      Matrix.mul_one]
  rw [htr, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Frobenius norm squared of a matrix with Autonne–Takagi factorization equals `∑ i, d i ^ 2`. -/
theorem takagi_sum_sq_eq_frobenius (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    ∑ i, d i ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [← takagi_re_trace_conjTranspose_mul_self hU hEq, re_trace_conjTranspose_mul_self]

/-- Trace norm (nuclear norm) of a matrix with Autonne–Takagi factorization equals `∑ i, d i`. -/
theorem takagi_traceNorm_eq_sum (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    A.traceNorm = ∑ i, d i := by
  let D : Matrix n n ℂ := diagonal fun i => (d i : ℂ)
  let H : Matrix n n ℂ := (U.map star) * D * Uᵀ
  have hH : H.PosSemidef := by
    have hD : D.PosSemidef := posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hd i)
    have hHconj : (U.map star)ᴴ = Uᵀ := by ext i j; simp
    simpa only [H, hHconj] using hD.mul_mul_conjTranspose_same (U.map star)
  have hHH : H * H = Aᴴ * A := by
    rw [takagi_conjTranspose_mul_self hU hEq]
    dsimp only [H, D]
    simp only [← Matrix.mul_assoc]
    rw [mul_diagonal_mul_assoc (transpose_mul_map_star_of_unitary hU)]
    simp only [← sq]
  rw [traceNorm, ← hHH, CFC.sqrt_mul_self _ hH.nonneg]
  have htr : H.trace = D.trace := by
    dsimp only [H]
    rw [Matrix.mul_assoc (U.map star), Matrix.trace_mul_comm, Matrix.mul_assoc,
      transpose_mul_map_star_of_unitary hU, Matrix.mul_one]
  rw [htr, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- Complex determinant under Autonne–Takagi factorization: `A.det = U.det ^ 2 * ∏ i, (d i : ℂ)`. -/
theorem takagi_det (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    A.det = U.det ^ 2 * ∏ i, (d i : ℂ) := by
  rw [hEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  ring

/-- Determinant modulus equals the product of Takagi values: `‖A.det‖ = ∏ i, d i`. -/
theorem takagi_norm_det (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    ‖A.det‖ = ∏ i, d i := by
  rw [takagi_det hEq, norm_mul, norm_pow, unitaryGroup_norm_det hU, one_pow, one_mul,
    Complex.norm_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hd i)]

/-- Hadamard–AM–GM determinant bound from Frobenius norm for any square complex matrix on
nonempty `n`: `‖A.det‖ ^ 2 ≤ ((∑ i, ∑ j, ‖A i j‖ ^ 2) / Fintype.card n) ^ Fintype.card n`. -/
theorem norm_det_sq_le_frobenius [Nonempty n] (A : Matrix n n ℂ) :
    ‖A.det‖ ^ 2 ≤ ((∑ i, ∑ j, ‖A i j‖ ^ 2) / Fintype.card n) ^ Fintype.card n := by
  have hB : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  let μ : n → ℝ := hB.isHermitian.eigenvalues
  let N : ℕ := Fintype.card n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hAMGM := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) μ
    (fun _ _ => zero_le_one) (by simpa using hNpos) fun i _ => hB.eigenvalues_nonneg i
  have hprod : ∏ i : n, μ i ^ (1 : ℝ) = ‖A.det‖ ^ 2 := by
    simp only [Real.rpow_one]
    have hdet : ((∏ i, μ i : ℝ) : ℂ) = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : RCLike.ofReal (∏ i, μ i) = (‖A.det‖ : ℂ) ^ 2 := by
        rw [RCLike.ofReal_prod, ← hB.isHermitian.det_eq_prod_eigenvalues, Matrix.det_mul,
          Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul']
      simpa [Complex.ofReal_pow] using h1
    exact Complex.ofReal_injective hdet
  have hsum : ∑ i : n, 1 * μ i = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [← re_trace_conjTranspose_mul_self A, hB.isHermitian.trace_eq_sum_eigenvalues]
    simp [μ]
  rw [hprod, hsum] at hAMGM
  have hpow := pow_le_pow_left₀ (by positivity) hAMGM N
  have hcard : (∑ _i : n, (1 : ℝ)) = N := by simp [N]
  rw [hcard] at hpow
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hNpos.ne',
    Real.rpow_one] at hpow

/-- Rank of a matrix with Autonne–Takagi factorization equals the number of positive Takagi values.
-/
theorem takagi_rank (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    A.rank = (Finset.univ.filter fun i => 0 < d i).card := by
  have hdetU : IsUnit U.det := UnitaryGroup.det_isUnit ⟨U, hU⟩
  have hdetUT : IsUnit (Uᵀ).det := by rwa [Matrix.det_transpose]
  rw [hEq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetUT,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU, Matrix.rank_diagonal, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  rw [ne_eq, Complex.ofReal_eq_zero, ← ne_eq]
  exact ⟨fun hne => lt_of_le_of_ne' (hd i) hne, fun hpos => hpos.ne'⟩

/-- Canonical diagonalization of the complex symmetric quadratic form `x ⬝ᵥ (A *ᵥ x)`. -/
theorem takagi_dotProduct_mulVec_eq
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) (x : n → ℂ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ i, (d i : ℂ) * ((Uᵀ *ᵥ x) i) ^ 2 := by
  rw [hEq, Matrix.mul_assoc U, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    ← mulVec_mulVec, dotProduct]
  simp only [mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Operator bound on the complex symmetric quadratic form in terms of Takagi values. -/
theorem takagi_norm_dotProduct_mulVec_le (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) {C : ℝ} (hC : ∀ i, d i ≤ C)
    (x : n → ℂ) :
    ‖x ⬝ᵥ (A *ᵥ x)‖ ≤ C * ∑ i, ‖x i‖ ^ 2 := by
  rw [takagi_dotProduct_mulVec_eq hEq]
  have htri : ‖∑ i, (d i : ℂ) * ((Uᵀ *ᵥ x) i) ^ 2‖ ≤
      ∑ i, ‖(d i : ℂ) * ((Uᵀ *ᵥ x) i) ^ 2‖ := norm_sum_le _ _
  have hsum : ∑ i, ‖(d i : ℂ) * ((Uᵀ *ᵥ x) i) ^ 2‖ ≤ C * ∑ i, ‖(Uᵀ *ᵥ x) i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hd i)]
    exact mul_le_mul_of_nonneg_right (hC i) (sq_nonneg _)
  have hUT : (Uᵀ)ᴴ * Uᵀ = 1 := map_star_mul_transpose_of_unitary hU
  have hisom : ∑ i, ‖(Uᵀ *ᵥ x) i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    simpa [Matrix.re_star_dotProduct_self] using Matrix.sum_norm_sq_isometry_mulVec hUT x
  exact htri.trans (hsum.trans_eq (by rw [hisom]))

/-- Trace modulus is bounded by the sum of Takagi values (`A.traceNorm`). -/
theorem takagi_norm_trace_le (hU : U ∈ unitaryGroup n ℂ) (hd : ∀ i, 0 ≤ d i)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    ‖A.trace‖ ≤ ∑ i, d i := by
  have hcol : ∀ i, ‖(Uᵀ * U) i i‖ ≤ 1 := fun i => by
    have hentry : (Uᵀ * U) i i = ∑ k, U k i * U k i := by simp [Matrix.mul_apply]
    have hnorm : ∑ k, ‖U k i‖ ^ 2 = 1 := by
      have hi := congrFun (congrFun ((mem_unitaryGroup_iff').mp hU) i) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
        Complex.conj_mul', pow_two] using congrArg Complex.re hi
    rw [hentry]
    calc
      ‖∑ k, U k i * U k i‖ ≤ ∑ k, ‖U k i * U k i‖ := norm_sum_le _ _
      _ = ∑ k, ‖U k i‖ ^ 2 := by simp [pow_two]
      _ = 1 := hnorm
  have htr : A.trace = ∑ i, (d i : ℂ) * (Uᵀ * U) i i := by
    rw [hEq, Matrix.mul_assoc U, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.mul_apply, diagonal_apply]
  rw [htr]
  calc
    ‖∑ i, (d i : ℂ) * (Uᵀ * U) i i‖ ≤ ∑ i, ‖(d i : ℂ) * (Uᵀ * U) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, d i * 1 := Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd i)]
      exact mul_le_mul_of_nonneg_left (hcol i) (hd i)
    _ = ∑ i, d i := by simp

/-- Schatten-3 trace-norm identity: `A * Aᴴ * A` inherits the same Takagi unitary with singular
values `d ^ 3`, so `(A * Aᴴ * A).traceNorm = ∑ i, d i ^ 3`. -/
theorem takagi_traceNorm_mul_conjTranspose_mul (hU : U ∈ unitaryGroup n ℂ)
    (hd : ∀ i, 0 ≤ d i) (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    (A * Aᴴ * A).traceNorm = ∑ i, d i ^ 3 := by
  have hU' : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  have hcube : A * Aᴴ * A = U * diagonal (fun i => ((d i ^ 3 : ℝ) : ℂ)) * Uᵀ := by
    rw [takagi_mul_conjTranspose_self hU hEq]
    conv_lhs => rhs; rw [hEq]
    simp only [← Matrix.mul_assoc]
    rw [mul_diagonal_mul_assoc hU']
    simp only [← pow_succ]
  exact takagi_traceNorm_eq_sum hU (fun i => pow_nonneg (hd i) 3) hcube

/-- Frobenius domination of the cubic singular-value sum (`ℓ³` vs `ℓ²`):
`(∑ i, d i ^ 3) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3`. -/
theorem takagi_sum_cube_sq_le_frobenius (hU : U ∈ unitaryGroup n ℂ)
    (hEq : A = U * diagonal (fun i => (d i : ℂ)) * Uᵀ) :
    (∑ i, d i ^ 3) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3 := by
  rw [← takagi_sum_sq_eq_frobenius hU hEq]
  exact sum_cube_sq_le_sum_sq_cube d

/-- Basis-free Schatten-3 Frobenius bound for any complex matrix `A : Matrix m n ℂ`:
`((A * Aᴴ * A).traceNorm) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3`. -/
theorem traceNorm_mul_conjTranspose_mul_sq_le_frobenius {m : Type*} [Fintype m]
    (A : Matrix m n ℂ) :
    ((A * Aᴴ * A).traceNorm) ^ 2 ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) ^ 3 := by
  let H : Matrix n n ℂ := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hHsq : H * H = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have hH3_psd : (H * H * H).PosSemidef := by
    rw [show H * H * H = H * H * Hᴴ from congrArg (H * H * ·) hH.isHermitian.eq.symm]
    exact hH.mul_mul_conjTranspose_same H
  have hH3_sq : (H * H * H) * (H * H * H) = (A * Aᴴ * A)ᴴ * (A * Aᴴ * A) := by
    calc
      (H * H * H) * (H * H * H) = (H * H) * (H * H) * (H * H) := by simp only [Matrix.mul_assoc]
      _ = (Aᴴ * A) * (Aᴴ * A) * (Aᴴ * A) := by rw [hHsq]
      _ = (A * Aᴴ * A)ᴴ * (A * Aᴴ * A) := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hsqrt : CFC.sqrt ((A * Aᴴ * A)ᴴ * (A * Aᴴ * A)) = H * H * H :=
    CFC.sqrt_unique hH3_sq hH3_psd.nonneg
  have hpow3 : H * H * H = cfc (fun x : ℝ => x ^ 3) H := by
    rw [cfc_pow_id (R := ℝ) H 3 hH.isHermitian.isSelfAdjoint]
    simp [pow_succ, Matrix.mul_assoc]
  have htr3 : (A * Aᴴ * A).traceNorm = ∑ i, hH.isHermitian.eigenvalues i ^ 3 := by
    rw [traceNorm, hsqrt, hpow3]
    exact hH.isHermitian.re_trace_cfc (fun x : ℝ => x ^ 3)
  have htr2 : ∑ i, hH.isHermitian.eigenvalues i ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [← hH.isHermitian.re_trace_mul_self_eq_sum_eigenvalues_sq, hHsq,
      show RCLike.re (Aᴴ * A).trace = (Aᴴ * A).trace.re from rfl, re_trace_conjTranspose_mul_self]
  rw [htr3, ← htr2]
  exact sum_cube_sq_le_sum_sq_cube hH.isHermitian.eigenvalues

end Corollaries

end Cslib.ForMathlib.Matrix

end
