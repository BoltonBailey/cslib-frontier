/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
public import CslibFrontier.Foundations.Data.BitString.SignWord
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import CslibFrontier.Computability.Communication.GapHamming.Projection
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherstov's Near-Orthogonal Spectral Core Anti-Concentration

Given `k` vectors `x_0, …, x_{k-1} ∈ {-1, +1}ⁿ` whose orthogonal projection onto the span of
earlier vectors has squared norm at most `n / 9`, Gram–Schmidt orthogonalization factors the Gram
matrix `G = M Mᵀ` as `C · diag(‖u_j‖²) · Cᵀ` with unit lower-triangular `C` and
`‖u_j‖² ≥ (8 / 9) n`, yielding `det G ≥ ((8 / 9) n)ᵏ` and `tr G = k n`. By AM–GM on the
nonnegative eigenvalues of `G`, at least `k / 2` eigenvalues satisfy `λ_i ≥ n / 4`. Mapping those
eigenvectors to `s ≥ k / 2` orthonormal right singular vectors and applying the complementary
subspace lower tail (`card_orthonormal_sq_le_half_le`) bounds the number of `y ∈ {0, 1}ⁿ` with
`∀ i < k, |⟨x_i, y⟩| ≤ √n / 4` by `2^n * exp (-k² / (128 n))`.

## Main results

* `Cslib.Communication.card_filter_forall_abs_signInner_le`: anti-concentration bound for
  near-orthogonal cores [Sherstov2012].

## References

* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
-/

public section

namespace Cslib.Communication

open BitString Finset InnerProductSpace Real
open scoped BigOperators RealInnerProductSpace Matrix

/-- Uniform AM–GM upper bound on a nonempty finite set `S`. -/
private theorem prod_le_pow_avg_of_sum_le {ι : Type*} (S : Finset ι) (hS : 0 < #S)
    (f : ι → ℝ) (hnn : ∀ i, 0 ≤ f i) {M : ℝ} (hsum : ∑ i ∈ S, f i ≤ M) :
    ∏ i ∈ S, f i ≤ (M / (#S : ℝ)) ^ #S := by
  have hsR : (0 : ℝ) < #S := Nat.cast_pos.mpr hS
  have hamgm := Real.geom_mean_le_arith_mean_weighted S (fun _ => (1 : ℝ) / (#S : ℝ)) f
    (fun _ _ => by positivity)
    (by
      rw [sum_const, nsmul_eq_mul]
      field_simp)
    (fun i _ => hnn i)
  have hlhs_eq : (∏ i ∈ S, f i ^ ((1 : ℝ) / (#S : ℝ))) ^ #S = ∏ i ∈ S, f i := by
    rw [← Finset.prod_pow]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn i)]
    have : (1 : ℝ) / (#S : ℝ) * (#S : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hrhs_le : ∑ i ∈ S, (1 : ℝ) / (#S : ℝ) * f i ≤ M / (#S : ℝ) := by
    rw [← mul_sum]
    calc (1 : ℝ) / (#S : ℝ) * ∑ i ∈ S, f i ≤ (1 : ℝ) / (#S : ℝ) * M :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M / (#S : ℝ) := by ring
  rw [← hlhs_eq]
  exact pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg (hnn i) _)
    (hamgm.trans hrhs_le) #S

/-- Elementary bound `(k / s) ^ s ≤ exp (2 / 5) ^ k` for `0 < s` and `0 < k`. -/
private theorem pow_div_card_le_exp_two_fifths {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    ((k : ℝ) / s) ^ s ≤ (Real.exp (2 / 5)) ^ k := by
  have hsub := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / (Real.exp 1 * s) by positivity)
  have h52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h1 : (k : ℝ) / (Real.exp 1 * s) ≤ (2 / 5 : ℝ) * ((k : ℝ) / s) := by
    real_log [h52]
  real_log [show Real.log ((k : ℝ) / (Real.exp 1 * s)) ≤ (2 / 5 : ℝ) * ((k : ℝ) / s) - 1 by
    linarith]

private theorem exp_two_lt_sixteen_ninths_pow_five : Real.exp 2 < (16 / 9 : ℝ) ^ 5 := by
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  calc Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
    _ < 3 ^ 2 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le two_ne_zero
    _ < (16 / 9 : ℝ) ^ 5 := by norm_num

/-- AM–GM eigenvalue-count lemma: if `k` nonnegative reals have sum `k * n` and product at least
`((8 / 9) * n) ^ k` (`n > 0`), then at least `k / 2` of them are at least `n / 4`. -/
private theorem half_le_card_large_of_sum_prod {k : ℕ} {n : ℝ} (hn : 0 < n)
    (ev : Fin k → ℝ) (hnn : ∀ i, 0 ≤ ev i) (hsum : ∑ i : Fin k, ev i = k * n)
    (hprod : ((8 / 9 : ℝ) * n) ^ k ≤ ∏ i : Fin k, ev i) :
    k ≤ 2 * #{i : Fin k | n / 4 ≤ ev i} := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  set S : Finset (Fin k) := univ.filter fun i => n / 4 ≤ ev i
  set s := #S
  by_contra hlt
  push Not at hlt
  have hprod_split : ∏ i : Fin k, ev i = (∏ i ∈ S, ev i) * (∏ i ∈ Sᶜ, ev i) :=
    (Finset.prod_mul_prod_compl S ev).symm
  have hsmall : ∏ i ∈ Sᶜ, ev i ≤ (n / 4) ^ (k - s) := by
    have hcard_c : #(Sᶜ) = k - s := by rw [card_compl, Fintype.card_fin]
    calc ∏ i ∈ Sᶜ, ev i
        ≤ ∏ _i ∈ Sᶜ, (n / 4) := prod_le_prod₀ (fun i _ => hnn i) fun i hi => by
            have hnot : i ∉ S := Finset.mem_compl.mp hi
            simp only [S, mem_filter, mem_univ, true_and, not_le] at hnot
            exact hnot.le
      _ = (n / 4) ^ (k - s) := by rw [prod_const, hcard_c]
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · have hS_empty : S = ∅ := card_eq_zero.mp hs0
    rw [hprod_split, hS_empty, prod_empty, one_mul] at hprod
    rw [hs0, Nat.sub_zero] at hsmall
    have hle := hprod.trans (hS_empty ▸ hsmall)
    have hlt2 : (n / 4) ^ k < ((8 / 9 : ℝ) * n) ^ k :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
    linarith
  · have hS_sum : ∑ i ∈ S, ev i ≤ k * n := by
      rw [← hsum]
      exact sum_le_univ_sum_of_nonneg hnn
    have hlarge : ∏ i ∈ S, ev i ≤ (k * n / s) ^ s :=
      prod_le_pow_avg_of_sum_le S hs_pos ev hnn hS_sum
    have hcomb : ((8 / 9 : ℝ) * n) ^ k ≤ (k * n / s) ^ s * (n / 4) ^ (k - s) := by
      rw [hprod_split] at hprod
      exact hprod.trans (mul_le_mul hlarge hsmall (prod_nonneg fun i _ => hnn i) (by positivity))
    have h5k : ((16 / 9 : ℝ) ^ 5) ^ k ≤ (Real.exp 2) ^ k := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
      have hn_split : n ^ s * n ^ (k - s) = n ^ k := by
        rw [← pow_add, show s + (k - s) = k by omega]
      real_log [hcomb, pow_div_card_le_exp_two_fifths hk hs_pos, hn_split,
        show (k : ℝ) ≤ 2 * ((k - s : ℕ) : ℝ) by exact_mod_cast (show k ≤ 2 * (k - s) by omega)]
    have h5 : (16 / 9 : ℝ) ^ 5 ≤ Real.exp 2 := le_of_pow_le_pow_left₀ hk.ne' (by positivity) h5k
    linarith [exp_two_lt_sixteen_ninths_pow_five]

/-- Gram–Schmidt orthogonalization of vectors whose projections onto earlier spans have squared
norm at most `n / 9` preserves squared norm at least `(8 / 9) * n`. -/
private theorem gramSchmidt_norm_sq_ge_of_proj_le {n k : ℕ} (x : Fin k → BitString n)
    (hproj : ∀ i : Fin k,
      ‖(Submodule.span ℝ (Set.image (fun j : Fin k => signWord (x j))
        {j | j < i})).starProjection (signWord (x i))‖ ^ 2 ≤ (n : ℝ) / 9)
    (i : Fin k) :
    (8 / 9 : ℝ) * n ≤ ‖gramSchmidt ℝ (fun j => signWord (x j)) i‖ ^ 2 := by
  let xv : Fin k → EuclideanSpace ℝ (Fin n) := fun j => signWord (x j)
  let u : Fin k → EuclideanSpace ℝ (Fin n) := fun j => gramSchmidt ℝ xv j
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.image xv {j | j < i})
  have hV_eq : V = Submodule.span ℝ (Set.image xv (Set.Iio i)) := rfl
  have hmem_sub : xv i - u i ∈ V := by
    have hu_def : u i = xv i - ∑ j ∈ Finset.Iio i, (ℝ ∙ u j).starProjection (xv i) :=
      gramSchmidt_def ℝ xv i
    have hsub : xv i - u i = ∑ j ∈ Finset.Iio i, (ℝ ∙ u j).starProjection (xv i) := by
      rw [hu_def]
      abel
    rw [hsub, hV_eq, ← span_gramSchmidt_Iio ℝ xv i]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hle : (ℝ ∙ u j) ≤ Submodule.span ℝ (u '' Set.Iio i) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Set.mem_image_of_mem u (Finset.mem_Iio.mp hj))
    exact hle (Submodule.starProjection_apply_mem _ _)
  have horth_u : u i ∈ Vᗮ := by
    rw [hV_eq, ← span_gramSchmidt_Iio ℝ xv i, Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha => by rw [inner_smul_left, ha, mul_zero]) hz
    rintro _ ⟨j, hj, rfl⟩
    exact gramSchmidt_pairwise_orthogonal ℝ xv (ne_of_lt hj)
  have hproj_eq : V.starProjection (xv i) = xv i - u i := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (u := xv i) hmem_sub ?_
    simpa [sub_sub_cancel] using horth_u
  have horth_proj : Vᗮ.starProjection (xv i) = u i := by
    have hsum_proj := V.starProjection_add_starProjection_orthogonal (xv i)
    rw [hproj_eq] at hsum_proj
    calc Vᗮ.starProjection (xv i)
        = (xv i - u i + Vᗮ.starProjection (xv i)) - (xv i - u i) := by abel
      _ = xv i - (xv i - u i) := by rw [hsum_proj]
      _ = u i := by abel
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (xv i) V
  rw [horth_proj, norm_signWord_sq, Fintype.card_fin] at hpyth
  linarith [hproj i]

/-- Lower-triangular Gram–Schmidt expansion of `xv` in terms of `u = gramSchmidt ℝ xv`. -/
private theorem gramSchmidt_expand_lowerTriangular {n k : ℕ}
    (xv : Fin k → EuclideanSpace ℝ (Fin n)) :
    let u := gramSchmidt ℝ xv
    let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
      if j < i then ⟪u j, xv i⟫ / ‖u j‖ ^ 2 else if j = i then 1 else 0
    (∀ i, xv i = ∑ j : Fin k, C i j • u j) ∧ C.det = 1 := by
  intro u C
  refine ⟨fun i => ?_, ?_⟩
  · have hdef : u i = xv i - ∑ j ∈ Finset.Iio i, ((⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j) := by
      refine (gramSchmidt_def ℝ xv i).trans ?_
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Submodule.starProjection_singleton]
      rfl
    have hsum_iio : ∑ j ∈ Finset.Iio i, ((⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j) =
        ∑ j : Fin k, if j < i then (⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j else 0 := by
      rw [← Finset.sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j
      simp
    have hsplit : ∑ j : Fin k, C i j • u j =
        u i + ∑ j : Fin k, if j < i then (⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j else 0 := by
      have hterm (j : Fin k) :
          C i j • u j = (if j = i then u i else 0) +
            (if j < i then (⟪u j, xv i⟫ / ‖u j‖ ^ 2) • u j else 0) := by
        dsimp only [C, Matrix.of_apply]
        by_cases hlt : j < i
        · simp [hlt, ne_of_lt hlt]
        · by_cases heq : j = i
          · subst heq
            simp
          · simp [hlt, heq]
      simp_rw [hterm, sum_add_distrib]
      rw [Finset.sum_ite_eq' univ i (fun _ => u i)]
      simp
    rw [hsplit, ← hsum_iio, hdef]
    abel
  · have hC_lower : C.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      dsimp only [C, Matrix.of_apply]
      simp [not_lt.mpr hij'.le, ne_of_gt hij']
    rw [Matrix.det_of_isLowerTriangular C hC_lower]
    exact prod_eq_one fun i _ => by simp [C]

/-- Determinant lower bound and exact trace of the Gram matrix `G_{i, j} = ⟪signWord (x i),
signWord (x j)⟫` for a near-orthogonal sequence `x`. -/
private theorem gramMatrix_det_ge_and_trace_eq {n k : ℕ} (x : Fin k → BitString n)
    (hu_norm_ge : ∀ i : Fin k,
      (8 / 9 : ℝ) * n ≤ ‖gramSchmidt ℝ (fun j => signWord (x j)) i‖ ^ 2) :
    let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
      ⟪signWord (x i), signWord (x j)⟫
    G.IsHermitian ∧ ((8 / 9 : ℝ) * n) ^ k ≤ G.det ∧ G.trace = (k : ℝ) * n := by
  intro G
  let xv : Fin k → EuclideanSpace ℝ (Fin n) := fun j => signWord (x j)
  let u := gramSchmidt ℝ xv
  have hu_orth : Pairwise fun i j => ⟪u i, u j⟫ = 0 := gramSchmidt_pairwise_orthogonal ℝ xv
  let C : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    if j < i then ⟪u j, xv i⟫ / ‖u j‖ ^ 2 else if j = i then 1 else 0
  obtain ⟨hx_expand, hC_det⟩ := gramSchmidt_expand_lowerTriangular xv
  have hG_fac : G = C * Matrix.diagonal (fun j => ‖u j‖ ^ 2) * Cᵀ := by
    ext i j
    simp only [G, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    change ⟪xv i, xv j⟫ = _
    conv_lhs => rw [hx_expand i, hx_expand j]
    rw [sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial,
        Finset.sum_eq_single a]
      · simp only [↓reduceIte]
        ring
      · intro b _ hba
        simp [hba]
      · intro hnot
        exact absurd (mem_univ a) hnot
    · intro b _ hba
      rw [inner_smul_left, inner_smul_right, hu_orth hba.symm]
      simp
    · intro hnot
      exact absurd (mem_univ a) hnot
  refine ⟨Matrix.isHermitian_gram ℝ xv, ?_, ?_⟩
  · rw [hG_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hC_det, Matrix.det_diagonal]
    simp only [one_mul, mul_one]
    calc ((8 / 9 : ℝ) * n) ^ k = ∏ _i : Fin k, ((8 / 9 : ℝ) * n) := by simp
      _ ≤ ∏ i : Fin k, ‖u i‖ ^ 2 :=
          prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hu_norm_ge i)
  · rw [Matrix.trace]
    have hterm (i : Fin k) : G.diag i = (n : ℝ) := by
      simp only [Matrix.diag_apply, G, Matrix.of_apply, real_inner_self_eq_norm_sq,
        norm_signWord_sq, Fintype.card_fin]
    simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Right singular vectors associated to strictly positive eigenvalues of a Gram matrix form an
orthonormal family. -/
private theorem gramMatrix_rightSingular_orthonormal {n k s : ℕ}
    (xv : Fin k → EuclideanSpace ℝ (Fin n))
    (hG_herm : (Matrix.gram ℝ xv).IsHermitian)
    (idx : Fin s ↪ Fin k) (hpos : ∀ a : Fin s, 0 < hG_herm.eigenvalues (idx a)) :
    Orthonormal ℝ fun a : Fin s =>
      (Real.sqrt (hG_herm.eigenvalues (idx a)))⁻¹ •
        ∑ j : Fin k, (hG_herm.eigenvectorBasis (idx a)).ofLp j • xv j := by
  rw [orthonormal_iff_ite]
  intro a b
  have hinner : ⟪∑ j : Fin k, (hG_herm.eigenvectorBasis (idx a)).ofLp j • xv j,
      ∑ l : Fin k, (hG_herm.eigenvectorBasis (idx b)).ofLp l • xv l⟫ =
      if idx a = idx b then hG_herm.eigenvalues (idx a) else 0 := by
    rw [← Matrix.star_dotProduct_gram_mulVec, hG_herm.mulVec_eigenvectorBasis (idx b),
      dotProduct_smul, smul_eq_mul, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp hG_herm.eigenvectorBasis.orthonormal (idx a) (idx b)]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  rw [inner_smul_left, inner_smul_right, conj_trivial, hinner]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos a).le, inv_mul_cancel₀ (hpos a).ne']
  · simp only [hab, idx.injective.ne hab, ↓reduceIte, mul_zero]

/-- Squared Euclidean norm bound for a vector of `k` inner products bounded by `√n / 4`. -/
private theorem norm_sq_signInner_vec_le {n k : ℕ} (x : Fin k → BitString n) {y : BitString n}
    (hy : ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4) :
    ‖WithLp.toLp 2 (fun j : Fin k => (signInner (x j) y : ℝ))‖ ^ 2 ≤ (k : ℝ) * (n : ℝ) / 16 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ j : Fin k, ((signInner (x j) y : ℝ)) ^ 2
      ≤ ∑ _j : Fin k, ((n : ℝ) / 16) := by
          refine sum_le_sum fun j _ => ?_
          have hsq : |(signInner (x j) y : ℝ)| ^ 2 ≤ (Real.sqrt n / 4) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
          rw [sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
          linarith
    _ = (k : ℝ) * (n : ℝ) / 16 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Parseval projection bound: if `y` has small inner products `|⟨x i, y⟩| ≤ √n / 4` with every
`x i`, then its squared projection onto the right singular vectors of eigenvalues `≥ n / 4` is at
most `#S / 2`. -/
private theorem gramMatrix_rightSingular_proj_le {n k : ℕ} (hn : 0 < n)
    (x : Fin k → BitString n)
    (hG_herm : (Matrix.of fun i j => ⟪signWord (x i), signWord (x j)⟫).IsHermitian)
    (S : Finset (Fin k)) (hS_ge : ∀ i ∈ S, (n : ℝ) / 4 ≤ hG_herm.eigenvalues i)
    (hS_half : k ≤ 2 * #S) (emb : Fin #S ≃ S)
    {y : BitString n} (hy : ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4) :
    ∑ a : Fin #S,
      ⟪(Real.sqrt (hG_herm.eigenvalues (emb a).val))⁻¹ •
          ∑ j : Fin k, (hG_herm.eigenvectorBasis (emb a).val).ofLp j • signWord (x j),
        signWord y⟫ ^ 2 ≤ (#S : ℝ) / 2 := by
  have hNR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hev_S_pos (a : Fin #S) : 0 < hG_herm.eigenvalues (emb a).val := by
    linarith [hS_ge (emb a).val (emb a).property]
  let v : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun j => (signInner (x j) y : ℝ))
  have hterm (a : Fin #S) :
      ⟪(Real.sqrt (hG_herm.eigenvalues (emb a).val))⁻¹ •
          ∑ j : Fin k, (hG_herm.eigenvectorBasis (emb a).val).ofLp j • signWord (x j),
        signWord y⟫ ^ 2 =
        (hG_herm.eigenvalues (emb a).val)⁻¹ * ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2 := by
    have hin :
        ⟪(Real.sqrt (hG_herm.eigenvalues (emb a).val))⁻¹ •
            ∑ j : Fin k, (hG_herm.eigenvectorBasis (emb a).val).ofLp j • signWord (x j),
          signWord y⟫ =
          (Real.sqrt (hG_herm.eigenvalues (emb a).val))⁻¹ *
            ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ := by
      rw [inner_smul_left, sum_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [conj_trivial]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, conj_trivial, inner_signWord, ← signInner_cast_eq_sum_signVal]
      simp [v, mul_comm]
    rw [hin, mul_pow, inv_pow, Real.sq_sqrt (hev_S_pos a).le]
  simp_rw [hterm]
  have hbound1 :
      ∑ a : Fin #S, (hG_herm.eigenvalues (emb a).val)⁻¹ *
          ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2 ≤
      (4 / (n : ℝ)) * ‖v‖ ^ 2 := by
    rw [← hG_herm.eigenvectorBasis.sum_sq_inner_right v]
    calc ∑ a : Fin #S, (hG_herm.eigenvalues (emb a).val)⁻¹ *
            ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2
        ≤ ∑ a : Fin #S, (4 / (n : ℝ)) * ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2 := by
            refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [inv_le_comm₀ (hev_S_pos a) (by positivity)]
            simpa [one_div] using hS_ge (emb a).val (emb a).property
      _ = (4 / (n : ℝ)) * ∑ a : Fin #S, ⟪hG_herm.eigenvectorBasis (emb a).val, v⟫ ^ 2 := by
            rw [mul_sum]
      _ = (4 / (n : ℝ)) * ∑ i ∈ S, ⟪hG_herm.eigenvectorBasis i, v⟫ ^ 2 := by
            congr 1
            rw [← Finset.sum_coe_sort S]
            exact Fintype.sum_equiv emb _ _ fun _ => rfl
      _ ≤ (4 / (n : ℝ)) * ∑ i : Fin k, ⟪hG_herm.eigenvectorBasis i, v⟫ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (by positivity)
  have h4 : (4 / (n : ℝ)) * ‖v‖ ^ 2 ≤ (k : ℝ) / 4 := by
    calc (4 / (n : ℝ)) * ‖v‖ ^ 2 ≤ (4 / (n : ℝ)) * ((k : ℝ) * (n : ℝ) / 16) :=
          mul_le_mul_of_nonneg_left (norm_sq_signInner_vec_le x hy) (by positivity)
      _ = (k : ℝ) / 4 := by
          field_simp
          ring
  cast_linarith [hbound1, h4, hS_half]

/-- **Near-orthogonal core anti-concentration** [Sherstov2012]: given `k` vectors
`x : Fin k → BitString n` (`n > 0`) such that each `x i` has squared orthogonal projection at most
`n / 9` onto `span {x j | j < i}`, at most `2^n * exp (-k² / (128 n))` strings `y : BitString n`
satisfy `|⟨x i, y⟩| ≤ √n / 4` for all `i`. -/
theorem card_filter_forall_abs_signInner_le {n k : ℕ} (hn : 0 < n)
    (x : Fin k → BitString n)
    (hproj : ∀ i : Fin k,
      ‖(Submodule.span ℝ (Set.image (fun j : Fin k => signWord (x j))
        {j | j < i})).starProjection
        (signWord (x i))‖ ^ 2 ≤ (n : ℝ) / 9) :
    (#{y : BitString n | ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4} : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-((k : ℝ) ^ 2 / (128 * n))) := by
  let xv : Fin k → EuclideanSpace ℝ (Fin n) := fun i => signWord (x i)
  obtain ⟨hG_herm, hG_det, hG_trace⟩ :=
    gramMatrix_det_ge_and_trace_eq x (gramSchmidt_norm_sq_ge_of_proj_le x hproj)
  have hev_nn : ∀ i : Fin k, 0 ≤ hG_herm.eigenvalues i :=
    (Matrix.posSemidef_gram ℝ xv).eigenvalues_nonneg
  have hsum_ev : ∑ i : Fin k, hG_herm.eigenvalues i = k * n := by
    simpa [hG_trace] using hG_herm.trace_eq_sum_eigenvalues.symm
  have hprod_ev : ((8 / 9 : ℝ) * n) ^ k ≤ ∏ i : Fin k, hG_herm.eigenvalues i := by
    simpa [hG_herm.det_eq_prod_eigenvalues] using hG_det
  set S : Finset (Fin k) := univ.filter fun i => (n : ℝ) / 4 ≤ hG_herm.eigenvalues i
  have hS_half : k ≤ 2 * #S :=
    half_le_card_large_of_sum_prod (Nat.cast_pos.mpr hn) hG_herm.eigenvalues hev_nn hsum_ev hprod_ev
  let emb : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let idx : Fin #S ↪ Fin k := emb.toEmbedding.trans (Function.Embedding.subtype _)
  have hNR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hev_S_pos (a : Fin #S) : 0 < hG_herm.eigenvalues (idx a) := by
    have h := (mem_filter.mp (emb a).property).2
    change 0 < hG_herm.eigenvalues (emb a).val
    linarith
  let w : Fin #S → EuclideanSpace ℝ (Fin n) := fun a =>
    (Real.sqrt (hG_herm.eigenvalues (idx a)))⁻¹ •
      ∑ j : Fin k, (hG_herm.eigenvectorBasis (idx a)).ofLp j • xv j
  have hw_ortho : Orthonormal ℝ w :=
    gramMatrix_rightSingular_orthonormal xv hG_herm idx hev_S_pos
  have hsub_y :
      (univ.filter fun y : BitString n =>
        ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4) ⊆
      (univ.filter fun y : BitString n =>
        ∑ a : Fin #S, ⟪w a, signWord y⟫ ^ 2 ≤ (#S : ℝ) / 2) := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact gramMatrix_rightSingular_proj_le hn x hG_herm S
      (fun _ hi => (mem_filter.mp hi).2) hS_half emb hy
  have h1 : (#{y : BitString n | ∀ i : Fin k, |(signInner (x i) y : ℝ)| ≤ Real.sqrt n / 4} : ℝ) ≤
      (#{y : BitString n | ∑ a : Fin #S, ⟪w a, signWord y⟫ ^ 2 ≤ (#S : ℝ) / 2} : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub_y)
  refine h1.trans ((card_orthonormal_sq_le_half_le hn w hw_ortho).trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : (k : ℝ) ^ 2 ≤ 4 * (#S : ℝ) ^ 2 := by cast_nlinarith [hS_half]
  rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Cslib.Communication
