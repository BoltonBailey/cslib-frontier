/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.ExteriorSquare
public import CslibFrontier.Foundations.Analysis.Lattice.TensorProduct

import CslibFrontier.Foundations.Algebra.PBWGrassmann.GrassmannPlucker
import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho -- shake: keep
import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet

/-!
# Klein involution, Plücker quadric, and cross-tensor projection in rank 4

This module provides the `4 × 4` Klein-involution and Plücker-quadric infrastructure used in the
rank-4 exterior-square slope semistability proof:

## Main results

* `Cslib.ForMathlib.ZLattice.kleinB`, `Cslib.ForMathlib.ZLattice.kleinQ`: the symmetric Klein
  bilinear pairing and the Plücker quadratic form on `Cslib.ForMathlib.ZLattice.Wedge2Space 4`.
* `Cslib.ForMathlib.ZLattice.decomposable_of_kleinQ_eq_zero`: every nonzero vector in `∧² N`
  vanishing under `kleinQ` is an integer multiple of `s 0 ∧ s 1` for a saturated rank-2
  sublattice `S ≤ N`.
* `Cslib.ForMathlib.ZLattice.hadamard_kleinB_gram` and
  `Cslib.ForMathlib.ZLattice.abs_det_kleinB_basis_le_latticeDet_sq`: Hadamard-type determinant
  bound for the `kleinB`-Gram matrix of a sublattice `U ≤ ∧² N`.
* `Cslib.ForMathlib.ZLattice.tensorWedgeIsometry` and
  `Cslib.ForMathlib.ZLattice.wedgeCross_decomp`: orthogonal projection of `U` away from
  `s 0 ∧ s 1` identifies `quotientLattice U₁ U` isometrically with a sublattice of
  `restrictToSpan S ⊗ restrictToSpan (quotientLattice S N)`.
  (Generic sublattice/quotient helpers live in `NormalizedDet` and `SublatticeDet`.)

## References

The explicit `4 × 4` Klein-involution, Plücker-quadric decomposability, Hadamard `kleinB`-Gram
bound, and cross-tensor projection `wedgeCross_decomp` below are self-contained and are not stated
in the four cited papers, which provide the ambient exterior-power and arithmetic-GIT framework:

* J.-B. Bost, *Semi-stability and heights of cycles* [Bost1994], published *Invent. Math.* 118(2)
  GDZ scan: §2.1 Proposition 2.2 (p. 237, eq. (2.3)) and §2.3 (pp. 238–239, `SL(N)_ℤ`-invariant
  polynomial bounds; background for the `SL(4)_ℤ`-invariant Plücker/Klein quadratic form).
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields* [Bost2001], published
  *Publ. Math. IHÉS* 93 (Numdam PDF): §4.1.1 (pp. 194–196, fn. 11 and Lemma 4.2(i) eq. (4.4),
  canonical Hermitian exterior-power structure and saturated-filtration degree additivity).
* Y. André, *On nef and semistable hermitian lattices, and their behaviour under tensor product*
  [Andre2011], *Tohoku Math. J.* (2) 63(4): §3.1 (p. 636, `Alt^p Ē` inner product) and §3.5
  Question (1) (p. 638, alternate-power semistability question).
* É. Gaudron and G. Rémond, *Minima, pentes et algèbre tensorielle* [GaudronRemond2013],
  *Israel J. Math.* 195: §2.7 (p. 572, `∧^ℓ E` metric and slope identity) and §7 Théorème 7.1
  (p. 585, general logarithmic-loss exterior-power bound).
-/

public section

open Module InnerProductSpace TensorProduct
open scoped BigOperators Matrix Pointwise RealInnerProductSpace TensorProduct

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Klein involution and `4 × 4` Plücker integrality -/

section KleinInvolution

private abbrev p401 : UpperPairs 4 := ⟨0, 1, by decide⟩
private abbrev p402 : UpperPairs 4 := ⟨0, 2, by decide⟩
private abbrev p403 : UpperPairs 4 := ⟨0, 3, by decide⟩
private abbrev p412 : UpperPairs 4 := ⟨1, 2, by decide⟩
private abbrev p413 : UpperPairs 4 := ⟨1, 3, by decide⟩
private abbrev p423 : UpperPairs 4 := ⟨2, 3, by decide⟩

private theorem upperPairs_four_cases (p : UpperPairs 4) :
    p = p401 ∨ p = p402 ∨ p = p403 ∨ p = p412 ∨ p = p413 ∨ p = p423 := by
  rcases p with ⟨i, j, hij⟩
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | simp [p401, p402, p403, p412, p413, p423]

private theorem univ_upperPairs_four :
    (Finset.univ : Finset (UpperPairs 4)) = {p401, p402, p403, p412, p413, p423} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact upperPairs_four_cases p

private def kleinJFun (w : Wedge2Space 4) (p : UpperPairs 4) : ℝ :=
  if p = p401 then w p423
  else if p = p402 then -w p413
  else if p = p403 then w p412
  else if p = p412 then w p403
  else if p = p413 then -w p402
  else w p401

/-- The Klein involution linear operator `J` on `∧² ℝ⁴` satisfying `⟪J u, u⟫ = 2 Q_Klein(u)`. -/
private noncomputable def kleinJ : Wedge2Space 4 →ₗ[ℝ] Wedge2Space 4 where
  toFun w := WithLp.toLp 2 (kleinJFun w)
  map_add' u v := by
    ext p
    rcases upperPairs_four_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kleinJFun, PiLp.add_apply] <;> ring
  map_smul' c u := by
    ext p
    rcases upperPairs_four_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [kleinJFun, PiLp.smul_apply]

private theorem kleinJ_apply_p401 (w : Wedge2Space 4) : kleinJ w p401 = w p423 := by
  simp [kleinJ, kleinJFun]

private theorem kleinJ_apply_p402 (w : Wedge2Space 4) : kleinJ w p402 = -w p413 := by
  simp [kleinJ, kleinJFun]

private theorem kleinJ_apply_p403 (w : Wedge2Space 4) : kleinJ w p403 = w p412 := by
  simp [kleinJ, kleinJFun]

private theorem kleinJ_apply_p412 (w : Wedge2Space 4) : kleinJ w p412 = w p403 := by
  simp [kleinJ, kleinJFun]

private theorem kleinJ_apply_p413 (w : Wedge2Space 4) : kleinJ w p413 = -w p402 := by
  simp [kleinJ, kleinJFun]

private theorem kleinJ_apply_p423 (w : Wedge2Space 4) : kleinJ w p423 = w p401 := by
  simp [kleinJ, kleinJFun]

private theorem sum_upperPairs_four {M : Type*} [AddCommMonoid M] (f : UpperPairs 4 → M) :
    ∑ p : UpperPairs 4, f p =
      f p401 + f p402 + f p403 + f p412 + f p413 + f p423 := by
  rw [univ_upperPairs_four]
  have hp401 : p401 ∉ ({p402, p403, p412, p413, p423} : Finset (UpperPairs 4)) := by
    simp [UpperPairs.ext_iff]
  have hp402 : p402 ∉ ({p403, p412, p413, p423} : Finset (UpperPairs 4)) := by
    simp [UpperPairs.ext_iff]
  have hp403 : p403 ∉ ({p412, p413, p423} : Finset (UpperPairs 4)) := by
    simp [UpperPairs.ext_iff]
  have hp412 : p412 ∉ ({p413, p423} : Finset (UpperPairs 4)) := by
    simp [UpperPairs.ext_iff]
  have hp413 : p413 ∉ ({p423} : Finset (UpperPairs 4)) := by
    simp [UpperPairs.ext_iff]
  rw [Finset.sum_insert hp401, Finset.sum_insert hp402, Finset.sum_insert hp403,
    Finset.sum_insert hp412, Finset.sum_insert hp413, Finset.sum_singleton]
  simp only [add_assoc]

private theorem kleinJ_norm (w : Wedge2Space 4) : ‖kleinJ w‖ = ‖w‖ := by
  have hsq : ‖kleinJ w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply, sum_upperPairs_four, sum_upperPairs_four]
    simp only [RCLike.inner_apply, conj_trivial, kleinJ_apply_p401, kleinJ_apply_p402,
      kleinJ_apply_p403, kleinJ_apply_p412, kleinJ_apply_p413, kleinJ_apply_p423]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem kleinJ_symm (u v : Wedge2Space 4) : ⟪kleinJ u, v⟫_ℝ = ⟪u, kleinJ v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, sum_upperPairs_four, sum_upperPairs_four]
  simp only [RCLike.inner_apply, conj_trivial, kleinJ_apply_p401, kleinJ_apply_p402,
    kleinJ_apply_p403, kleinJ_apply_p412, kleinJ_apply_p413, kleinJ_apply_p423]
  ring

/-- Symmetric Klein bilinear pairing `⟪kleinJ u, v⟫_ℝ` on `Wedge2Space 4`. -/
@[expose] noncomputable def kleinB (u v : Wedge2Space 4) : ℝ :=
  u ⟨2, 3, by decide⟩ * v ⟨0, 1, by decide⟩ - u ⟨1, 3, by decide⟩ * v ⟨0, 2, by decide⟩ +
    u ⟨1, 2, by decide⟩ * v ⟨0, 3, by decide⟩ + u ⟨0, 3, by decide⟩ * v ⟨1, 2, by decide⟩ -
    u ⟨0, 2, by decide⟩ * v ⟨1, 3, by decide⟩ + u ⟨0, 1, by decide⟩ * v ⟨2, 3, by decide⟩

private theorem kleinB_eq_inner_kleinJ (u v : Wedge2Space 4) :
    kleinB u v = ⟪kleinJ u, v⟫_ℝ := by
  rw [PiLp.inner_apply, sum_upperPairs_four]
  simp only [RCLike.inner_apply, conj_trivial, kleinJ_apply_p401, kleinJ_apply_p402,
    kleinJ_apply_p403, kleinJ_apply_p412, kleinJ_apply_p413, kleinJ_apply_p423, kleinB,
    p401, p402, p403, p412, p413, p423]
  ring

/-- Scaling the left argument of `kleinB`. -/
theorem kleinB_smul_left (c : ℝ) (u v : Wedge2Space 4) :
    kleinB (c • u) v = c * kleinB u v := by
  simp [kleinB_eq_inner_kleinJ, map_smul, real_inner_smul_left]

/-- Plücker quadratic form `(1 / 2) * kleinB w w` on `Wedge2Space 4`. -/
@[expose] noncomputable def kleinQ (w : Wedge2Space 4) : ℝ := (1 / 2) * kleinB w w

/-- Cauchy–Schwarz upper bound `|kleinQ w| ≤ (1 / 2) * ‖w‖ ^ 2`. -/
theorem abs_kleinQ_le (w : Wedge2Space 4) : |kleinQ w| ≤ (1 / 2) * ‖w‖ ^ 2 := by
  rw [kleinQ, kleinB_eq_inner_kleinJ, abs_mul, abs_of_nonneg (by positivity)]
  have hcs := abs_real_inner_le_norm (kleinJ w) w
  rw [kleinJ_norm, ← sq] at hcs
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem vec4_zero {α : Type*} (x₀ x₁ x₂ x₃ : α) : ![x₀, x₁, x₂, x₃] 0 = x₀ := rfl
private theorem vec4_one {α : Type*} (x₀ x₁ x₂ x₃ : α) : ![x₀, x₁, x₂, x₃] 1 = x₁ := rfl
private theorem vec4_two {α : Type*} (x₀ x₁ x₂ x₃ : α) : ![x₀, x₁, x₂, x₃] 2 = x₂ := rfl
private theorem vec4_three {α : Type*} (x₀ x₁ x₂ x₃ : α) : ![x₀, x₁, x₂, x₃] 3 = x₃ := rfl

private theorem toMatrix4_col (e : OrthonormalBasis (Fin 4) ℝ E) (f : Fin 4 → E) (r c : Fin 4) :
    e.toBasis.toMatrix f r c = e.repr (f c) r := by
  rw [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]

private theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (Fin.succAbove 0)).det
        - A 0 1 * (A.submatrix Fin.succ (Fin.succAbove 1)).det
        + A 0 2 * (A.submatrix Fin.succ (Fin.succAbove 2)).det
        - A 0 3 * (A.submatrix Fin.succ (Fin.succAbove 3)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq]
  have hpow3 : (-1 : R) ^ (3 : Fin 4).val = -1 := by
    change (-1 : R) ^ (3 : ℕ) = -1
    norm_num
  rw [hpow3]
  ring

private theorem kleinB_wedgeVec_eq_det (e : OrthonormalBasis (Fin 4) ℝ E) (u₁ v₁ u₂ v₂ : E) :
    kleinB (wedgeVec e u₁ v₁) (wedgeVec e u₂ v₂) =
      (e.toBasis.toMatrix ![u₁, v₁, u₂, v₂]).det := by
  rw [kleinB_eq_inner_kleinJ, PiLp.inner_apply, sum_upperPairs_four]
  simp only [RCLike.inner_apply, conj_trivial, kleinJ_apply_p401, kleinJ_apply_p402,
    kleinJ_apply_p403, kleinJ_apply_p412, kleinJ_apply_p413, kleinJ_apply_p423]
  change (wedgeVec e u₂ v₂ p401 * wedgeVec e u₁ v₁ p423 +
      wedgeVec e u₂ v₂ p402 * -wedgeVec e u₁ v₁ p413 +
      wedgeVec e u₂ v₂ p403 * wedgeVec e u₁ v₁ p412 +
      wedgeVec e u₂ v₂ p412 * wedgeVec e u₁ v₁ p403 +
      wedgeVec e u₂ v₂ p413 * -wedgeVec e u₁ v₁ p402 +
      wedgeVec e u₂ v₂ p423 * wedgeVec e u₁ v₁ p401) = _
  simp only [wedgeVec_apply]
  rw [det_fin_four, Matrix.det_fin_three, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, toMatrix4_col,
    vec4_zero, vec4_one, vec4_two, vec4_three]
  norm_num [Fin.succAbove]
  ring

private def kleinBInt (c₁ c₂ : UpperPairs 4 → ℤ) : ℤ :=
  c₁ p401 * c₂ p423 + c₁ p423 * c₂ p401 - c₁ p402 * c₂ p413 -
    c₁ p413 * c₂ p402 + c₁ p403 * c₂ p412 + c₁ p412 * c₂ p403

private def kleinQInt (c : UpperPairs 4 → ℤ) : ℤ :=
  c p401 * c p423 - c p402 * c p413 + c p403 * c p412

private theorem det_submatrix_dup (M : Matrix (Fin 4) (Fin 4) ℝ) {idx : Fin 4 → Fin 4}
    {a b : Fin 4} (hab : a ≠ b) (heq : idx a = idx b) :
    (M.submatrix id idx).det = 0 :=
  Matrix.det_zero_of_column_eq hab fun r => by simp [Matrix.submatrix_apply, heq]

private def perm4 (f g : Fin 4 → Fin 4) (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 4) :=
  ⟨f, g, hl, hr⟩

private theorem det_submatrix_perm4_val (M : Matrix (Fin 4) (Fin 4) ℝ)
    (f g : Fin 4 → Fin 4) (hl : ∀ x, g (f x) = x) (hr : ∀ x, f (g x) = x) {ε : ℤ}
    (hs : (Equiv.Perm.sign (perm4 f g hl hr) : ℤ) = ε) :
    (M.submatrix id f).det = M.det * (ε : ℝ) := by
  have h := Matrix.det_permute' (perm4 f g hl hr) M
  change (M.submatrix id f).det = (Equiv.Perm.sign (perm4 f g hl hr) : ℝ) * M.det at h
  rw [h, mul_comm]
  congr 1
  exact_mod_cast hs

private theorem kleinB_wedgeBasis_pair (e : OrthonormalBasis (Fin 4) ℝ E) (f : Fin 4 → E)
    (p q : UpperPairs 4) :
    kleinB (wedgeBasis e f p) (wedgeBasis e f q) =
      (e.toBasis.toMatrix f).det *
        if p = p401 ∧ q = p423 ∨ p = p423 ∧ q = p401 ∨ p = p403 ∧ q = p412 ∨ p = p412 ∧ q = p403
        then (1 : ℝ)
        else if p = p402 ∧ q = p413 ∨ p = p413 ∧ q = p402 then (-1 : ℝ) else 0 := by
  rw [wedgeBasis_apply, wedgeBasis_apply, kleinB_wedgeVec_eq_det]
  let idx : Fin 4 → Fin 4 := ![p.fst, p.snd, q.fst, q.snd]
  have hsub : e.toBasis.toMatrix ![f p.fst, f p.snd, f q.fst, f q.snd] =
      (e.toBasis.toMatrix f).submatrix id idx := by
    ext r c
    rw [Matrix.submatrix_apply, id_eq, toMatrix4_col, toMatrix4_col]
    fin_cases c <;> rfl
  rw [hsub]
  rcases upperPairs_four_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases upperPairs_four_cases q with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [p401, p402, p403, p412, p413, p423, UpperPairs.ext_iff, idx]
  all_goals
    try
      first
      | (rw [det_submatrix_dup _ (by decide : (0 : Fin 4) ≠ 2) rfl]
         simp)
      | (rw [det_submatrix_dup _ (by decide : (0 : Fin 4) ≠ 3) rfl]
         simp)
      | (rw [det_submatrix_dup _ (by decide : (1 : Fin 4) ≠ 2) rfl]
         simp)
      | (rw [det_submatrix_dup _ (by decide : (1 : Fin 4) ≠ 3) rfl]
         simp)
  · simpa using det_submatrix_perm4_val _ ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) (by decide : _ = (1 : ℤ))
  · simpa using det_submatrix_perm4_val _ ![0, 2, 1, 3] ![0, 2, 1, 3]
      (by decide) (by decide) (by decide : _ = (-1 : ℤ))
  · simpa using det_submatrix_perm4_val _ ![0, 3, 1, 2] ![0, 2, 3, 1]
      (by decide) (by decide) (by decide : _ = (1 : ℤ))
  · simpa using det_submatrix_perm4_val _ ![1, 2, 0, 3] ![2, 0, 1, 3]
      (by decide) (by decide) (by decide : _ = (1 : ℤ))
  · simpa using det_submatrix_perm4_val _ ![1, 3, 0, 2] ![2, 0, 3, 1]
      (by decide) (by decide) (by decide : _ = (-1 : ℤ))
  · simpa using det_submatrix_perm4_val _ ![2, 3, 0, 1] ![2, 3, 0, 1]
      (by decide) (by decide) (by decide : _ = (1 : ℤ))

private theorem kleinB_wedgeBasis_sum (e : OrthonormalBasis (Fin 4) ℝ E) (f : Fin 4 → E)
    (c₁ c₂ : UpperPairs 4 → ℤ) :
    kleinB (∑ p, c₁ p • wedgeBasis e f p) (∑ q, c₂ q • wedgeBasis e f q) =
      (e.toBasis.toMatrix f).det * (kleinBInt c₁ c₂ : ℝ) := by
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  rw [kleinB_eq_inner_kleinJ, map_sum, sum_inner]
  have hterm (p q : UpperPairs 4) : ⟪kleinJ (wedgeBasis e f p), wedgeBasis e f q⟫_ℝ =
      kleinB (wedgeBasis e f p) (wedgeBasis e f q) := (kleinB_eq_inner_kleinJ _ _).symm
  simp_rw [map_smul, inner_sum, real_inner_smul_left, real_inner_smul_right, hterm,
    kleinB_wedgeBasis_pair, sum_upperPairs_four, kleinBInt, UpperPairs.ext_iff, Fin.ext_iff]
  norm_num
  ring

private theorem kleinQ_wedgeBasis_sum (e : OrthonormalBasis (Fin 4) ℝ E) (f : Fin 4 → E)
    (c : UpperPairs 4 → ℤ) :
    kleinQ (∑ p, c p • wedgeBasis e f p) = (e.toBasis.toMatrix f).det * (kleinQInt c : ℝ) := by
  rw [kleinQ, kleinB_wedgeBasis_sum]
  simp only [kleinBInt, kleinQInt, Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring

end KleinInvolution

/-! ### 2. Saturated basis extension, determinant multiplication, and Plücker decomposability -/

section SaturatedDecomposable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem lattice_toMatrix_det_ne_zero [FiniteDimensional ℝ E] {a : ℕ}
    (e : OrthonormalBasis (Fin a) ℝ E) {N : Submodule ℤ E} [DiscreteTopology N]
    (b : Basis (Fin a) ℤ N) :
    (e.toBasis.toMatrix (fun i => (b i : E))).det ≠ 0 := by
  rw [← abs_ne_zero, lattice_toMatrix_det_eq_latticeDet e b]
  exact (latticeDet_pos N).ne'

private theorem finrank_lattice_four [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 4) ℝ E)
    (N : Submodule ℤ E) [DiscreteTopology N] [IsZLattice ℝ N] : finrank ℤ N = 4 :=
  (ZLattice.rank ℝ N).trans ((finrank_eq_card_basis e.toBasis).trans (Fintype.card_fin 4))

omit [InnerProductSpace ℝ E] in
private theorem span_pair_le_span_four {N S : Submodule ℤ E} {s : Fin 4 → E}
    (hs_sp : Submodule.span ℤ (Set.range s) = N)
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S) : S ≤ N := by
  rw [← hS_sp, ← hs_sp]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => by fin_cases i <;> simp)

private theorem linearIndependent_pair_of_four {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) :
    LinearIndependent ℝ ![s 0, s 1] := by
  have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 4) := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  exact (funext fun i => by fin_cases i <;> rfl : s ∘ ![0, 1] = ![s 0, s 1]) ▸
    hs_li.comp ![0, 1] hinj

private theorem wedge2Lattice_eq_span_of_span (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s)
    (hs_sp : Submodule.span ℤ (Set.range s) = N) :
    let bN : Basis (Fin 4) ℤ N :=
      (Basis.span (hs_li.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hs_sp)
    (fun i => (bN i : E)) = s ∧
      wedge2Lattice e N = Submodule.span ℤ (Set.range (wedgeBasis e s)) := by
  intro bN
  have hbN : (fun i => (bN i : E)) = s := funext fun i => by simp [bN]
  exact ⟨hbN, by rw [wedge2Lattice_eq_span_wedgeBasis e bN, hbN]⟩

private theorem linearIndependent_pair_of_wedgeVec_ne_zero {a : ℕ}
    (e : OrthonormalBasis (Fin a) ℝ E) {u v : E} (huv : wedgeVec e u v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : wedgeVec e (c 0 • u + c 1 • v) v = 0 := by
    have hs := Fin.sum_univ_two (fun j => c j • ![u, v] j)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    rw [← hs, hc, wedgeVec_zero_left]
  have h1 : wedgeVec e u (c 0 • u + c 1 • v) = 0 := by
    have hs := Fin.sum_univ_two (fun j => c j • ![u, v] j)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hs
    rw [← hs, hc, wedgeVec_zero_right]
  rw [wedgeVec_add_left, wedgeVec_smul_left, wedgeVec_smul_left, wedgeVec_self, smul_zero,
    add_zero, smul_eq_zero] at h0
  rw [wedgeVec_add_right, wedgeVec_smul_right, wedgeVec_smul_right, wedgeVec_self, smul_zero,
    zero_add, smul_eq_zero] at h1
  fin_cases i
  · exact h0.resolve_right huv
  · exact h1.resolve_right huv

/-- For `ℝ`-linearly independent `u, v`, the determinant of `span ℤ {u, v}` equals `‖u ∧ v‖`. -/
theorem latticeDet_pair_eq_norm_wedgeVec {a : ℕ} (e : OrthonormalBasis (Fin a) ℝ E)
    {u v : E} (hli : LinearIndependent ℝ ![u, v]) :
    latticeDet (Submodule.span ℤ (Set.range ![u, v])) = ‖wedgeVec e u v‖ := by
  let L := Submodule.span ℤ (Set.range ![u, v])
  have : DiscreteTopology L := discreteTopology_span_int hli
  let b : Basis (Fin 2) ℤ L := Basis.span (hli.restrict_scalars' ℤ)
  have hb (i : Fin 2) : (b i : E) = ![u, v] i := Basis.coe_span_apply (hli.restrict_scalars' ℤ) i
  have hdet_gram : (Matrix.gram ℝ fun i => (b i : E)).det = ‖wedgeVec e u v‖ ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, hb, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← real_inner_self_eq_norm_sq, inner_wedgeVec_wedgeVec]
  rw [latticeDet_eq_sqrt_det_gram b, hdet_gram, Real.sqrt_sq (norm_nonneg _)]

private def upperPairs4EquivPluecker :
    UpperPairs 4 ≃ Cslib.Algebra.PBWAndGrassmannPlucker.PlueckerIdx 4 2 where
  toFun p := ⟨![p.fst, p.snd], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [p.lt]⟩
  invFun p := ⟨p.val 0, p.val 1, p.property (by decide)⟩
  left_inv _ := rfl
  right_inv p := Subtype.ext (funext fun i => by fin_cases i <;> rfl)

private theorem rat_matrix_clear_den (M : Matrix (Fin 2) (Fin 4) ℚ) :
    ∃ (d₀ d₁ : ℤ) (A : Fin 2 → Fin 4 → ℤ), 0 < d₀ ∧ 0 < d₁ ∧
      (∀ j : Fin 4, (A 0 j : ℚ) = (d₀ : ℚ) * M 0 j) ∧
      (∀ j : Fin 4, (A 1 j : ℚ) = (d₁ : ℚ) * M 1 j) := by
  let d₀ : ℤ := ∏ j : Fin 4, ((M 0 j).den : ℤ)
  let d₁ : ℤ := ∏ j : Fin 4, ((M 1 j).den : ℤ)
  let A : Fin 2 → Fin 4 → ℤ := fun r j =>
    (M r j).num * ∏ k ∈ Finset.univ.erase j, ((M r k).den : ℤ)
  refine ⟨d₀, d₁, A, Finset.prod_pos fun _ _ => Int.natCast_pos.mpr (Rat.pos _),
    Finset.prod_pos fun _ _ => Int.natCast_pos.mpr (Rat.pos _), fun j => ?_, fun j => ?_⟩
  · simp only [A, d₀, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num, mul_assoc, Finset.mul_prod_erase Finset.univ
      (fun k => ((M 0 k).den : ℚ)) (Finset.mem_univ j), mul_comm]
  · simp only [A, d₁, Int.cast_mul, Int.cast_prod, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num, mul_assoc, Finset.mul_prod_erase Finset.univ
      (fun k => ((M 1 k).den : ℚ)) (Finset.mem_univ j), mul_comm]

private theorem wedgeVec_linearComb4 (e : OrthonormalBasis (Fin 4) ℝ E)
    (b : Fin 4 → E) (a₀ a₁ : Fin 4 → ℤ) :
    wedgeVec e (∑ j, a₀ j • b j) (∑ j, a₁ j • b j) =
      ∑ p : UpperPairs 4, (a₀ p.fst * a₁ p.snd - a₀ p.snd * a₁ p.fst) • wedgeBasis e b p := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, univ_upperPairs_four]
  rw [Finset.sum_insert (by simp [UpperPairs.ext_iff]),
    Finset.sum_insert (by simp [UpperPairs.ext_iff]),
    Finset.sum_insert (by simp [UpperPairs.ext_iff]),
    Finset.sum_insert (by simp [UpperPairs.ext_iff]),
    Finset.sum_insert (by simp [UpperPairs.ext_iff]), Finset.sum_singleton]
  ext q
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  simp only [wedgeVec_apply, wedgeBasis_apply, map_add, map_smul, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul]
  rcases upperPairs_four_cases q with rfl | rfl | rfl | rfl | rfl | rfl <;> ring

private theorem decomposable_rat_lift (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} (b : Basis (Fin 4) ℤ N)
    {c : UpperPairs 4 → ℤ} (hc : c ≠ 0) (hk : kleinQInt c = 0) :
    ∃ (x y : E) (α β : ℤ), x ∈ N ∧ y ∈ N ∧ α ≠ 0 ∧ β ≠ 0 ∧
      α • wedgeVec e x y = β • ∑ p, c p • wedgeBasis e (fun i => (b i : E)) p := by
  open Cslib.Algebra.PBWAndGrassmannPlucker in
  let cQ : PlueckerIdx 4 2 → ℚ := fun I => (c (upperPairs4EquivPluecker.symm I) : ℚ)
  have hcQ_ne : cQ ≠ 0 := fun h0 => hc <| funext fun p => by
    simpa [cQ] using congrFun h0 (upperPairs4EquivPluecker p)
  have hkQ : kleinQuadric cQ = 0 := by
    have hinv (a b : Fin 4) (hab : a < b) :
        cQ (plueckerPair4 a b hab) = (c ⟨a, b, hab⟩ : ℚ) := by
      have heq : upperPairs4EquivPluecker ⟨a, b, hab⟩ = plueckerPair4 a b hab :=
        Subtype.ext (funext fun i => by fin_cases i <;> rfl)
      rw [← heq]
      simp [cQ]
    rw [kleinQuadric, hinv 0 1 (by decide), hinv 2 3 (by decide), hinv 0 2 (by decide),
      hinv 1 3 (by decide), hinv 0 3 (by decide), hinv 1 2 (by decide)]
    exact_mod_cast hk
  obtain ⟨t, M, ht0, _, hcQ_eq⟩ := (klein_quadric_g24_decomposable_iff hcQ_ne).mpr hkQ
  obtain ⟨d₀, d₁, A, hd₀_pos, hd₁_pos, hA0, hA1⟩ := rat_matrix_clear_den M
  refine ⟨∑ j, A 0 j • (b j : E), ∑ j, A 1 j • (b j : E), t.num, d₀ * d₁ * (t.den : ℤ),
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).property,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).property,
    Rat.num_ne_zero.mpr ht0,
    mul_ne_zero (mul_ne_zero hd₀_pos.ne' hd₁_pos.ne') (Int.natCast_ne_zero.mpr t.den_nz), ?_⟩
  rw [wedgeVec_linearComb4 e (fun i => (b i : E)) (A 0) (A 1), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  have hm := congrFun hcQ_eq (upperPairs4EquivPluecker p)
  simp only [Pi.smul_apply, smul_eq_mul, plueckerMinorVec, Matrix.det_fin_two,
    Matrix.submatrix_apply, id_eq] at hm
  have hp0 : (upperPairs4EquivPluecker p).val 0 = p.fst := rfl
  have hp1 : (upperPairs4EquivPluecker p).val 1 = p.snd := rfl
  rw [hp0, hp1] at hm
  have hq_id : (t.num : ℚ) * ((A 0 p.fst : ℚ) * (A 1 p.snd : ℚ) -
      (A 0 p.snd : ℚ) * (A 1 p.fst : ℚ)) = (d₀ * d₁ * (t.den : ℤ) * c p : ℤ) := by
    rw [hA0, hA1, hA0, hA1, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      show (c p : ℚ) = cQ (upperPairs4EquivPluecker p) by simp [cQ], hm, ← Rat.mul_den_eq_num t]
    ring
  exact_mod_cast hq_id

private theorem wedge2Lattice_mem_span_basis01 (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = N)
    {w : Wedge2Space 4} (hwN : w ∈ wedge2Lattice e N)
    (hw_sp : w ∈ Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4))) :
    ∃ m : ℤ, w = m • wedgeVec e (s 0) (s 1) := by
  obtain ⟨hbN, hspW⟩ := wedge2Lattice_eq_span_of_span e hs_li hs_sp
  let bN : Basis (Fin 4) ℤ N :=
    (Basis.span (hs_li.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hs_sp)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspW ▸ hwN)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw_sp
  have hW_li : LinearIndependent ℝ (wedgeBasis e s) :=
    hbN ▸ wedgeBasis_linearIndependent_real e bN
  have hcomb0 :
      ∑ p : UpperPairs 4, ((c p : ℝ) - if p = p401 then r else 0) • wedgeBasis e s p = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hEq : ∑ x : UpperPairs 4, (c x : ℝ) • wedgeBasis e s x = r • wedgeBasis e s p401 := by
      simpa only [← Int.cast_smul_eq_zsmul ℝ, wedgeBasis_apply] using hc.trans hr.symm
    exact sub_eq_zero.mpr hEq
  have hcoeff := (Fintype.linearIndependent_iff.mp hW_li) _ hcomb0
  refine ⟨c p401, ?_⟩
  rw [← hc, Finset.sum_eq_single p401 (fun p _ hp => by
      have h0 : (c p : ℝ) = 0 := by simpa [hp] using hcoeff p
      rw [Int.cast_eq_zero.mp h0, zero_smul])
    (fun hp => absurd (Finset.mem_univ p401) hp), wedgeBasis_apply]

private theorem decomposable_of_pair [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {w : Wedge2Space 4} (hwN : w ∈ wedge2Lattice e N) (hw0 : w ≠ 0)
    {x y : E} {α β : ℤ} (hxN : x ∈ N) (hyN : y ∈ N) (hβ0 : β ≠ 0)
    (hxy_eq : α • wedgeVec e x y = β • w) :
    ∃ (S : Submodule ℤ E) (s : Fin 4 → E) (m : ℤ),
      IsSaturated S N ∧ LinearIndependent ℝ s ∧ Submodule.span ℤ (Set.range s) = N ∧
      Submodule.span ℤ (Set.range ![s 0, s 1]) = S ∧ finrank ℤ S = 2 ∧
      m ≠ 0 ∧ w = m • wedgeVec e (s 0) (s 1) := by
  have hwxy_ne : wedgeVec e x y ≠ 0 := fun h0 => by
    have hβr : (β : ℝ) • w = 0 := by
      simpa only [h0, smul_zero, ← Int.cast_smul_eq_zsmul ℝ] using hxy_eq.symm
    exact hw0 ((smul_eq_zero.mp hβr).resolve_left (Int.cast_ne_zero.mpr hβ0))
  have hli_xy := linearIndependent_pair_of_wedgeVec_ne_zero e hwxy_ne
  let S := N ⊓ (Submodule.span ℝ ({x, y} : Set E)).restrictScalars ℤ
  have hSN : IsSaturated S N := isSaturated_inf N _
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hSN.left
  have hS_span : Submodule.span ℝ (S : Set E) = Submodule.span ℝ ({x, y} : Set E) :=
    le_antisymm (Submodule.span_le.mpr fun _ hz => hz.right) (Submodule.span_le.mpr fun z hz => by
      rcases hz with rfl | rfl <;>
        exact Submodule.subset_span ⟨‹_›, Submodule.subset_span (by simp)⟩)
  have hS_rk : finrank ℤ S = 2 := by
    have hset : ({x, y} : Set E) = Set.range ![x, y] := by ext z; simp [or_comm]
    rw [finrank_eq_finrank_span S, hS_span, hset, finrank_span_eq_card hli_xy, Fintype.card_fin]
  let bS := (Module.finBasis ℤ S).reindex (finCongr hS_rk)
  let sS : Fin 2 → E := fun i => (bS i : E)
  have hsS_sp : Submodule.span ℤ (Set.range sS) = S := span_int_eq_of_basis bS
  obtain ⟨k₂, sQ, hk₂, hs_li, hs_sp, -, -⟩ := exists_basis_extend_of_isSaturated hSN sS
    (linearIndependent_coe_of_discrete bS) hsS_sp
  obtain rfl : k₂ = 2 := by have := finrank_lattice_four e N; omega
  let s : Fin 4 → E := Fin.append sS sQ
  have hs_range : Set.range ![s 0, s 1] = Set.range sS := by
    ext z; simp only [Set.mem_range, Fin.exists_fin_two, s, Fin.append]; rfl
  have hw_sp : w ∈ Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4)) := by
    have h1 : (β : ℝ) • w = (α : ℝ) • wedgeVec e x y := by
      simpa only [← Int.cast_smul_eq_zsmul ℝ] using hxy_eq.symm
    have hw_eq : w = ((β : ℝ)⁻¹ * (α : ℝ)) • wedgeVec e x y := by
      rw [← one_smul ℝ w, ← inv_mul_cancel₀ (Int.cast_ne_zero.mpr hβ0), mul_smul, h1, smul_smul]
    exact hw_eq ▸ Submodule.smul_mem _ _ (wedge_mem_span_of_mem_span_two e (s 0) (s 1) x y
      (by rw [← Submodule.span_span_of_tower ℤ ℝ, hs_range, hsS_sp]
          exact Submodule.subset_span ⟨hxN, Submodule.subset_span (by simp)⟩)
      (by rw [← Submodule.span_span_of_tower ℤ ℝ, hs_range, hsS_sp]
          exact Submodule.subset_span ⟨hyN, Submodule.subset_span (by simp)⟩))
  obtain ⟨m, hw_fin⟩ := wedge2Lattice_mem_span_basis01 e hs_li hs_sp hwN hw_sp
  exact ⟨S, s, m, hSN, hs_li, hs_sp, hs_range ▸ hsS_sp, hS_rk,
    fun h => hw0 (by rw [hw_fin, h, zero_smul]), hw_fin⟩

private theorem exists_wedgeBasis_coords_of_mem [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E) {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {w : Wedge2Space 4} (hwN : w ∈ wedge2Lattice e N) :
    ∃ (b : Basis (Fin 4) ℤ N) (c : UpperPairs 4 → ℤ),
      w = ∑ p, c p • wedgeBasis e (fun i => (b i : E)) p := by
  let b := (Module.finBasis ℤ N).reindex (finCongr (finrank_lattice_four e N))
  let bW := wedgeBasisInt e b
  let c : UpperPairs 4 → ℤ := bW.repr ⟨w, hwN⟩
  refine ⟨b, c, ?_⟩
  have hs := congrArg (wedge2Lattice e N).subtype (bW.sum_repr ⟨w, hwN⟩).symm
  simpa only [Submodule.coe_subtype, map_sum, map_zsmul, bW, wedgeBasisInt_coe] using hs

/-- In a full-rank rank-4 lattice `N`, every nonzero `w ∈ wedge2Lattice e N` with `kleinQ w = 0`
is an integer multiple `m • wedgeVec e (s 0) (s 1)` for a saturated rank-2 sublattice `S ≤ N`
and extended `ℤ`-basis `s` of `N`. -/
theorem decomposable_of_kleinQ_eq_zero [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {w : Wedge2Space 4} (hwN : w ∈ wedge2Lattice e N) (hw0 : w ≠ 0) (hk : kleinQ w = 0) :
    ∃ (S : Submodule ℤ E) (s : Fin 4 → E) (m : ℤ),
      IsSaturated S N ∧ LinearIndependent ℝ s ∧ Submodule.span ℤ (Set.range s) = N ∧
      Submodule.span ℤ (Set.range ![s 0, s 1]) = S ∧ finrank ℤ S = 2 ∧
      m ≠ 0 ∧ w = m • wedgeVec e (s 0) (s 1) := by
  obtain ⟨b, c, hw_eq⟩ := exists_wedgeBasis_coords_of_mem e hwN
  have hc_ne : c ≠ 0 := fun h0 => hw0 (by rw [hw_eq]; simp [h0])
  have hk_int : kleinQInt c = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp (by
    simpa only [← hw_eq, hk] using
      (kleinQ_wedgeBasis_sum e (fun i => (b i : E)) c).symm)).resolve_left
    (lattice_toMatrix_det_ne_zero e b))
  obtain ⟨x, y, α, β, hxN, hyN, _, hβ0, hxy_eq⟩ := decomposable_rat_lift e b hc_ne hk_int
  rw [← hw_eq] at hxy_eq
  exact decomposable_of_pair e hwN hw0 hxN hyN hβ0 hxy_eq

end SaturatedDecomposable

/-! ### 3. Hadamard bound for `kleinB` and cross-tensor orthogonal projection -/

section HadamardAndTensorCross

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `w ∈ wedge2Lattice e N` has `kleinQ w ≠ 0`, then `latticeDet N ≤ |kleinQ w|`. -/
theorem abs_kleinQ_mem_ge_latticeDet [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {w : Wedge2Space 4} (hwN : w ∈ wedge2Lattice e N) (hk : kleinQ w ≠ 0) :
    latticeDet N ≤ |kleinQ w| := by
  obtain ⟨bN, c, hw⟩ := exists_wedgeBasis_coords_of_mem e hwN
  rw [hw, kleinQ_wedgeBasis_sum] at hk ⊢
  have hkq : kleinQInt c ≠ 0 := fun h0 => hk (by rw [h0, Int.cast_zero, mul_zero])
  rw [abs_mul, lattice_toMatrix_det_eq_latticeDet e bN]
  exact le_mul_of_one_le_right (latticeDet_nonneg N) (by exact_mod_cast Int.one_le_abs hkq)

private theorem abs_det_kleinB_orthonormal_le {k : ℕ} (w : Fin k → Wedge2Space 4)
    (horth : ∀ i j, ⟪w i, w j⟫_ℝ = if i = j then 1 else 0) :
    |(Matrix.of fun i j => kleinB (w i) (w j)).det| ≤ 1 := by
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => kleinB (w i) (w j)
  let p : Fin k → Wedge2Space 4 := fun j => ∑ i, A i j • w i
  have hw : Orthonormal ℝ w := orthonormal_iff_ite.mpr horth
  have hgram : Matrix.gram ℝ p = Aᵀ * A := by
    ext j l
    simp only [Matrix.gram_apply, p, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, horth, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro m _ hmi
      rw [ite_eq_right_iff.mpr fun h => absurd h hmi, mul_zero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsq : A.det ^ 2 ≤ 1 := by
    have hdet : A.det ^ 2 = ∏ j, ‖gramSchmidt ℝ p j‖ ^ 2 := by
      rw [sq]
      nth_rw 1 [← Matrix.det_transpose A]
      rw [← Matrix.det_mul, ← hgram, det_gram_eq_prod_norm_gramSchmidt_sq]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [hdet]
    refine Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun j _ => ?_
    have hp_gs : ‖gramSchmidt ℝ p j‖ ^ 2 ≤ ‖p j‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_gramSchmidt_le ℝ p j) 2
    have hbes := hw.sum_inner_products_le (s := Finset.univ) (kleinJ (w j))
    have hp_sq : ‖p j‖ ^ 2 = ∑ i, ‖⟪w i, kleinJ (w j)⟫_ℝ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [p, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, horth,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show A i j = ⟪w i, kleinJ (w j)⟫_ℝ from
        (kleinB_eq_inner_kleinJ (w i) (w j)).trans (kleinJ_symm _ _), sq]
    rw [kleinJ_norm, ← real_inner_self_eq_norm_sq, horth j j] at hbes
    simp only [↓reduceIte] at hbes
    exact hp_gs.trans (hp_sq ▸ hbes)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Hadamard determinant bound `|det (kleinB (uᵢ, uⱼ))| ≤ (∏ ‖gramSchmidt ℝ u i‖)^2`. -/
theorem hadamard_kleinB_gram {k : ℕ} (u : Fin k → Wedge2Space 4) :
    |(Matrix.of fun i j => kleinB (u i) (u j)).det| ≤ (∏ i, ‖gramSchmidt ℝ u i‖) ^ 2 := by
  by_cases hli : LinearIndependent ℝ u
  swap
  · obtain ⟨c, hc, hc0⟩ := Fintype.not_linearIndependent_iff.mp hli
    have hmul : (Matrix.of fun i j => kleinB (u i) (u j)) *ᵥ c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, kleinB_eq_inner_kleinJ]
      have h0 : ∑ j, c j • u j = 0 := hc
      simpa only [inner_sum, real_inner_smul_right, mul_comm, inner_zero_right] using
        congrArg (fun z => ⟪kleinJ (u i), z⟫_ℝ) h0
    have hdet0 : (Matrix.of fun i j => kleinB (u i) (u j)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, fun h => by
        obtain ⟨i, hi⟩ := hc0
        exact hi (congrFun h i), hmul⟩
    rw [hdet0, abs_zero]
    positivity
  let gs := gramSchmidt ℝ u
  have hgs_ne (i : Fin k) : gs i ≠ 0 := gramSchmidt_ne_zero i hli
  let w : Fin k → Wedge2Space 4 := fun i => (‖gs i‖)⁻¹ • gs i
  have horth (i j : Fin k) : ⟪w i, w j⟫_ℝ = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [w, real_inner_self_eq_norm_sq, ↓reduceIte, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hgs_ne i)), one_pow]
    · dsimp only [w]
      rw [real_inner_smul_left, real_inner_smul_right, gramSchmidt_orthogonal ℝ u hij,
        mul_zero, mul_zero, ite_eq_right_iff.mpr fun h => absurd h hij]
  let R : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (if i < j then gramSchmidtCoeff ℝ u j i else if i = j then 1 else 0) * ‖gs i‖
  have hu (j : Fin k) : u j = ∑ i, R i j • w i := by
    have hsplit (i : Fin k) : R i j • w i =
        (if i ∈ Finset.Iio j then gramSchmidtCoeff ℝ u j i • gs i else 0) +
          (if i = j then gs j else 0) := by
      have hmul : ‖gs i‖ * (‖gs i‖)⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hgs_ne i))
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [R, w, hlt, hlt.ne, Finset.mem_Iio, smul_smul, mul_assoc, hmul]
      · simp [R, w, smul_smul, hmul]
      · simp [R, not_lt_of_gt hgt, hgt.ne']
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    simpa [add_comm] using gramSchmidt_add_sum_coeff u j
  have hR_tri : R.IsUpperTriangular := by
    intro i j hji
    dsimp only [id_eq] at hji
    simp [R, not_lt_of_gt hji, hji.ne']
  have hR_det : R.det = ∏ i, ‖gs i‖ := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    exact Finset.prod_congr rfl fun i _ => by simp [R]
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => kleinB (w i) (w j)
  have hG : (Matrix.of fun j l => kleinB (u j) (u l)) = Rᵀ * A * R := by
    ext j l
    simp only [Matrix.of_apply, hu, kleinB_eq_inner_kleinJ, map_sum, sum_inner, inner_sum, map_smul,
      real_inner_smul_left, real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, A]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hR_det, abs_mul, abs_mul,
    mul_right_comm, ← sq, abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (abs_det_kleinB_orthonormal_le w horth)

/-- For any `ℤ`-basis `bU` of `U`, `|det (kleinB (bUᵢ, bUⱼ))| ≤ latticeDet U ^ 2`. -/
theorem abs_det_kleinB_basis_le_latticeDet_sq {k : ℕ}
    {U : Submodule ℤ (Wedge2Space 4)} (bU : Basis (Fin k) ℤ U) :
    |(Matrix.of fun i j => kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)).det| ≤
      latticeDet U ^ 2 := by
  rw [latticeDet_eq_prod_norm_gramSchmidt bU]
  exact hadamard_kleinB_gram (fun i => (bU i : Wedge2Space 4))

private theorem exists_kleinB_gram_int [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E) {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e N)
    {k : ℕ} (bU : Basis (Fin k) ℤ U) :
    let bN := (Module.finBasis ℤ N).reindex (finCongr (finrank_lattice_four e N))
    let M := e.toBasis.toMatrix (fun i => (bN i : E))
    ∃ c : Fin k → UpperPairs 4 → ℤ,
      (∀ i, (bU i : Wedge2Space 4) = ∑ p, c i p • wedgeBasis e (fun j => (bN j : E)) p) ∧
      (Matrix.of fun i j => kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)).det =
        M.det ^ k * ((Matrix.of fun i j => kleinBInt (c i) (c j)).det : ℝ) := by
  let bN := (Module.finBasis ℤ N).reindex (finCongr (finrank_lattice_four e N))
  let bW := wedgeBasisInt e bN
  let c : Fin k → UpperPairs 4 → ℤ := fun i =>
    bW.repr ⟨(bU i : Wedge2Space 4), hU (bU i).property⟩
  let M := e.toBasis.toMatrix (fun i => (bN i : E))
  have hcol (i : Fin k) :
      (bU i : Wedge2Space 4) = ∑ p, c i p • wedgeBasis e (fun j => (bN j : E)) p := by
    have hs := congrArg (wedge2Lattice e N).subtype
      (bW.sum_repr ⟨(bU i : Wedge2Space 4), hU (bU i).property⟩).symm
    simpa only [Submodule.coe_subtype, map_sum, map_zsmul, bW, wedgeBasisInt_coe] using hs
  let Gint : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => kleinBInt (c i) (c j)
  let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)
  have hG : G = M.det • Gint.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [G, Gint, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    rw [hcol i, hcol j, kleinB_wedgeBasis_sum]
  refine ⟨c, hcol, ?_⟩
  change G.det = M.det ^ k * (Gint.det : ℝ)
  rw [hG, Matrix.det_smul, Fintype.card_fin]
  congr 1
  exact ((Int.castRingHom ℝ).map_det Gint).symm

/-- When the `kleinB`-Gram determinant on a `ℤ`-basis of `U ≤ ∧² N` is nonzero,
`latticeDet N ^ k ≤ latticeDet U ^ 2`. -/
theorem det_kleinB_basis_ge_of_ne_zero [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E) {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e N) {k : ℕ} (bU : Basis (Fin k) ℤ U)
    (hdet : (Matrix.of fun i j =>
      kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)).det ≠ 0) :
    latticeDet N ^ k ≤ latticeDet U ^ 2 := by
  let bN := (Module.finBasis ℤ N).reindex (finCongr (finrank_lattice_four e N))
  let M := e.toBasis.toMatrix (fun i => (bN i : E))
  let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)
  obtain ⟨c, _, hdet_eq⟩ := exists_kleinB_gram_int e hU bU
  let Gint : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => kleinBInt (c i) (c j)
  have hGint_ne : Gint.det ≠ 0 := by
    intro h0
    apply hdet
    change G.det = 0
    rw [hdet_eq, show (Matrix.of fun i j => kleinBInt (c i) (c j)) = Gint from rfl, h0,
      Int.cast_zero, mul_zero]
  have hone : (1 : ℝ) ≤ |(Gint.det : ℝ)| := by exact_mod_cast Int.one_le_abs hGint_ne
  calc latticeDet N ^ k = |M.det| ^ k := by rw [lattice_toMatrix_det_eq_latticeDet e bN]
    _ = |M.det| ^ k * 1 := (mul_one _).symm
    _ ≤ |M.det| ^ k * |(Gint.det : ℝ)| := mul_le_mul_of_nonneg_left hone (by positivity)
    _ = |G.det| := by rw [hdet_eq, abs_mul, abs_pow]
    _ ≤ latticeDet U ^ 2 := abs_det_kleinB_basis_le_latticeDet_sq bU

private theorem kleinB_null_combo (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} (bN : Basis (Fin 4) ℤ N) {U : Submodule ℤ (Wedge2Space 4)}
    {k : ℕ} (bU : Basis (Fin k) ℤ U) (c : Fin k → UpperPairs 4 → ℤ)
    (hcol : ∀ i, (bU i : Wedge2Space 4) = ∑ p, c i p • wedgeBasis e (fun j => (bN j : E)) p)
    {z : Fin k → ℤ} (hz_mul : (Matrix.of fun i j => kleinBInt (c i) (c j)) *ᵥ z = 0)
    (j : Fin k) :
    kleinB (∑ i, z i • (bU i : Wedge2Space 4)) (bU j : Wedge2Space 4) = 0 := by
  let M := e.toBasis.toMatrix (fun i => (bN i : E))
  have hrow0 : (∑ i, kleinBInt (c j) (c i) * z i : ℤ) = 0 := congrFun hz_mul j
  simp only [kleinB_eq_inner_kleinJ, map_sum, sum_inner]
  have hterm (i : Fin k) : ⟪kleinJ (z i • (bU i : Wedge2Space 4)), (bU j : Wedge2Space 4)⟫_ℝ =
      M.det * ((kleinBInt (c j) (c i) * z i : ℤ) : ℝ) := by
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ← kleinB_eq_inner_kleinJ]
    rw [show kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4) =
      kleinB (bU j : Wedge2Space 4) (bU i : Wedge2Space 4) from
      by rw [kleinB_eq_inner_kleinJ, kleinB_eq_inner_kleinJ, kleinJ_symm, real_inner_comm],
      hcol j, hcol i, kleinB_wedgeBasis_sum, Int.cast_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, ← Int.cast_sum, hrow0,
    Int.cast_zero, mul_zero]

/-- When the `kleinB`-Gram determinant on a `ℤ`-basis of `U ≤ ∧² N` vanishes, there exists a
nonzero `w₀ ∈ U` with `kleinQ w₀ = 0` that is `kleinB`-orthogonal to all of `U`. -/
theorem exists_null_int_of_kleinB_det_eq_zero [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E) {N : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e N) {k : ℕ} (bU : Basis (Fin k) ℤ U)
    (hdet : (Matrix.of fun i j =>
      kleinB (bU i : Wedge2Space 4) (bU j : Wedge2Space 4)).det = 0) :
    ∃ w₀ ∈ U, w₀ ≠ 0 ∧ kleinQ w₀ = 0 ∧ ∀ u ∈ U, kleinB w₀ u = 0 := by
  let bN := (Module.finBasis ℤ N).reindex (finCongr (finrank_lattice_four e N))
  let M := e.toBasis.toMatrix (fun i => (bN i : E))
  obtain ⟨c, hcol, hdet_eq⟩ := exists_kleinB_gram_int e hU bU
  let Gint : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => kleinBInt (c i) (c j)
  have hGint_det : Gint.det = 0 := by
    rw [hdet] at hdet_eq
    have hM0 : M.det ^ k ≠ 0 := pow_ne_zero k (lattice_toMatrix_det_ne_zero e bN)
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hdet_eq.symm).resolve_left hM0)
  obtain ⟨z, hz_ne, hz_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hGint_det
  have hstep := kleinB_null_combo e bN bU c hcol hz_mul
  refine ⟨∑ i, z i • (bU i : Wedge2Space 4),
    U.sum_mem fun i _ => U.smul_mem (z i) (bU i).property, ?_, ?_, ?_⟩
  · intro h0
    apply hz_ne
    ext i
    have hsum : ∑ j, z j • bU j = 0 := Subtype.ext (by simpa [Submodule.coe_sum] using h0)
    exact (Fintype.linearIndependent_iff.mp bU.linearIndependent) z hsum i
  · let w₀ := ∑ i, z i • (bU i : Wedge2Space 4)
    rw [kleinQ, kleinB_eq_inner_kleinJ, inner_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ← kleinB_eq_inner_kleinJ, hstep j,
      mul_zero]
  · intro u hu
    let w₀ := ∑ i, z i • (bU i : Wedge2Space 4)
    have hu_eq : u = ∑ j, bU.repr ⟨u, hu⟩ j • (bU j : Wedge2Space 4) := by
      have hs := congrArg U.subtype (bU.sum_repr ⟨u, hu⟩).symm
      simp only [map_sum, map_zsmul, Submodule.coe_subtype] at hs
      exact hs
    rw [kleinB_eq_inner_kleinJ, hu_eq, inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ← kleinB_eq_inner_kleinJ, hstep j,
      mul_zero]

private theorem inner_tensorWedgeLift {a : ℕ} (e : OrthonormalBasis (Fin a) ℝ E)
    {S Q : Submodule ℝ E} (hQS : Q ≤ Sᗮ)
    (f : (S ⊗[ℝ] Q) →ₗ[ℝ] Wedge2Space a)
    (hf : ∀ x : S, ∀ y : Q, f (x ⊗ₜ[ℝ] y) = wedgeVec e x.val y.val)
    (u v : S ⊗[ℝ] Q) : ⟪f u, f v⟫_ℝ = ⟪u, v⟫_ℝ := by
  refine u.inductionOn ?_ fun u₁ u₂ hu hv => by
    rw [map_add, inner_add_left (𝕜 := ℝ), hu, hv]
    exact (inner_add_left (𝕜 := ℝ) u₁ u₂ v).symm
  intro x₁ y₁
  refine v.inductionOn ?_ fun v₁ v₂ hu hv => by
    rw [map_add, inner_add_right (𝕜 := ℝ), hu, hv]
    exact (inner_add_right (𝕜 := ℝ) (x₁ ⊗ₜ[ℝ] y₁) v₁ v₂).symm
  intro x₂ y₂
  rw [hf, hf, inner_wedgeVec_wedgeVec, TensorProduct.inner_tmul,
    (hQS y₂.property) x₁.val x₁.property,
    real_inner_comm x₂.val y₁.val, (hQS y₁.property) x₂.val x₂.property, mul_zero, sub_zero]
  rfl

/-- Isometric wedge-product embedding `(S ⊗[ℝ] Q) →ₗᵢ[ℝ] Wedge2Space a` when `Q ≤ Sᗮ`. -/
@[expose] noncomputable def tensorWedgeIsometry {a : ℕ} (e : OrthonormalBasis (Fin a) ℝ E)
    {S Q : Submodule ℝ E} (hQS : Q ≤ Sᗮ) : (S ⊗[ℝ] Q) →ₗᵢ[ℝ] Wedge2Space a where
  toLinearMap := TensorProduct.lift (LinearMap.mk₂ ℝ (fun x y => wedgeVec e x.val y.val)
    (fun _ _ _ => wedgeVec_add_left e _ _ _)
    (fun _ _ _ => wedgeVec_smul_left e _ _ _)
    (fun _ _ _ => wedgeVec_add_right e _ _ _)
    (fun _ _ _ => wedgeVec_smul_right e _ _ _))
  norm_map' x := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner x,
      inner_tensorWedgeLift e hQS _ (fun _ _ => by simp) x x]

/-- Image of a pure tensor `x ⊗ₜ y` under `tensorWedgeIsometry` is `x.val ∧ y.val`. -/
@[simp]
theorem tensorWedgeIsometry_tmul {a : ℕ} (e : OrthonormalBasis (Fin a) ℝ E)
    {S Q : Submodule ℝ E} (hQS : Q ≤ Sᗮ) (x : S) (y : Q) :
    tensorWedgeIsometry e hQS (x ⊗ₜ[ℝ] y) = wedgeVec e x.val y.val := by
  simp [tensorWedgeIsometry]

private theorem orthProj_wedge_pair [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 4) ℝ E)
    {s₀ s₁ : E} (S_sub : Submodule ℝ E) (hS_sub : S_sub = Submodule.span ℝ (Set.range ![s₀, s₁]))
    {x : E} (hx : x ∈ S_sub) (y : E) :
    let W₁ := Submodule.span ℝ ({wedgeVec e s₀ s₁} : Set (Wedge2Space 4))
    W₁ᗮ.starProjection (wedgeVec e x y) = wedgeVec e x (S_subᗮ.starProjection y) := by
  intro W₁
  have hs0 : s₀ ∈ S_sub := hS_sub ▸ Submodule.subset_span ⟨0, rfl⟩
  have hs1 : s₁ ∈ S_sub := hS_sub ▸ Submodule.subset_span ⟨1, rfl⟩
  have hdiff_mem : wedgeVec e x y - wedgeVec e x (S_subᗮ.starProjection y) ∈ W₁ :=
    neg_sub (wedgeVec e x (S_subᗮ.starProjection y)) (wedgeVec e x y) ▸
      Submodule.neg_mem _ (wedgeVec_starProjection_sub_mem e hS_sub hx y)
  have hproj0 : W₁ᗮ.starProjection (wedgeVec e x y - wedgeVec e x (S_subᗮ.starProjection y)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff W₁ᗮ).mpr (W₁.le_orthogonal_orthogonal hdiff_mem)
  have horth : wedgeVec e x (S_subᗮ.starProjection y) ∈ W₁ᗮ := by
    intro w hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [real_inner_smul_left, inner_wedgeVec_wedgeVec]
    have hmem : S_subᗮ.starProjection y ∈ S_subᗮ := Submodule.starProjection_apply_mem S_subᗮ y
    rw [hmem s₀ hs0, hmem s₁ hs1, mul_zero, zero_mul, sub_zero, mul_zero]
  rw [map_sub, sub_eq_zero] at hproj0
  exact hproj0.trans (Submodule.starProjection_eq_self_iff.mpr horth)

/-- Every vector in `∧² N` parallel to `s 0 ∧ s 1` belongs to `∧² S` and, if nonzero, has
norm at least `latticeDet S`. -/
theorem wedge2Lattice_pair_det_le (e : OrthonormalBasis (Fin 4) ℝ E)
    {N S : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = N)
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S) :
    ∀ w ∈ wedge2Lattice e N,
      w ∈ Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4)) →
      w ∈ wedge2Lattice e S ∧ (w ≠ 0 → latticeDet S ≤ ‖w‖) := by
  intro w hwN hw_sp
  obtain ⟨m, hcw⟩ := wedge2Lattice_mem_span_basis01 e hs_li hs_sp hwN hw_sp
  refine ⟨hcw ▸ Submodule.smul_mem _ m (wedgeVec_mem_wedge2Lattice e
    (hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩) (hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩)),
    fun hw0 => ?_⟩
  have hm0 : m ≠ 0 := fun h0 => hw0 (by rw [hcw, h0, zero_smul])
  have hone : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have hdetS : latticeDet S = ‖wedgeVec e (s 0) (s 1)‖ :=
    hS_sp ▸ latticeDet_pair_eq_norm_wedgeVec e (linearIndependent_pair_of_four hs_li)
  rw [hcw, ← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, hdetS]
  exact le_mul_of_one_le_left (norm_nonneg _) hone

private theorem rank_one_sublattice_wedge [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 4) ℝ E)
    {N S : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = N)
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S)
    {U : Submodule ℤ (Wedge2Space 4)} [DiscreteTopology U] (hU : U ≤ wedge2Lattice e N)
    (hv0 : ∃ m : ℤ, m ≠ 0 ∧ m • wedgeVec e (s 0) (s 1) ∈ U) :
    let W₁ := Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4))
    let U₁ := U ⊓ W₁.restrictScalars ℤ
    IsSaturated U₁ U ∧ finrank ℤ U₁ = 1 ∧ latticeDet S ≤ latticeDet U₁ := by
  intro W₁ U₁
  have : DiscreteTopology S :=
    DiscreteTopology.of_subset inferInstance (span_pair_le_span_four hs_sp hS_sp)
  have hw0 : wedgeVec e (s 0) (s 1) ≠ 0 := by
    have hpos : 0 < latticeDet S := latticeDet_pos S
    rwa [← hS_sp, latticeDet_pair_eq_norm_wedgeVec e (linearIndependent_pair_of_four hs_li),
      norm_pos_iff] at hpos
  have hU₁_sat : IsSaturated U₁ U := isSaturated_inf U W₁
  have : DiscreteTopology U₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have hU₁_ne : U₁ ≠ ⊥ := by
    obtain ⟨m, hm0, hmU⟩ := hv0
    intro hbot
    have hm1 : (m : ℝ) • wedgeVec e (s 0) (s 1) = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      exact (Submodule.mem_bot ℤ).mp (hbot ▸ ⟨hmU, Submodule.smul_mem _ m
        (Submodule.subset_span (Set.mem_singleton _))⟩)
    exact hw0 ((smul_eq_zero.mp hm1).resolve_left (Int.cast_ne_zero.mpr hm0))
  have hU₁_rk : finrank ℤ U₁ = 1 := by
    have hle1 : finrank ℤ U₁ ≤ 1 := by
      rw [finrank_eq_finrank_span U₁]
      exact (Submodule.finrank_mono (R := ℝ) (show Submodule.span ℝ (U₁ : Set (Wedge2Space 4)) ≤
          Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4)) from
        Submodule.span_le.mpr fun _ hx => hx.2)).trans (finrank_span_singleton hw0).le
    have hpos : 0 < finrank ℤ U₁ := finrank_pos_of_ne_bot hU₁_ne
    omega
  refine ⟨hU₁_sat, hU₁_rk, ?_⟩
  let bU₁ : Basis (Fin 1) ℤ U₁ := (Module.finBasis ℤ U₁).reindex (finCongr hU₁_rk)
  have hb0_ne : (bU₁ 0 : Wedge2Space 4) ≠ 0 := fun h => bU₁.ne_zero 0 (Subtype.ext h)
  rw [latticeDet_eq_norm_of_basis_one bU₁]
  exact (wedge2Lattice_pair_det_le e hs_li hs_sp hS_sp _ (hU (bU₁ 0).property.1)
    (bU₁ 0).property.2).2 hb0_ne

private theorem coeff_p423_eq_zero [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 4) ℝ E)
    {N : Submodule ℤ E} [DiscreteTopology N]
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = N)
    {u : Wedge2Space 4} (hu_v : kleinB (wedgeVec e (s 0) (s 1)) u = 0)
    (c : UpperPairs 4 → ℤ) (hc : ∑ p : UpperPairs 4, c p • wedgeBasis e s p = u) :
    c p423 = 0 := by
  let bN : Basis (Fin 4) ℤ N := (Basis.span (hs_li.restrict_scalars' ℤ)).map
    (LinearEquiv.ofEq _ _ hs_sp)
  have hbN : (fun i => (bN i : E)) = s := funext fun i => by simp [bN]
  let c₁ : UpperPairs 4 → ℤ := fun p => if p = p401 then 1 else 0
  have h1 : wedgeVec e (s 0) (s 1) = ∑ p, c₁ p • wedgeBasis e s p := by
    rw [sum_upperPairs_four]
    simp [c₁, wedgeBasis_apply, UpperPairs.ext_iff]
  have hkb : kleinB (wedgeVec e (s 0) (s 1)) u = (e.toBasis.toMatrix s).det * (c p423 : ℝ) := by
    rw [h1, ← hc, kleinB_wedgeBasis_sum]
    congr 1; simp [kleinBInt, c₁, UpperPairs.ext_iff]
  rw [hu_v] at hkb
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp hkb.symm).resolve_left
    (hbN ▸ lattice_toMatrix_det_ne_zero e bN))

private theorem quotientLattice_sub_tensorWedge [FiniteDimensional ℝ E]
    (e : OrthonormalBasis (Fin 4) ℝ E) {N S : Submodule ℤ E} [DiscreteTopology N]
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s) (hs_sp : Submodule.span ℤ (Set.range s) = N)
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S)
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e N)
    (hU_v : ∀ u ∈ U, kleinB (wedgeVec e (s 0) (s 1)) u = 0)
    (hv0 : ∃ m : ℤ, m ≠ 0 ∧ m • wedgeVec e (s 0) (s 1) ∈ U) :
    let S_sub := Submodule.span ℝ (S : Set E)
    let Q := quotientLattice S N
    let Q_sub := Submodule.span ℝ (Q : Set E)
    let W₁ := Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4))
    let U₁ := U ⊓ W₁.restrictScalars ℤ
    have hQS : Q_sub ≤ S_subᗮ := by
      dsimp only [Q_sub, Q]
      rw [span_quotientLattice (span_pair_le_span_four hs_sp hS_sp)]
      exact inf_le_right
    quotientLattice U₁ U ≤
      (tensorLattice (restrictToSpan S) (restrictToSpan Q)).map
        ((tensorWedgeIsometry e hQS).toLinearMap.restrictScalars ℤ) := by
  intro S_sub Q Q_sub W₁ U₁ hQS
  let φ := tensorWedgeIsometry e hQS
  have hS_sub : S_sub = Submodule.span ℝ (Set.range ![s 0, s 1]) := by
    dsimp only [S_sub]; rw [← hS_sp, Submodule.span_span_of_tower ℤ ℝ]
  obtain ⟨-, hspW⟩ := wedge2Lattice_eq_span_of_span e hs_li hs_sp
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspW ▸ hU hu)
  have hc423 : c p423 = 0 := coeff_p423_eq_zero e hs_li hs_sp (hU_v u hu) c hc
  have hs0 : s 0 ∈ S := hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩
  have hs1 : s 1 ∈ S := hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩
  have hs2 : S_subᗮ.starProjection (s 2) ∈ Q := ⟨s 2, hs_sp ▸ Submodule.subset_span ⟨2, rfl⟩, rfl⟩
  have hs3 : S_subᗮ.starProjection (s 3) ∈ Q := ⟨s 3, hs_sp ▸ Submodule.subset_span ⟨3, rfl⟩, rfl⟩
  let s'0 : S_sub := ⟨s 0, Submodule.subset_span hs0⟩
  let s'1 : S_sub := ⟨s 1, Submodule.subset_span hs1⟩
  let q'2 : Q_sub := ⟨S_subᗮ.starProjection (s 2), Submodule.subset_span hs2⟩
  let q'3 : Q_sub := ⟨S_subᗮ.starProjection (s 3), Submodule.subset_span hs3⟩
  let X : S_sub ⊗[ℝ] Q_sub := c p402 • (s'0 ⊗ₜ[ℝ] q'2) + c p403 • (s'0 ⊗ₜ[ℝ] q'3) +
    c p412 • (s'1 ⊗ₜ[ℝ] q'2) + c p413 • (s'1 ⊗ₜ[ℝ] q'3)
  refine ⟨X, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (tmul_mem_tensorLattice hs0 hs2))
      (Submodule.smul_mem _ _ (tmul_mem_tensorLattice hs0 hs3)))
      (Submodule.smul_mem _ _ (tmul_mem_tensorLattice hs1 hs2)))
      (Submodule.smul_mem _ _ (tmul_mem_tensorLattice hs1 hs3)), ?_⟩
  change φ X = (Submodule.span ℝ (U₁ : Set (Wedge2Space 4)))ᗮ.starProjection u
  rw [span_inf_span_singleton_eq hv0, ← hc, sum_upperPairs_four, hc423, zero_smul, add_zero]
  simp only [map_add, ← Int.cast_smul_eq_zsmul ℝ, map_smul]
  have hp01 : W₁ᗮ.starProjection (wedgeBasis e s p401) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.subset_span (Set.mem_singleton _))
  rw [hp01, smul_zero, zero_add, wedgeBasis_apply, wedgeBasis_apply, wedgeBasis_apply,
    wedgeBasis_apply, orthProj_wedge_pair e S_sub hS_sub s'0.property (s 2),
    orthProj_wedge_pair e S_sub hS_sub s'0.property (s 3),
    orthProj_wedge_pair e S_sub hS_sub s'1.property (s 2),
    orthProj_wedge_pair e S_sub hS_sub s'1.property (s 3)]
  dsimp only [X, φ, s'0, s'1, q'2, q'3]
  simp only [map_add, ← Int.cast_smul_eq_zsmul ℝ, map_smul, tensorWedgeIsometry_tmul]

/-- Cross-tensor decomposition of `U ≤ wedge2Lattice e N` relative to a rank-2 sublattice
`S ≤ N` when every `u ∈ U` is `kleinB`-orthogonal to `s 0 ∧ s 1`. -/
theorem wedgeCross_decomp [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 4) ℝ E)
    {N S : Submodule ℤ E} [DiscreteTopology N] [IsZLattice ℝ N]
    {s : Fin 4 → E} (hs_li : LinearIndependent ℝ s)
    (hs_sp : Submodule.span ℤ (Set.range s) = N)
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S)
    {U : Submodule ℤ (Wedge2Space 4)} (hU : U ≤ wedge2Lattice e N)
    (hU_v : ∀ u ∈ U, kleinB (wedgeVec e (s 0) (s 1)) u = 0)
    (hv0 : ∃ m : ℤ, m ≠ 0 ∧ m • wedgeVec e (s 0) (s 1) ∈ U) :
    let S_sub := Submodule.span ℝ (S : Set E)
    let Q := quotientLattice S N
    let Q_sub := Submodule.span ℝ (Q : Set E)
    let W₁ := Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4))
    let U₁ := U ⊓ W₁.restrictScalars ℤ
    have hQS : Q_sub ≤ S_subᗮ := by
      dsimp only [Q_sub, Q]
      rw [span_quotientLattice (span_pair_le_span_four hs_sp hS_sp)]
      exact inf_le_right
    let φ := tensorWedgeIsometry e hQS
    let Q_U := (quotientLattice U₁ U).comap (φ.toLinearMap.restrictScalars ℤ)
    IsSaturated U₁ U ∧ finrank ℤ U₁ = 1 ∧ latticeDet S ≤ latticeDet U₁ ∧
      Q_U ≤ tensorLattice (restrictToSpan S) (restrictToSpan Q) ∧
      Q_U.map (φ.toLinearMap.restrictScalars ℤ) = quotientLattice U₁ U ∧
      finrank ℤ Q_U + 1 = finrank ℤ U ∧
      latticeDet S * latticeDet Q_U ≤ latticeDet U := by
  intro S_sub Q Q_sub W₁ U₁ hQS φ Q_U
  have : DiscreteTopology U := DiscreteTopology.of_subset (discreteTopology_wedge2Lattice e N) hU
  have hSN_le := span_pair_le_span_four hs_sp hS_sp
  obtain ⟨hU₁_sat, hU₁_rk, hU₁_det⟩ :=
    rank_one_sublattice_wedge e hs_li hs_sp hS_sp hU hv0
  have hquot_sub : quotientLattice U₁ U ≤
      (tensorLattice (restrictToSpan S) (restrictToSpan Q)).map
        (φ.toLinearMap.restrictScalars ℤ) :=
    quotientLattice_sub_tensorWedge e hs_li hs_sp hS_sp hU hU_v hv0
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hSN_le
  have : DiscreteTopology Q := discreteTopology_quotientLattice hSN_le
  have : DiscreteTopology (restrictToSpan S) := discreteTopology_restrictToSpan S
  have : DiscreteTopology (restrictToSpan Q) := discreteTopology_restrictToSpan Q
  have : DiscreteTopology (tensorLattice (restrictToSpan S) (restrictToSpan Q)) :=
    discreteTopology_tensorLattice _ _
  have hφ_inj : Function.Injective (φ.toLinearMap.restrictScalars ℤ) := fun _ _ h => φ.injective h
  have hQU_map : Q_U.map (φ.toLinearMap.restrictScalars ℤ) = quotientLattice U₁ U :=
    Submodule.map_comap_eq_self fun _ hx => let ⟨y, _, hyx⟩ := hquot_sub hx; ⟨y, hyx⟩
  have hQU_le : Q_U ≤ tensorLattice (restrictToSpan S) (restrictToSpan Q) := fun _ hx =>
    let ⟨_, hy, hyx⟩ := hquot_sub hx; (hφ_inj hyx) ▸ hy
  have : DiscreteTopology Q_U := DiscreteTopology.of_subset inferInstance hQU_le
  have hQU_rk : finrank ℤ Q_U + 1 = finrank ℤ U := by
    have hadd := finrank_add_quotientLattice hU₁_sat.left
    rw [hU₁_rk, ← hQU_map, finrank_map_isometry φ Q_U] at hadd
    omega
  have hU_det : latticeDet S * latticeDet Q_U ≤ latticeDet U :=
    (latticeDet_eq_mul_of_isSaturated hU₁_sat).symm ▸
      (hQU_map ▸ (latticeDet_map_isometry φ Q_U).symm :
        latticeDet Q_U = latticeDet (quotientLattice U₁ U)) ▸
        mul_le_mul_of_nonneg_right hU₁_det (latticeDet_nonneg Q_U)
  exact ⟨hU₁_sat, hU₁_rk, hU₁_det, hQU_le, hQU_map, hQU_rk, hU_det⟩

private theorem kleinQ_add_smul_p401 (e : OrthonormalBasis (Fin 4) ℝ E) (s : Fin 4 → E)
    (c : UpperPairs 4 → ℤ) (hc401 : c p401 = 0) (hc423 : c p423 = 0) (r : ℝ) :
    kleinQ ((∑ p : UpperPairs 4, c p • wedgeBasis e s p) + r • wedgeVec e (s 0) (s 1)) =
      (e.toBasis.toMatrix s).det * (-(c p402 * c p413 - c p403 * c p412 : ℤ) : ℝ) := by
  let w := ∑ p : UpperPairs 4, c p • wedgeBasis e s p
  have hq_pair (u v : Wedge2Space 4) : kleinQ (u + v) = kleinQ u + kleinB u v + kleinQ v := by
    have hs1 : ⟪kleinJ v, u⟫_ℝ = ⟪kleinJ u, v⟫_ℝ :=
      (real_inner_comm _ _).trans (kleinJ_symm u v).symm
    simp only [kleinQ, kleinB_eq_inner_kleinJ, map_add, inner_add_left, inner_add_right, hs1]
    ring
  let c0 : UpperPairs 4 → ℤ := fun p => if p = p401 then 1 else 0
  have hs01 : wedgeVec e (s 0) (s 1) = ∑ p, c0 p • wedgeBasis e s p := by
    rw [sum_upperPairs_four]
    simp [c0, wedgeBasis_apply, UpperPairs.ext_iff]
  have hQ01 : kleinQ (wedgeVec e (s 0) (s 1)) = 0 := by
    rw [hs01, kleinQ_wedgeBasis_sum]
    simp [kleinQInt, c0, UpperPairs.ext_iff]
  have hB01 : kleinB w (wedgeVec e (s 0) (s 1)) = 0 := by
    rw [hs01, kleinB_wedgeBasis_sum]
    simp [kleinBInt, c0, hc423, UpperPairs.ext_iff]
  have hQ_smul : kleinQ (r • wedgeVec e (s 0) (s 1)) = 0 := by
    have hdiag : kleinB (wedgeVec e (s 0) (s 1)) (wedgeVec e (s 0) (s 1)) = 0 := by
      linarith [show kleinQ (wedgeVec e (s 0) (s 1)) =
        (1 / 2) * kleinB (wedgeVec e (s 0) (s 1)) (wedgeVec e (s 0) (s 1)) from rfl]
    rw [kleinQ, kleinB_eq_inner_kleinJ, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← kleinB_eq_inner_kleinJ, hdiag, mul_zero, mul_zero, mul_zero]
  rw [hq_pair, show kleinB w (r • wedgeVec e (s 0) (s 1)) =
      r * kleinB w (wedgeVec e (s 0) (s 1)) by simp [kleinB_eq_inner_kleinJ, inner_smul_right],
    hB01, mul_zero, add_zero, hQ_smul, add_zero, kleinQ_wedgeBasis_sum,
    show kleinQInt c = -(c p402 * c p413 - c p403 * c p412) by
      simp only [kleinQInt, hc401, hc423, mul_zero]
      ring, Int.cast_neg]

/-- Evaluation of the Klein quadric on an integer combination in `S ⊗ Q` via the `2 × 2`
coefficient determinant. -/
theorem kleinQ_tensorWedge_det [FiniteDimensional ℝ E] (e : OrthonormalBasis (Fin 4) ℝ E)
    {N S : Submodule ℤ E} {s : Fin 4 → E}
    (hs_sp : Submodule.span ℤ (Set.range s) = N)
    (hS_sp : Submodule.span ℤ (Set.range ![s 0, s 1]) = S)
    (A : Fin 2 → Fin 2 → ℤ) :
    let S_sub := Submodule.span ℝ (S : Set E)
    let Q := quotientLattice S N
    let Q_sub := Submodule.span ℝ (Q : Set E)
    have hQS : Q_sub ≤ S_subᗮ := by
      dsimp only [Q_sub, Q]
      rw [span_quotientLattice (span_pair_le_span_four hs_sp hS_sp)]
      exact inf_le_right
    let φ := tensorWedgeIsometry e hQS
    let s'0 : S_sub := ⟨s 0, Submodule.subset_span (hS_sp ▸ Submodule.subset_span ⟨0, rfl⟩)⟩
    let s'1 : S_sub := ⟨s 1, Submodule.subset_span (hS_sp ▸ Submodule.subset_span ⟨1, rfl⟩)⟩
    let q'2 : Q_sub := ⟨S_subᗮ.starProjection (s 2),
      Submodule.subset_span ⟨s 2, hs_sp ▸ Submodule.subset_span ⟨2, rfl⟩, rfl⟩⟩
    let q'3 : Q_sub := ⟨S_subᗮ.starProjection (s 3),
      Submodule.subset_span ⟨s 3, hs_sp ▸ Submodule.subset_span ⟨3, rfl⟩, rfl⟩⟩
    let X : S_sub ⊗[ℝ] Q_sub := A 0 0 • (s'0 ⊗ₜ[ℝ] q'2) + A 0 1 • (s'0 ⊗ₜ[ℝ] q'3) +
      A 1 0 • (s'1 ⊗ₜ[ℝ] q'2) + A 1 1 • (s'1 ⊗ₜ[ℝ] q'3)
    kleinQ (φ X) = -(e.toBasis.toMatrix s).det * ((A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℤ) : ℝ) := by
  intro S_sub Q Q_sub hQS φ s'0 s'1 q'2 q'3 X
  have hS_sub : S_sub = Submodule.span ℝ (Set.range ![s 0, s 1]) := by
    dsimp only [S_sub]; rw [← hS_sp, Submodule.span_span_of_tower ℤ ℝ]
  let wRaw := (A 0 0 : ℝ) • wedgeVec e (s 0) (s 2) + (A 0 1 : ℝ) • wedgeVec e (s 0) (s 3) +
    (A 1 0 : ℝ) • wedgeVec e (s 1) (s 2) + (A 1 1 : ℝ) • wedgeVec e (s 1) (s 3)
  have hdiff : φ X - wRaw ∈ Submodule.span ℝ ({wedgeVec e (s 0) (s 1)} : Set (Wedge2Space 4)) := by
    have hX : φ X - wRaw =
        (A 0 0 : ℝ) • (wedgeVec e (s 0) (S_subᗮ.starProjection (s 2)) - wedgeVec e (s 0) (s 2)) +
        (A 0 1 : ℝ) • (wedgeVec e (s 0) (S_subᗮ.starProjection (s 3)) - wedgeVec e (s 0) (s 3)) +
        (A 1 0 : ℝ) • (wedgeVec e (s 1) (S_subᗮ.starProjection (s 2)) - wedgeVec e (s 1) (s 2)) +
        (A 1 1 : ℝ) •
          (wedgeVec e (s 1) (S_subᗮ.starProjection (s 3)) - wedgeVec e (s 1) (s 3)) := by
      dsimp only [X, φ, s'0, s'1, q'2, q'3, wRaw]
      simp only [map_add, ← Int.cast_smul_eq_zsmul ℝ, map_smul, tensorWedgeIsometry_tmul]
      module
    rw [hX]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (wedgeVec_starProjection_sub_mem e hS_sub s'0.property (s 2)))
      (Submodule.smul_mem _ _ (wedgeVec_starProjection_sub_mem e hS_sub s'0.property (s 3))))
      (Submodule.smul_mem _ _ (wedgeVec_starProjection_sub_mem e hS_sub s'1.property (s 2))))
      (Submodule.smul_mem _ _ (wedgeVec_starProjection_sub_mem e hS_sub s'1.property (s 3)))
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hdiff
  let c : UpperPairs 4 → ℤ := fun p =>
    if p = p402 then A 0 0 else if p = p403 then A 0 1
    else if p = p412 then A 1 0 else if p = p413 then A 1 1 else 0
  have hwRaw_eq : wRaw = ∑ p : UpperPairs 4, c p • wedgeBasis e s p := by
    rw [sum_upperPairs_four]
    simp [wRaw, c, ← Int.cast_smul_eq_zsmul ℝ, wedgeBasis_apply, UpperPairs.ext_iff]
  have hφ_eq : φ X = (∑ p : UpperPairs 4, c p • wedgeBasis e s p) + r • wedgeVec e (s 0) (s 1) := by
    rw [← hwRaw_eq, hr]; abel
  rw [hφ_eq, kleinQ_add_smul_p401 e s c (by simp [c, UpperPairs.ext_iff])
    (by simp [c, UpperPairs.ext_iff]) r]
  simp [c, UpperPairs.ext_iff]; ring

end HadamardAndTensorCross

end Cslib.ForMathlib.ZLattice
