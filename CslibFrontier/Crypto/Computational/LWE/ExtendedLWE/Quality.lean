/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith

/-!
# Quality of secret vectors for `extLWE`

Existence-only quality predicates and binary-secret quality bound toward `#16720`, after
Section 4.2 (Definition 4.5 and Claim 4.6, p. 15) of Brakerski, Langlois, Peikert, Regev, and
Stehlé ([BrakerskiLangloisPeikertRegevStehle2013]), adapted from `anthropics/formal-math`
(`QL.Cited.BLPRS13.Extended`, commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`) to
`cslib-frontier`'s `singularValues` API. Consumed by the stacked `ExtendedLWE` reduction modules
(`Defs`, `EllipsoidTiling`, `RealReduction`, `UnifReduction`).

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.dropFirstCol`: submatrix formed by columns `1..m-1` of an
  `m × m` integer matrix `U`.
* `Cslib.Crypto.LWE.ExtendedLWE.IsQualityBasis`, `HasBasisQuality`: quality-`ξ` unimodular
  basis predicate and existential quality property (after BLPRS13 Definition 4.5, p. 15; vacuous
  in the singular-value bound when `m ≤ 1` and `ξ < 0`).

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.hasBasisQuality_binary`: `noncomputable` existence-only step
  toward `#16720` (after BLPRS13 Claim 4.6, p. 15; does not construct a computable basis `U`),
  proving every binary vector `z : Fin m → ℤ` (`z i ∈ {0, 1}`) has `HasBasisQuality z 2`.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.2 (Definition 4.5,
  Claim 4.6, p. 15 of arXiv:1306.0281v1).
-/

open scoped BigOperators Matrix

namespace Cslib.Crypto.LWE.ExtendedLWE

@[expose] public section

section Quality

/-- Submatrix consisting of columns `1..m-1` of `U : Matrix (Fin m) (Fin m) ℤ`. -/
def dropFirstCol {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin m) (Fin (m - 1)) ℤ :=
  fun i j => U i ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Unimodular basis quality predicate (after BLPRS13 Definition 4.5, p. 15): `U` is a
quality-`ξ` unimodular basis for `z : Fin m → ℤ` if `IsUnit U.det`, columns `1..m-1` of `U` are
orthogonal to `z`, and all singular values of `(dropFirstCol U).map Int.cast` are at most `ξ`. -/
def IsQualityBasis {m : ℕ} (z : Fin m → ℤ) (ξ : ℝ)
    (U : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  IsUnit U.det ∧
    (∀ j : Fin (m - 1), (∑ i : Fin m, z i * dropFirstCol U i j) = 0) ∧
    ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) k ≤ ξ

/-- Existential basis quality property (after BLPRS13 Definition 4.5, p. 15): `z : Fin m → ℤ`
has quality `ξ` if there exists `U : Matrix (Fin m) (Fin m) ℤ` satisfying
`IsQualityBasis z ξ U`. -/
def HasBasisQuality {m : ℕ} (z : Fin m → ℤ) (ξ : ℝ) : Prop :=
  ∃ U : Matrix (Fin m) (Fin m) ℤ, IsQualityBasis z ξ U

private noncomputable def binaryPivotEquiv1 {m : ℕ} (s : Finset (Fin m))
    (hcard : s.card + sᶜ.card = m) : ↥s ⊕ ↥sᶜ ≃ Fin m :=
  (s.equivFin.sumCongr sᶜ.equivFin).trans
    (finSumFinEquiv.trans (Fin.castOrderIso hcard).toEquiv)

private noncomputable def binaryPivotEquiv2 {m : ℕ} (s : Finset (Fin m)) :
    ↥s ⊕ ↥sᶜ ≃ Fin m :=
  ((Equiv.subtypeEquivRight fun _ => Iff.rfl).sumCongr
    (Equiv.subtypeEquivRight fun x => by simp)).trans (Equiv.Set.sumCompl (s : Set (Fin m)))

private noncomputable def binaryPivotPerm {m : ℕ} (z : Fin m → ℤ) : Equiv.Perm (Fin m) :=
  let s : Finset (Fin m) := Finset.univ.filter fun i => z i = 1
  have hcard : s.card + sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  (binaryPivotEquiv1 s hcard).symm.trans (binaryPivotEquiv2 s)

private theorem binaryPivotPerm_apply {m : ℕ} (z : Fin m → ℤ)
    (hz : ∀ i, z i ∈ ({0, 1} : Set ℤ)) (j : Fin m) :
    z (binaryPivotPerm z j) =
      if j.val < (Finset.univ.filter fun i : Fin m => z i = 1).card then 1 else 0 := by
  let s : Finset (Fin m) := Finset.univ.filter fun i => z i = 1
  have hcard : s.card + sᶜ.card = m := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  change z (binaryPivotEquiv2 s ((binaryPivotEquiv1 s hcard).symm j)) =
    if j.val < s.card then 1 else 0
  rcases h : (binaryPivotEquiv1 s hcard).symm j with a | b <;>
    have hj := (Equiv.symm_apply_eq _).mp h
  · have hval : j.val = (s.equivFin a).val := congrArg Fin.val hj
    rw [ite_eq_left (hval ▸ (s.equivFin a).isLt)]
    exact (Finset.mem_filter.mp a.property).2
  · have hval : j.val = s.card + (sᶜ.equivFin b).val := congrArg Fin.val hj
    rw [ite_eq_right (by omega)]
    exact (hz b.val).elim id fun h1 =>
      absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b.val, h1⟩) (Finset.mem_compl.mp b.property)

private def binaryCoreMatrix (m k : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => (if i = j then 1 else 0) -
    if h : i.val + 1 < m ∧ i.val + 1 < k then if j = ⟨i.val + 1, h.1⟩ then 1 else 0 else 0

private lemma binaryCoreMatrix_mulVec_norm_le (m k : ℕ) (w : EuclideanSpace ℝ (Fin m)) :
    ‖Matrix.toEuclideanLin ((binaryCoreMatrix m k).map Int.cast) w‖ ≤ 2 * ‖w‖ := by
  let wshift : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i : Fin m =>
    if h : i.val + 1 < m ∧ i.val + 1 < k then w ⟨i.val + 1, h.1⟩ else 0
  have hsub : Matrix.toEuclideanLin ((binaryCoreMatrix m k).map Int.cast) w = w - wshift := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      binaryCoreMatrix, PiLp.sub_apply, wshift]
    split_ifs <;> simp [sub_mul, Finset.sum_sub_distrib]
  have hshift_norm : ‖wshift‖ ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    cases m with
    | zero => simp
    | succ m' =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ,
        show ‖wshift (Fin.last m')‖ ^ 2 = 0 by simp [wshift], add_zero]
      refine (Finset.sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_left (sq_nonneg _))
      dsimp only [wshift]
      split_ifs <;> simp [Fin.succ, sq_nonneg]
  exact hsub ▸ (norm_sub_le w wshift).trans (by linarith)

/-- `noncomputable` existence-only step toward `#16720` (after BLPRS13 Claim 4.6, p. 15; does
not construct a computable basis `U`): every binary vector `z : Fin m → ℤ` (`z i ∈ {0, 1}`) has
basis quality `ξ = 2`. -/
theorem hasBasisQuality_binary {m : ℕ} (z : Fin m → ℤ) (hz : ∀ i, z i ∈ ({0, 1} : Set ℤ)) :
    HasBasisQuality z 2 := by
  classical
  let s := Finset.univ.filter fun i : Fin m => z i = 1
  let π := binaryPivotPerm z
  let B := binaryCoreMatrix m s.card
  let U : Matrix (Fin m) (Fin m) ℤ := B.submatrix π.symm id
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [Matrix.det_permute π.symm B,
      (Matrix.det_of_isUpperTriangular (M := B) fun i j (hij : j < i) => by
        grind [binaryCoreMatrix]).trans
        (Finset.prod_eq_one fun i _ => by grind [binaryCoreMatrix]), mul_one]
    exact Units.isUnit _
  · intro j
    let j1 : Fin m := ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩
    let j0 : Fin m := ⟨j.val, Nat.lt_of_succ_lt j1.isLt⟩
    rw [show (∑ i : Fin m, z i * dropFirstCol U i j) = ∑ i' : Fin m, z (π i') * B i' j1 from
      Fintype.sum_equiv π.symm _ _ fun i => by simp [U, dropFirstCol, B, π, j1]]
    have hshift (i' : Fin m) :
        (if h : i'.val + 1 < m ∧ i'.val + 1 < s.card then
          if j1 = ⟨i'.val + 1, h.1⟩ then (1 : ℤ) else 0 else 0) =
        if i' = j0 ∧ j1.val < s.card then 1 else 0 := by grind
    simp only [B, binaryCoreMatrix, hshift, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_and]
    rw [binaryPivotPerm_apply z hz j1, binaryPivotPerm_apply z hz j0]
    grind
  · refine (Cslib.ForMathlib.Matrix.norm_toEuclideanLin_le_iff_singularValues_le _).mp fun v => ?_
    cases m with
    | zero => simp [Subsingleton.elim (Matrix.toEuclideanLin _ v) 0]
    | succ m' =>
      let w : EuclideanSpace ℝ (Fin (m' + 1)) := WithLp.toLp 2 (Fin.cons 0 v)
      have hw : ‖w‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [w])
      have hnorm : ‖Matrix.toEuclideanLin ((dropFirstCol U).map Int.cast) v‖ =
          ‖Matrix.toEuclideanLin (B.map Int.cast) w‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Fintype.sum_equiv π.symm _ _ fun i => congrArg (‖·‖ ^ 2) ?_
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, w, U,
            dropFirstCol, Matrix.submatrix_apply, Matrix.map_apply, id_eq, WithLp.ofLp_toLp,
            Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
          rfl)
      exact hnorm.trans_le ((binaryCoreMatrix_mulVec_norm_le _ _ w).trans_eq (by rw [hw]))

end Quality

end

end Cslib.Crypto.LWE.ExtendedLWE
