/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Lie.Matrix
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.Algebra.Lie.Engel
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Engel's Theorem and Matrix Upper-Triangularization Helpers

This module establishes Engel's theorem for matrix Lie subalgebras over an arbitrary field `K`
(including positive characteristic), together with shared matrix conjugation and dimension helpers
used by Lie's theorem and Cartan's criteria.

## Main results

* `Cslib.Algebra.LieAndSl2.strictUpperTri`: strictly upper-triangular `n × n` matrices as a Lie
  subalgebra of `gl_n(K)`.
* `Cslib.Algebra.LieAndSl2.engel_strictUpperTri_sharp`: membership, nilpotency (`X ^ n = 0`),
  exact dimension `n(n - 1)/2`, and sharp nilpotency class `n - 1` for `strictUpperTri K n`.
* `Cslib.Algebra.LieAndSl2.engel_matrix_triangularization`: every matrix Lie subalgebra of
  nilpotent matrices over any field admits a common zero vector (for `1 ≤ n`), simultaneous strict
  upper-triangularization by `P : GL (Fin n) K`, dimension bound `≤ n(n - 1)/2`, and lower central
  series vanishing at step `n - 1`.

## Implementation notes

* The action of a matrix Lie subalgebra `L ≤ gl_n(K)` on column vectors is packaged via the
  dedicated type wrapper `MatVec K n := Fin n → K` so that its `LieModule K L` instance does not
  collide with ambient module structures on `Fin n → K`.
* Inductive triangularization factors through `exists_gl_col0_eq`, `conjLieEquiv`,
  `conj_col0_of_eigenvector`, `blockLiftGL`, and `submatrixSuccLieHom`, while shifted
  upper-triangular multiplication factors through `matrix_mul_vanish_of_shift`; all are exposed for
  reuse in Lie's theorem and Cartan's criteria.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-! ### Strictly upper-triangular matrices -/

/-- If `A i m = 0` for `m < i + a` and `B m j = 0` for `j < m + b`, then `(A * B) i j = 0`
whenever `j < i + (a + b)`. -/
lemma matrix_mul_vanish_of_shift {A B : Matrix (Fin n) (Fin n) K} {a b : ℕ}
    (hA : ∀ i m : Fin n, m.val < i.val + a → A i m = 0)
    (hB : ∀ m j : Fin n, j.val < m.val + b → B m j = 0)
    {i j : Fin n} (hij : j.val < i.val + (a + b)) :
    (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hm : m.val < i.val + a
  · rw [hA i m hm, zero_mul]
  · rw [hB m j (by omega), mul_zero]

/-- Strictly upper-triangular `n × n` matrices over `K` as a Lie subalgebra of `gl_n(K)`. -/
@[expose] def strictUpperTri (K : Type u) [Field K] (n : ℕ) :
    LieSubalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | ∀ i j : Fin n, j ≤ i → X i j = 0}
  add_mem' hx hy i j hij := by simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx i j hij := by simp only [Matrix.smul_apply, hx i j hij, smul_zero]
  lie_mem' {X Y} hX hY i j hij := by
    have hX' : ∀ r c : Fin n, c.val < r.val + 1 → X r c = 0 :=
      fun r c hrc => hX r c (Nat.le_of_lt_succ hrc)
    have hY' : ∀ r c : Fin n, c.val < r.val + 1 → Y r c = 0 :=
      fun r c hrc => hY r c (Nat.le_of_lt_succ hrc)
    have hij' : j.val < i.val + (1 + 1) := Nat.lt_of_le_of_lt hij (by omega)
    rw [Ring.lie_def, Matrix.sub_apply, matrix_mul_vanish_of_shift hX' hY' hij',
      matrix_mul_vanish_of_shift hY' hX' hij', sub_self]

/-! ### Matrix conjugation, block-lifting, and support dimension helpers -/

/-- Matrix powers commute with conjugation by `P : GL (Fin n) K`. -/
lemma matPow_conj (P : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    ((P⁻¹).val * X * P.val) ^ k = (P⁻¹).val * X ^ k * P.val := by
  have hPP : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
  have hPP' : (P⁻¹).val * P.val = 1 := congrArg Units.val (inv_mul_cancel P)
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one, hPP']
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P.val (P⁻¹).val, hPP, Matrix.one_mul]

private lemma isNilpotent_pow_card {X : Matrix (Fin n) (Fin n) K} (h : IsNilpotent X) :
    X ^ n = 0 := by
  let f : Module.End K (Fin n → K) := Matrix.toLinAlgEquiv' X
  have hch : f.charpoly = Polynomial.X ^ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      (h.map Matrix.toLinAlgEquiv').charpoly_eq_X_pow_finrank
  have hfn : f ^ n = 0 := by
    simpa only [hch, map_pow, Polynomial.aeval_X] using f.aeval_self_charpoly
  exact (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective (by rwa [map_pow, map_zero])

/-- Extend a nonzero vector `v : Fin (n + 1) → K` to an invertible matrix `P` whose column `0` is
`v`. -/
lemma exists_gl_col0_eq {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    ∃ P : Matrix.GeneralLinearGroup (Fin (n + 1)) K,
      P.val.mulVec (Pi.single 0 1) = v := by
  classical
  -- Choose a complement `W` to `K ∙ v` and build a linear automorphism sending `e₀ ↦ v`.
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ v)
  have hfin_W : Module.finrank K W = n := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton hv, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hadd
    omega
  let bW : Module.Basis (Fin n) K W := (Module.finBasis K W).reindex (finCongr hfin_W)
  let eSplit : (Fin (n + 1) → K) ≃ₗ[K] K × (Fin n → K) :=
    { toFun := fun f => (f 0, Fin.tail f)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => Fin.cons p.fst p.snd
      left_inv := Fin.cons_self_tail
      right_inv := fun ⟨_, _⟩ => by simp }
  let e : (Fin (n + 1) → K) ≃ₗ[K] (Fin (n + 1) → K) :=
    (eSplit.trans ((LinearEquiv.toSpanNonzeroSingleton K _ v hv).prodCongr bW.equivFun.symm)).trans
      (Submodule.prodEquivOfIsCompl (K ∙ v) W hW)
  let P : Matrix.GeneralLinearGroup (Fin (n + 1)) K :=
    ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]⟩
  refine ⟨P, ?_⟩
  rw [← Matrix.mulVecLin_apply, show P.val = LinearMap.toMatrix' e.toLinearMap from rfl,
    LinearMap.mulVecLin_toMatrix']
  have heSplit : eSplit (Pi.single 0 1) = (1, 0) := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · exact Pi.single_eq_same (M := fun _ => K) 0 1
    · exact Pi.single_eq_of_ne (M := fun _ => K) (Fin.succ_ne_zero j) 1
  simp [e, heSplit]

/-- Block-embed `M : Matrix (Fin n) (Fin n) K` as `diag(1, M)`. -/
private def blockLiftMat (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (1 : K) (fun _ => 0) j)
      (fun i' => Fin.cases (0 : K) (fun j' => M i' j') j) i

private lemma blockLiftMat_mul (A B : Matrix (Fin n) (Fin n) K) :
    blockLiftMat A * blockLiftMat B = blockLiftMat (A * B) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma blockLiftMat_one :
    blockLiftMat (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [blockLiftMat, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]

/-- Block-embed `Q : GL (Fin n) K` as `diag(1, Q) : GL (Fin (n + 1)) K`. -/
def blockLiftGL (Q : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) K where
  val := blockLiftMat Q.val
  inv := blockLiftMat (Q⁻¹).val
  val_inv := (blockLiftMat_mul Q.val (Q⁻¹).val).trans
    ((congrArg blockLiftMat (congrArg Units.val (mul_inv_cancel Q))).trans blockLiftMat_one)
  inv_val := (blockLiftMat_mul (Q⁻¹).val Q.val).trans
    ((congrArg blockLiftMat (congrArg Units.val (inv_mul_cancel Q))).trans blockLiftMat_one)

private lemma submatrix_succ_mul_of_col0_zero
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hX : ∀ i : Fin n, X i.succ 0 = 0) :
    (X * Y).submatrix Fin.succ Fin.succ =
      X.submatrix Fin.succ Fin.succ * Y.submatrix Fin.succ Fin.succ := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, hX, zero_mul, zero_add]

private lemma submatrix_succ_pow_of_col0_zero
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hX : ∀ i : Fin n, X i.succ 0 = 0) (k : ℕ) :
    (X ^ k).submatrix Fin.succ Fin.succ = (X.submatrix Fin.succ Fin.succ) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, Fin.succ_inj]
  | succ k ih =>
    rw [pow_succ', pow_succ', submatrix_succ_mul_of_col0_zero hX, ih]

private lemma blockLiftGL_conj_col0_and_sub
    (Q : Matrix.GeneralLinearGroup (Fin n) K) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ((∀ k : Fin n, X k.succ 0 = 0) →
      ∀ i : Fin n, ((blockLiftGL Q)⁻¹.val * X * (blockLiftGL Q).val) i.succ 0 = 0) ∧
    (X 0 0 = 0 → ((blockLiftGL Q)⁻¹.val * X * (blockLiftGL Q).val) 0 0 = 0) ∧
    (((blockLiftGL Q)⁻¹.val * X * (blockLiftGL Q).val).submatrix Fin.succ Fin.succ =
      (Q⁻¹).val * X.submatrix Fin.succ Fin.succ * Q.val) := by
  have hQinv : (blockLiftGL Q)⁻¹.val = blockLiftMat (Q⁻¹).val := rfl
  have hQval : (blockLiftGL Q).val = blockLiftMat Q.val := rfl
  rw [hQinv, hQval]
  refine ⟨fun hX i => ?_, fun h0 => ?_, ?_⟩
  · simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ, hX]
  · simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ, h0]
  · ext i j
    simp [blockLiftMat, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Every strictly upper-triangular `n × n` matrix satisfies `X ^ n = 0`. -/
lemma strictUpperTri_pow_eq_zero {X : Matrix (Fin n) (Fin n) K}
    (hX : X ∈ strictUpperTri K n) : X ^ n = 0 := by
  have hstep : ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (X ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      rw [pow_zero, Matrix.one_apply]
      exact ite_eq_right fun h => absurd (congrArg Fin.val h) (by omega)
    | succ k ih =>
      intro i j hij
      rw [pow_succ]
      exact matrix_mul_vanish_of_shift ih (fun m j hmj => hX m j (Nat.le_of_lt_succ hmj)) hij
  exact Matrix.ext fun i j => hstep n i j (by omega)

private lemma strictUpperTri_lowerCentral_vanish (k : ℕ) {X : strictUpperTri K n}
    (hX : X ∈ LieModule.lowerCentralSeries K (strictUpperTri K n) (strictUpperTri K n) k) :
    ∀ i j : Fin n, j.val < i.val + (k + 1) → X.val i j = 0 := by
  induction k generalizing X with
  | zero => exact fun i j hij => X.property i j (Nat.le_of_lt_succ hij)
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span] at hX
    refine Submodule.span_induction ?_ (fun _ _ _ => rfl) ?_ ?_ hX
    · rintro _ ⟨A, B, rfl⟩ i j hij
      have hA : ∀ r c : Fin n, c.val < r.val + 1 → A.val.val r c = 0 :=
        fun r c hrc => A.val.property r c (Nat.le_of_lt_succ hrc)
      rw [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply,
        matrix_mul_vanish_of_shift hA (ih B.property) (by omega),
        matrix_mul_vanish_of_shift (ih B.property) hA (by omega), sub_self]
    · intro A B _ _ hA hB i j hij
      have h : (A.val + B.val) i j = 0 := by
        simp only [Matrix.add_apply, hA i j hij, hB i j hij, add_zero]
      exact h
    · intro c A _ hA i j hij
      have h : (c • A.val) i j = 0 := by
        simp only [Matrix.smul_apply, hA i j hij, smul_zero]
      exact h

/-- Dimension of a matrix coordinate subspace cut out by entry-vanishing outside a support
predicate `P : Fin n → Fin n → Prop`. -/
lemma finrank_matrix_support (K : Type u) [Field K] {n : ℕ}
    (S : Submodule K (Matrix (Fin n) (Fin n) K)) (P : Fin n → Fin n → Prop)
    (hmem : ∀ X : Matrix (Fin n) (Fin n) K, X ∈ S ↔ ∀ i j : Fin n, ¬ P i j → X i j = 0) :
    Module.finrank K S =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        @decide (P p.fst p.snd) (Classical.propDecidable _)).card := by
  classical
  let idx := {p : Fin n × Fin n // P p.fst p.snd}
  let e : S ≃ₗ[K] (idx → K) :=
    { toFun := fun X p => X.val p.val.fst p.val.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨Matrix.of fun i j => if h : P i j then f ⟨(i, j), h⟩ else 0,
        (hmem _).mpr fun i j hij => by
          rw [Matrix.of_apply]
          exact dite_eq_right hij⟩
      left_inv := fun X => Subtype.ext (Matrix.ext fun i j => by
        dsimp only
        rw [Matrix.of_apply]
        by_cases h : P i j
        · exact dite_eq_left h
        · rw [dite_eq_right h, ((hmem X.val).mp X.property) i j h])
      right_inv := fun f => funext fun p => by
        dsimp only
        rw [Matrix.of_apply]
        exact dite_eq_left p.property }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
  congr 1

private lemma finrank_strictUpperTri (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (strictUpperTri K n) = n * (n - 1) / 2 := by
  refine (finrank_matrix_support K (strictUpperTri K n).toSubmodule (fun i j => i < j)
    fun _ => forall₂_congr fun _ _ => by simp only [not_lt]).trans ?_
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hsum : ∀ j : Fin n,
      ∑ i : Fin n, (if @decide (i < j) (Classical.propDecidable _) = true then 1 else 0) =
        j.val := fun j => by
    simp only [decide_eq_true_eq, ← Finset.card_filter, ← Fin.card_Iio]
    congr 1
    ext i
    simp
  simp only [hsum, Fin.sum_univ_eq_sum_range (fun m => m) n, Finset.sum_range_id]

private lemma strictUpperTri_single_mem {a b : Fin n} (hab : a < b) :
    Matrix.single a b (1 : K) ∈ strictUpperTri K n := fun i j hij => by
  simp only [Matrix.single, Matrix.of_apply]
  exact ite_eq_right fun ⟨ha, hb⟩ => absurd (hb ▸ ha ▸ hij) (not_le_of_gt hab)

private lemma strictUpperTri_single_mem_lowerCentralSeries (k : ℕ) (hk : k + 1 < n) :
    (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 1, hk⟩ (1 : K),
        strictUpperTri_single_mem (Fin.mk_lt_mk.mpr (Nat.succ_pos k))⟩ : strictUpperTri K n) ∈
      LieModule.lowerCentralSeries K (strictUpperTri K n) (strictUpperTri K n) k := by
  induction k with
  | zero =>
    rw [LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.mem_top _
  | succ k ih =>
    let step : strictUpperTri K n :=
      ⟨-Matrix.single (⟨k + 1, by omega⟩ : Fin n) ⟨k + 2, hk⟩ (1 : K),
        (strictUpperTri K n).neg_mem
          (strictUpperTri_single_mem (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1))))⟩
    have hbr : ⁅step,
        (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ (1 : K),
          strictUpperTri_single_mem (Fin.mk_lt_mk.mpr (Nat.succ_pos k))⟩ :
            strictUpperTri K n)⁆ =
        (⟨Matrix.single (⟨0, by omega⟩ : Fin n) ⟨k + 2, hk⟩ (1 : K),
          strictUpperTri_single_mem (Fin.mk_lt_mk.mpr (Nat.succ_pos (k + 1)))⟩ :
            strictUpperTri K n) := by
      apply Subtype.ext
      rw [LieSubalgebra.coe_bracket, Ring.lie_def]
      dsimp only [step]
      rw [neg_mul, mul_neg, sub_neg_eq_add,
        Matrix.single_mul_single_of_ne (1 : K) _ _ _ (by simp [Fin.ext_iff]),
        Matrix.single_mul_single_same, neg_zero, zero_add, one_mul]
    rw [← hbr, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top step) (ih (by omega))

/-- Sharpness of Engel's theorem on `strictUpperTri K n`: membership, nilpotency, exact dimension
`n(n - 1)/2`, and sharp lower central class `n - 1`. -/
theorem engel_strictUpperTri_sharp (K : Type u) [Field K] (n : ℕ) :
    (∀ X : Matrix (Fin n) (Fin n) K,
      X ∈ strictUpperTri K n ↔ ∀ i j : Fin n, j ≤ i → X i j = 0) ∧
    (∀ X ∈ strictUpperTri K n, X ^ n = 0) ∧
    Module.finrank K (strictUpperTri K n) = n * (n - 1) / 2 ∧
    (2 ≤ n →
      LieModule.lowerCentralSeries K (strictUpperTri K n) (strictUpperTri K n) (n - 2) ≠ ⊥) := by
  refine ⟨fun _ => Iff.rfl, fun X hX => strictUpperTri_pow_eq_zero hX,
    finrank_strictUpperTri K n, fun hn2 hbot => ?_⟩
  have hm := strictUpperTri_single_mem_lowerCentralSeries (K := K) (n := n) (n - 2) (by omega)
  rw [hbot, LieSubmodule.mem_bot] at hm
  have h0 := congrFun (congrFun (congrArg Subtype.val hm) ⟨0, by omega⟩) ⟨n - 2 + 1, by omega⟩
  simp only [Matrix.single, Matrix.of_apply, ZeroMemClass.coe_zero, Matrix.zero_apply,
    and_self, ↓reduceIte] at h0
  exact one_ne_zero h0

/-! ### Lie-module action on column vectors and Engel's theorem -/

/-- Conjugation `X ↦ P⁻¹ X P` as a Lie algebra equivalence on `n × n` matrices. -/
def conjLieEquiv (P : Matrix.GeneralLinearGroup (Fin n) K) :
    Matrix (Fin n) (Fin n) K ≃ₗ⁅K⁆ Matrix (Fin n) (Fin n) K :=
  (P.val.lieConj ⟨(P⁻¹).val, congrArg Units.val (inv_mul_cancel P),
    congrArg Units.val (mul_inv_cancel P)⟩).symm

/-- Explicit formula for `conjLieEquiv P X`. -/
lemma conjLieEquiv_apply (P : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin n) (Fin n) K) :
    conjLieEquiv P X = (P⁻¹).val * X * P.val := by
  have hinv : P.val⁻¹ = (P⁻¹).val :=
    Matrix.inv_eq_left_inv (congrArg Units.val (inv_mul_cancel P))
  simp only [conjLieEquiv, Matrix.lieConj_symm_apply, hinv]

/-- If `P` sends `e₀` to an eigenvector `v` of `X` with eigenvalue `c`, then `conjLieEquiv P X`
has `(0, 0)`-entry `c` and vanishes below the diagonal in column `0`. -/
lemma conj_col0_of_eigenvector {P : Matrix.GeneralLinearGroup (Fin (n + 1)) K}
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {v : Fin (n + 1) → K} {c : K}
    (hP : P.val.mulVec (Pi.single 0 1) = v) (hX : X.mulVec v = c • v) :
    (conjLieEquiv P X) 0 0 = c ∧ ∀ i : Fin n, (conjLieEquiv P X) i.succ 0 = 0 := by
  have hPP' : (P⁻¹).val * P.val = 1 := congrArg Units.val (inv_mul_cancel P)
  have hPinv : (P⁻¹).val.mulVec v = Pi.single 0 1 := by
    rw [← hP, Matrix.mulVec_mulVec, hPP', Matrix.one_mulVec]
  have hvec : (conjLieEquiv P X).mulVec (Pi.single 0 1) = c • Pi.single 0 1 := by
    rw [conjLieEquiv_apply, ← Matrix.mulVec_mulVec, hP, ← Matrix.mulVec_mulVec, hX,
      Matrix.mulVec_smul, hPinv]
  refine ⟨?_, fun i => ?_⟩
  · simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one] using congrFun hvec 0
  · simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply,
      Fin.succ_ne_zero, ↓reduceIte, smul_zero] using congrFun hvec i.succ

/-- Natural Lie module action of a matrix Lie subalgebra on `Fin n → K`. -/
@[expose] def MatVec (K : Type u) (n : ℕ) : Type u := Fin n → K

/-- Additive commutative group structure on `MatVec K n`, inherited from `Fin n → K`. -/
instance instAddCommGroupMatVec (K : Type u) [Field K] (n : ℕ) :
    AddCommGroup (MatVec K n) :=
  inferInstanceAs (AddCommGroup (Fin n → K))

/-- `K`-module structure on `MatVec K n`, inherited from `Fin n → K`. -/
instance instModuleMatVec (K : Type u) [Field K] (n : ℕ) :
    Module K (MatVec K n) :=
  inferInstanceAs (Module K (Fin n → K))

/-- Lie ring module action of a matrix Lie subalgebra `L` on `MatVec K n` by matrix-vector
multiplication. -/
instance instLieRingModuleMatSub (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieRingModule L (MatVec K n) where
  bracket x v := x.val.mulVec v
  add_lie x y v := Matrix.add_mulVec x.val y.val v
  lie_add x v w := Matrix.mulVec_add x.val v w
  leibniz_lie x y v := by
    let v' : Fin n → K := v
    have h : x.val.mulVec (y.val.mulVec v') =
        (x.val * y.val - y.val * x.val).mulVec v' + y.val.mulVec (x.val.mulVec v') := by
      simp only [Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      abel
    exact h

/-- `K`-linear Lie module action of a matrix Lie subalgebra `L` on `MatVec K n`. -/
instance instLieModuleMatSub (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieModule K L (MatVec K n) where
  smul_lie c x v := Matrix.smul_mulVec c x.val v
  lie_smul c x v := Matrix.mulVec_smul x.val c v

private lemma engel_common_zero_vec (hn : 1 ≤ n)
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K))
    (hnil : ∀ X ∈ L, IsNilpotent X) :
    ∃ v : Fin n → K, v ≠ 0 ∧ ∀ X ∈ L, X.mulVec v = 0 := by
  have hnilM : LieModule.IsNilpotent L (MatVec K n) := by
    rw [LieModule.isNilpotent_iff_forall (R := K)]
    exact fun x => ⟨n, show (Matrix.toLinAlgEquiv' x.val) ^ n = 0 by
      rw [← map_pow, isNilpotent_pow_card (hnil x.val x.property), map_zero]⟩
  have hntM : Nontrivial (MatVec K n) :=
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    inferInstanceAs (Nontrivial (Fin n → K))
  have hnt : Nontrivial (LieModule.maxTrivSubmodule K L (MatVec K n)) :=
    LieModule.nontrivial_max_triv_of_isNilpotent K L (MatVec K n)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K L (MatVec K n))
  exact ⟨v, fun h => hv0 (Subtype.ext h), fun X hX =>
    (LieModule.mem_maxTrivSubmodule K L (MatVec K n) v).mp hv ⟨X, hX⟩⟩

private lemma conjMat_mul_blockLift
    (P₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) K) (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    ((P₁ * blockLiftGL Q)⁻¹.val * X * (P₁ * blockLiftGL Q).val) =
      (blockLiftGL Q)⁻¹.val * (conjLieEquiv P₁ X) * (blockLiftGL Q).val := by
  have hinv : (P₁ * blockLiftGL Q)⁻¹.val = (blockLiftGL Q)⁻¹.val * (P₁⁻¹).val := by
    rw [mul_inv_rev]
    rfl
  rw [hinv, conjLieEquiv_apply]
  simp only [Units.val_mul, Matrix.mul_assoc]

/-- Projection to the trailing `n × n` block for a matrix Lie subalgebra whose first column vanishes
below the diagonal. -/
@[expose] def submatrixSuccLieHom
    (L₁ : LieSubalgebra K (Matrix (Fin (n + 1)) (Fin (n + 1)) K))
    (hL₁ : ∀ Y ∈ L₁, ∀ i : Fin n, Y i.succ 0 = 0) :
    L₁ →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K where
  toFun Y := Y.val.submatrix Fin.succ Fin.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {A B} := by
    have h : (A.val * B.val - B.val * A.val).submatrix Fin.succ Fin.succ =
        A.val.submatrix Fin.succ Fin.succ * B.val.submatrix Fin.succ Fin.succ -
          B.val.submatrix Fin.succ Fin.succ * A.val.submatrix Fin.succ Fin.succ := by
      rw [← submatrix_succ_mul_of_col0_zero (hL₁ A.val A.property),
        ← submatrix_succ_mul_of_col0_zero (hL₁ B.val B.property)]
      rfl
    exact h

/-- Entrywise vanishing after composing an initial basis change `P₁` with a block-lifted basis
change `blockLiftGL Q`. -/
lemma conjMat_mul_blockLift_eq_zero
    (P₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) K) (Q : Matrix.GeneralLinearGroup (Fin n) K)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (hcol0 : ∀ k : Fin n, conjLieEquiv P₁ X k.succ 0 = 0)
    {i j : Fin (n + 1)} (h00 : i = 0 → j = 0 → conjLieEquiv P₁ X 0 0 = 0)
    (h0j : ∀ j' : Fin n, i = 0 → j = j'.succ → False)
    (hsub : ∀ i' j' : Fin n, i = i'.succ → j = j'.succ →
      ((Q⁻¹).val * (conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ * Q.val) i' j' = 0) :
    ((P₁ * blockLiftGL Q)⁻¹.val * X * (P₁ * blockLiftGL Q).val) i j = 0 := by
  rw [conjMat_mul_blockLift P₁ Q X]
  have hbl := blockLiftGL_conj_col0_and_sub Q (conjLieEquiv P₁ X)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact hbl.right.left (h00 rfl rfl)
    | succ j' => exact (h0j j' rfl rfl).elim
  | succ i' =>
    cases j using Fin.cases with
    | zero => exact hbl.left hcol0 i'
    | succ j' =>
      have hsub_eq := congrFun (congrFun hbl.right.right i') j'
      simp only [Matrix.submatrix_apply] at hsub_eq
      rw [hsub_eq]
      exact hsub i' j' rfl rfl

/-- Dimension bound for a matrix Lie subalgebra whose conjugate lies in a submodule `S`. -/
lemma finrank_le_of_conjLieEquiv_mem
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K))
    (P : Matrix.GeneralLinearGroup (Fin n) K)
    (S : Submodule K (Matrix (Fin n) (Fin n) K))
    (hmem : ∀ X ∈ L, (P⁻¹).val * X * P.val ∈ S) :
    Module.finrank K L ≤ Module.finrank K S := by
  refine (LinearEquiv.finrank_map_eq (conjLieEquiv P).toLinearEquiv L.toSubmodule).symm.trans_le
    (Submodule.finrank_mono ?_)
  rintro _ ⟨X, hX, rfl⟩
  exact (conjLieEquiv_apply P X).symm ▸ hmem X hX

private lemma engel_exists_gl :
    ∀ {n : ℕ} (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)),
      (∀ X ∈ L, IsNilpotent X) →
      ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ X ∈ L, ∀ i j : Fin n, j ≤ i → ((P⁻¹).val * X * P.val) i j = 0
  | 0, _, _ => ⟨1, fun _ _ i => i.elim0⟩
  | n + 1, L, hnil => by
    -- Put a common zero vector in column 0 so every matrix in `L₁` has zero first column.
    obtain ⟨v, hv, hv_zero⟩ := engel_common_zero_vec (by omega) L hnil
    obtain ⟨P₁, hP₁⟩ := exists_gl_col0_eq hv
    let L₁ : LieSubalgebra K (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
      L.map (conjLieEquiv P₁).toLieHom
    have hL₁_col0 : ∀ Y ∈ L₁, ∀ i : Fin (n + 1), Y i 0 = 0 := by
      rintro _ ⟨X, hX, rfl⟩ i
      have hcol := conj_col0_of_eigenvector hP₁ ((hv_zero X hX).trans (zero_smul K v).symm)
      exact Fin.cases hcol.left hcol.right i
    -- Project to the trailing `n × n` block and apply the induction hypothesis.
    let subHom := submatrixSuccLieHom L₁ (fun Y hY i => hL₁_col0 Y hY i.succ)
    let L' : LieSubalgebra K (Matrix (Fin n) (Fin n) K) := subHom.range
    have hL'_nil : ∀ Z ∈ L', IsNilpotent Z := by
      rintro _ ⟨Y, rfl⟩
      obtain ⟨X, hX, hY⟩ := Y.property
      refine ⟨n + 1, ?_⟩
      have hXcol : ∀ i : Fin n, ((P₁⁻¹).val * X * P₁.val) i.succ 0 = 0 := fun i =>
        (conjLieEquiv_apply P₁ X) ▸ hL₁_col0 (conjLieEquiv P₁ X) ⟨X, hX, rfl⟩ i.succ
      have hY' : Y.val = (P₁⁻¹).val * X * P₁.val := hY.symm.trans (conjLieEquiv_apply P₁ X)
      have hpow : (Y.val.submatrix Fin.succ Fin.succ) ^ (n + 1) = 0 := by
        rw [hY', ← submatrix_succ_pow_of_col0_zero hXcol, matPow_conj,
          isNilpotent_pow_card (hnil X hX), Matrix.mul_zero, Matrix.zero_mul]
        rfl
      exact hpow
    obtain ⟨Q, hQ⟩ := engel_exists_gl L' hL'_nil
    refine ⟨P₁ * blockLiftGL Q, fun X hX i j hij => ?_⟩
    have hcol0 := hL₁_col0 (conjLieEquiv P₁ X) ⟨X, hX, rfl⟩
    exact conjMat_mul_blockLift_eq_zero P₁ Q X (fun k => hcol0 k.succ) (fun _ _ => hcol0 0)
      (fun j' hi hj => absurd (hj ▸ hi ▸ hij) (not_le_of_gt (Fin.succ_pos j')))
      (fun i' j' hi hj => hQ ((conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ)
        ⟨⟨conjLieEquiv P₁ X, ⟨X, hX, rfl⟩⟩, rfl⟩ i' j' (Fin.succ_le_succ_iff.mp (hj ▸ hi ▸ hij)))

/-- **Engel's theorem (1890), matrix triangularization form:** every matrix Lie subalgebra of
nilpotent matrices over any field `K` admits a common zero vector (when `1 ≤ n`), simultaneous
strict upper-triangularization, dimension at most `n(n - 1)/2`, and nilpotency class at most
`n - 1`. -/
theorem engel_matrix_triangularization
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) (hnil : ∀ X ∈ L, IsNilpotent X) :
    (1 ≤ n → ∃ v : Fin n → K, v ≠ 0 ∧ ∀ X ∈ L, X.mulVec v = 0) ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin n) K,
      ∀ X ∈ L, ∀ i j : Fin n, j ≤ i → ((P⁻¹).val * X * P.val) i j = 0) ∧
    Module.finrank K L ≤ n * (n - 1) / 2 ∧
    LieModule.lowerCentralSeries K L L (n - 1) = ⊥ := by
  obtain ⟨P, hP⟩ := engel_exists_gl L hnil
  refine ⟨fun hn => engel_common_zero_vec hn L hnil, ⟨P, hP⟩,
    (finrank_le_of_conjLieEquiv_mem L P (strictUpperTri K n).toSubmodule hP).trans_eq
      (finrank_strictUpperTri K n), ?_⟩
  -- Pull back the lower central series vanishing from `strictUpperTri K n` along `conjLieEquiv P`.
  let φ : L →ₗ⁅K⁆ strictUpperTri K n :=
    { toFun := fun X => ⟨conjLieEquiv P X.val, fun i j hij =>
        congrFun (congrFun (conjLieEquiv_apply P X.val) i) j ▸ hP X.val X.property i j hij⟩
      map_add' := fun X Y => Subtype.ext (map_add (conjLieEquiv P) X.val Y.val)
      map_smul' := fun c X => Subtype.ext (map_smul (conjLieEquiv P) c X.val)
      map_lie' := fun {X Y} => Subtype.ext ((conjLieEquiv P).map_lie X.val Y.val) }
  refine eq_bot_iff.mpr fun X hX => (LieSubmodule.mem_bot _).mpr ?_
  have hφX := LieIdeal.map_lowerCentralSeries_le (n - 1) (f := φ) (LieIdeal.mem_map hX)
  have h0 : (φ X).val = 0 := Matrix.ext fun i j => by
    cases n with
    | zero => exact i.elim0
    | succ m => exact strictUpperTri_lowerCentral_vanish m hφX i j (by omega)
  exact Subtype.ext ((conjLieEquiv P).injective (h0.trans (map_zero _).symm))

end Cslib.Algebra.LieAndSl2
