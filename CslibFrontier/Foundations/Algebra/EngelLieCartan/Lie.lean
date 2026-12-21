/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Engel
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lie's Theorem and All-Prime Modular Counterexamples

This module proves Lie's simultaneous upper-triangularization theorem for solvable matrix Lie
subalgebras over algebraically closed characteristic-zero fields, paired with explicit
`2`-dimensional solvable and `3`-dimensional step-`2` nilpotent matrix Lie subalgebras showing
that Lie's theorem fails in every prime characteristic `p` (even over algebraically closed fields).

## Main results

* `Cslib.Algebra.LieAndSl2.lie_solvable_triangularization`: every solvable matrix Lie subalgebra
  over an algebraically closed field of characteristic zero admits a common eigenvector (for
  `1 ≤ n`), simultaneous upper-triangularization, dimension `≤ n(n + 1)/2`, and nilpotent derived
  subalgebra.
* `Cslib.Algebra.LieAndSl2.modularShiftMat`, `Cslib.Algebra.LieAndSl2.modularDiagMat`,
  `Cslib.Algebra.LieAndSl2.modularDerivMat`, `Cslib.Algebra.LieAndSl2.modularMulMat`: explicit
  `p × p` matrix generators for the modular counterexamples.
* `Cslib.Algebra.LieAndSl2.lie_theorem_fails_every_prime_char`: for every prime `p` and every field
  `K` of characteristic `p`, exhibits a `2`-dimensional solvable matrix Lie subalgebra (with
  non-nilpotent commutator) and a `3`-dimensional step-`2` nilpotent matrix Lie subalgebra that
  both lack a common eigenvector.

## Implementation notes

* The inductive triangularization in `lie_exists_gl` mirrors `Engel.lean` by conjugating a common
  eigenvector into column `0` via `exists_gl_col0_eq`, projecting onto the trailing
  `(n - 1) × (n - 1)` block via `submatrixSuccLieHom`, and preserving solvability along the
  surjective homomorphism.
* `conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one` and `lie_mem_of_mem_span` are
  exposed for reuse in Cartan's trace solvability criterion.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K : Type u} [Field K]

/-! ### Upper-triangular matrices and Lie's theorem -/

/-- Upper-triangular `n × n` matrices over `K`. -/
private def upperTriSubmodule (K : Type u) [Field K] (n : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {X | ∀ i j : Fin n, j < i → X i j = 0}
  add_mem' hx hy i j hij := by simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx i j hij := by simp only [Matrix.smul_apply, hx i j hij, smul_zero]

private lemma finrank_upperTri (K : Type u) [Field K] (n : ℕ) :
    Module.finrank K (upperTriSubmodule K n) = n * (n + 1) / 2 := by
  refine (finrank_matrix_support K (upperTriSubmodule K n) (fun i j => i ≤ j)
    fun _ => forall₂_congr fun _ _ => by simp only [not_le]).trans ?_
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hsum : ∀ j : Fin n,
      ∑ i : Fin n, (if @decide (i ≤ j) (Classical.propDecidable _) = true then 1 else 0) =
        j.val + 1 := fun j => by
    simp only [decide_eq_true_eq, ← Finset.card_filter, ← Fin.card_Iic]
    congr 1
    ext i
    simp
  simp only [hsum, Fin.sum_univ_eq_sum_range (fun m => m + 1) n]
  rw [← add_zero (∑ m ∈ Finset.range n, (m + 1)), ← Finset.sum_range_succ' (fun m => m) n,
    Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

private lemma lieBracket_mem_strictUpperTri_of_upperTri {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) K} (hX : X ∈ upperTriSubmodule K n)
    (hY : Y ∈ upperTriSubmodule K n) :
    ⁅X, Y⁆ ∈ strictUpperTri K n := by
  intro i j hij
  rw [Ring.lie_def, Matrix.sub_apply]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have hdiag : ∀ {A B : Matrix (Fin n) (Fin n) K},
        A ∈ upperTriSubmodule K n → B ∈ upperTriSubmodule K n →
        (A * B) j j = A j j * B j j := fun hA hB => by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro m _ hmj
        rcases lt_or_gt_of_ne hmj with hlt | hgt
        · rw [hA j m hlt, zero_mul]
        · rw [hB m j hgt, mul_zero]
      · exact fun hj => absurd (Finset.mem_univ j) hj
    rw [hdiag hX hY, hdiag hY hX, mul_comm, sub_self]
  · rw [matrix_mul_vanish_of_shift (a := 0) (b := 0) hX hY hlt,
      matrix_mul_vanish_of_shift (a := 0) (b := 0) hY hX hlt, sub_self]

private lemma lie_common_eigenvector [CharZero K] [IsAlgClosed K] {n : ℕ}
    (hn : 1 ≤ n) (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L] :
    ∃ (v : Fin n → K) (wt : L →ₗ[K] K), v ≠ 0 ∧ ∀ X : L, X.val.mulVec v = wt X • v := by
  have hnt : Nontrivial (MatVec K n) :=
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    inferInstanceAs (Nontrivial (Fin n → K))
  have hfin : Module.Finite K (MatVec K n) := inferInstanceAs (Module.Finite K (Fin n → K))
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K L (MatVec K n)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace (MatVec K n) χ)
  exact ⟨v, χ, fun h => hv0 (Subtype.ext h), fun X =>
    (LieModule.mem_weightSpace (R := K) (L := L) (M := MatVec K n) (χ := χ) (m := v)).mp hv X⟩

private lemma lie_exists_gl [CharZero K] [IsAlgClosed K] :
    ∀ {n : ℕ} (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L],
      ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0
  | 0, _, _ => ⟨1, fun _ _ i => i.elim0⟩
  | n + 1, L, _ => by
    -- Place a common eigenvector in column 0 so `L₁` is block upper-triangular.
    obtain ⟨v, wt, hv, hv_eig⟩ := lie_common_eigenvector (by omega) L
    obtain ⟨P₁, hP₁⟩ := exists_gl_col0_eq hv
    let L₁ : LieSubalgebra K (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
      L.map (conjLieEquiv P₁).toLieHom
    have hL₁_col0 : ∀ Y ∈ L₁, ∀ i : Fin n, Y i.succ 0 = 0 := by
      rintro _ ⟨X, hX, rfl⟩ i
      exact (conj_col0_of_eigenvector hP₁ (hv_eig ⟨X, hX⟩)).right i
    -- Project onto the trailing `n × n` block; surjectivity transfers solvability.
    let e₁ : L →ₗ⁅K⁆ L₁ :=
      { toFun := fun X => ⟨conjLieEquiv P₁ X.val, ⟨X.val, X.property, rfl⟩⟩
        map_add' := fun X Y => Subtype.ext (map_add (conjLieEquiv P₁) X.val Y.val)
        map_smul' := fun c X => Subtype.ext (map_smul (conjLieEquiv P₁) c X.val)
        map_lie' := fun {X Y} => Subtype.ext ((conjLieEquiv P₁).map_lie X.val Y.val) }
    let subHom := submatrixSuccLieHom L₁ hL₁_col0
    let L' : LieSubalgebra K (Matrix (Fin n) (Fin n) K) := subHom.range
    have he₁_surj : Function.Surjective e₁ := by
      rintro ⟨_, X, hX, rfl⟩
      exact ⟨⟨X, hX⟩, rfl⟩
    have hsub_surj : Function.Surjective subHom.rangeRestrict := by
      rintro ⟨_, Y, rfl⟩
      exact ⟨Y, rfl⟩
    have : LieAlgebra.IsSolvable L' :=
      Function.Surjective.lieAlgebra_isSolvable (f := subHom.rangeRestrict.comp e₁)
        (hsub_surj.comp he₁_surj)
    obtain ⟨Q, hQ⟩ := lie_exists_gl L'
    refine ⟨P₁ * blockLiftGL Q, fun X hX i j hij => ?_⟩
    exact conjMat_mul_blockLift_eq_zero P₁ Q X (hL₁_col0 (conjLieEquiv P₁ X) ⟨X, hX, rfl⟩)
      (fun hi hj => absurd (hj ▸ hi ▸ hij) (lt_irrefl 0))
      (fun j' hi hj => absurd (hj ▸ hi ▸ hij) (not_lt_of_ge (Fin.zero_le _)))
      (fun i' j' hi hj => hQ ((conjLieEquiv P₁ X).submatrix Fin.succ Fin.succ)
        ⟨⟨conjLieEquiv P₁ X, ⟨X, hX, rfl⟩⟩, rfl⟩ i' j' (Fin.succ_lt_succ_iff.mp (hj ▸ hi ▸ hij)))

private lemma bracket_top_le_of_forall {n : ℕ}
    {L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)}
    {U : Submodule K (Matrix (Fin n) (Fin n) K)}
    (h : ∀ A B : L, ⁅A.val, B.val⁆ ∈ U) {Z : L}
    (hZ : Z ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆) : Z.val ∈ U := by
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hZ
  refine Submodule.span_induction (p := fun A _ => A.val ∈ U) ?_ (zero_mem U)
    (fun _ _ _ _ => add_mem) (fun c _ _ => U.smul_mem c) hZ
  rintro _ ⟨A, B, rfl⟩
  exact h A.val B.val

/-- If conjugation by `P` upper-triangularizes `L`, then every element of `[L, L]` conjugates into
`strictUpperTri K n`. -/
lemma conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one {n : ℕ}
    {L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)}
    {P : Matrix.GeneralLinearGroup (Fin n) K}
    (hP : ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0)
    {Z : L} (hZ : Z ∈ LieAlgebra.derivedSeries K L 1) :
    conjLieEquiv P Z.val ∈ strictUpperTri K n := by
  let U : Submodule K (Matrix (Fin n) (Fin n) K) :=
    (strictUpperTri K n).toSubmodule.comap (conjLieEquiv P).toLinearEquiv.toLinearMap
  have hut : ∀ X : L, conjLieEquiv P X.val ∈ upperTriSubmodule K n := fun X i j hij =>
    congrFun (congrFun (conjLieEquiv_apply P X.val) i) j ▸ hP X.val X.property i j hij
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero] at hZ
  exact bracket_top_le_of_forall (U := U) (fun A B => Submodule.mem_comap.mpr (by
    dsimp only [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]
    rw [(conjLieEquiv P).map_lie]
    exact lieBracket_mem_strictUpperTri_of_upperTri (hut A) (hut B))) hZ

/-- **Lie's theorem (1876):** over an algebraically closed field of characteristic zero, every
solvable matrix Lie subalgebra admits a common eigenvector (when `1 ≤ n`), simultaneous
upper-triangularization, dimension at most `n(n + 1)/2`, and nilpotent derived subalgebra. -/
theorem lie_solvable_triangularization [CharZero K] [IsAlgClosed K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) [LieAlgebra.IsSolvable L] :
    (1 ≤ n → ∃ (v : Fin n → K) (wt : L →ₗ[K] K),
      v ≠ 0 ∧ ∀ X : L, X.val.mulVec v = wt X • v) ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin n) K,
      ∀ X ∈ L, ∀ i j : Fin n, j < i → ((P⁻¹).val * X * P.val) i j = 0) ∧
    Module.finrank K L ≤ n * (n + 1) / 2 ∧
    ∀ Z ∈ LieAlgebra.derivedSeries K L 1, Z.val ^ n = 0 := by
  obtain ⟨P, hP⟩ := lie_exists_gl L
  refine ⟨fun hn => lie_common_eigenvector hn L, ⟨P, hP⟩,
    (finrank_le_of_conjLieEquiv_mem L P (upperTriSubmodule K n) hP).trans_eq
      (finrank_upperTri K n), ?_⟩
  -- Every commutator conjugates into `strictUpperTri K n`, hence has vanishing `n`-th power.
  intro Z hZ
  have hpow := strictUpperTri_pow_eq_zero
    (conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one hP hZ)
  rw [conjLieEquiv_apply, matPow_conj] at hpow
  have hPP : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
  calc Z.val ^ n
      = (P.val * (P⁻¹).val) * Z.val ^ n * (P.val * (P⁻¹).val) := by
          rw [hPP, Matrix.one_mul, Matrix.mul_one]
    _ = P.val * ((P⁻¹).val * Z.val ^ n * P.val) * (P⁻¹).val := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hpow, Matrix.mul_zero, Matrix.zero_mul]

/-! ### All-prime modular counterexamples to Lie's theorem -/

/-- Cyclic shift matrix `(i, (i + 1) mod p)` over `K` of size `p × p`. -/
@[expose] def modularShiftMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if (i.val + 1) % p = j.val then 1 else 0

/-- Diagonal coordinate matrix `diag(0, 1, ..., p - 1)` over `K` of size `p × p`. -/
@[expose] def modularDiagMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if i = j then (i.val : K) else 0

/-- Truncated derivation matrix `D(e_j) = j · e_{j - 1}` over `K` of size `p × p`. -/
@[expose] def modularDerivMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if i.val + 1 = j.val then (j.val : K) else 0

/-- Truncated multiplication matrix `M(e_j) = e_{j + 1}` over `K` of size `p × p`. -/
@[expose] def modularMulMat (K : Type u) [Field K] (p : ℕ) : Matrix (Fin p) (Fin p) K :=
  fun i j => if j.val + 1 = i.val then 1 else 0

private lemma lieSpan_eq_mk_span {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) K)}
    (hclosed : ∀ ⦃X Y : Matrix (Fin n) (Fin n) K⦄,
      X ∈ Submodule.span K S → Y ∈ Submodule.span K S → ⁅X, Y⁆ ∈ Submodule.span K S) :
    (LieSubalgebra.lieSpan K (Matrix (Fin n) (Fin n) K) S).toSubmodule = Submodule.span K S := by
  let L : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
    { toSubmodule := Submodule.span K S
      lie_mem' := fun {X Y} hX hY => hclosed hX hY }
  have heq : LieSubalgebra.lieSpan K (Matrix (Fin n) (Fin n) K) S = L :=
    le_antisymm (LieSubalgebra.lieSpan_le.mpr fun X hX => Submodule.subset_span hX)
      (fun X hX => (Submodule.span_le.mpr (fun Y hY => LieSubalgebra.subset_lieSpan hY)) hX)
  exact congrArg LieSubalgebra.toSubmodule heq

/-- If all Lie brackets of generators from `s` and `t` lie in a submodule `U`, then so does every
bracket of elements from `span K s` and `span K t`. -/
lemma lie_mem_of_mem_span {K' : Type*} {L : Type*} [Field K'] [LieRing L] [LieAlgebra K' L]
    {s t : Set L} {U : Submodule K' L}
    (hst : ∀ a ∈ s, ∀ b ∈ t, ⁅a, b⁆ ∈ U)
    {x y : L} (hx : x ∈ Submodule.span K' s) (hy : y ∈ Submodule.span K' t) :
    ⁅x, y⁆ ∈ U :=
  Submodule.span_induction (p := fun x _ => ⁅x, y⁆ ∈ U) (fun a ha =>
    Submodule.span_induction (p := fun y _ => ⁅a, y⁆ ∈ U)
      (hst a ha) ((lie_zero (M := L) a).symm ▸ zero_mem U)
      (fun b₁ b₂ _ _ h₁ h₂ => (lie_add a b₁ b₂).symm ▸ add_mem h₁ h₂)
      (fun c b _ hb => (lie_smul c a b).symm ▸ U.smul_mem c hb) hy)
    ((zero_lie (L := L) (M := L) y).symm ▸ zero_mem U)
    (fun a₁ a₂ _ _ h₁ h₂ => (add_lie a₁ a₂ y).symm ▸ add_mem h₁ h₂)
    (fun c a _ ha => (smul_lie c a y).symm ▸ U.smul_mem c ha) hx

private lemma lieIdeal_bracket_eq_bot {K' : Type*} {L : Type*} [Field K'] [LieRing L]
    [LieAlgebra K' L] {I J : LieIdeal K' L} (h : ∀ a ∈ I, ∀ b ∈ J, ⁅a, b⁆ = 0) :
    ⁅I, J⁆ = ⊥ := by
  rw [← LieSubmodule.toSubmodule_eq_bot, LieSubmodule.lieIdeal_oper_eq_linear_span, eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  exact (Submodule.mem_bot K').mpr (h a.val a.property b.val b.property)

private lemma modularDiagMat_mulVec_apply {p : ℕ} (v : Fin p → K) (i : Fin p) :
    (modularDiagMat K p).mulVec v i = (i.val : K) * v i := by
  simp [Matrix.mulVec, dotProduct, modularDiagMat]

private lemma modularShiftMat_mulVec_apply {p : ℕ} (hp : 0 < p) (v : Fin p → K) (i : Fin p) :
    (modularShiftMat K p).mulVec v i = v ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩ := by
  simp only [Matrix.mulVec, dotProduct, modularShiftMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩]
  · simp
  · exact fun j _ hj => ite_eq_right fun h => hj (Fin.ext h.symm)
  · exact fun h => absurd (Finset.mem_univ _) h

private lemma modularShiftMat_lie_modularDiagMat {p : ℕ} [CharP K p] :
    ⁅modularShiftMat K p, modularDiagMat K p⁆ = modularShiftMat K p := by
  ext i j
  rw [Ring.lie_def]
  simp only [Matrix.sub_apply, Matrix.mul_apply, modularShiftMat, modularDiagMat]
  rw [Finset.sum_eq_single j (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single i (fun _ _ h => by simp [h.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, ite_mul, mul_ite, one_mul, mul_one, mul_zero, zero_mul]
  split_ifs with h
  · have hcast := congrArg (Nat.cast (R := K)) (Nat.div_add_mod (i.val + 1) p)
    simp only [h, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K p, zero_mul, zero_add,
      Nat.cast_one] at hcast
    rw [hcast]
    ring
  · simp

private lemma modularShiftMat_pow_apply {p : ℕ} (hp : 0 < p) (k : ℕ) (i j : Fin p) :
    (modularShiftMat K p ^ k) i j = if (i.val + k) % p = j.val then 1 else 0 := by
  induction k generalizing i with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    let m₀ : Fin p := ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩
    rw [Finset.sum_eq_single m₀]
    · simp only [modularShiftMat, m₀, ↓reduceIte, one_mul, ih, Nat.mod_add_mod,
        show i.val + 1 + k = i.val + (k + 1) by omega]
    · exact fun m _ hm => by
        simp [modularShiftMat, show (i.val + 1) % p ≠ m.val from fun h => hm (Fin.ext h.symm)]
    · exact fun h => absurd (Finset.mem_univ m₀) h

private lemma modular_two_dim_counterexample {p : ℕ} (hp : p.Prime)
    (K : Type u) [Field K] [CharP K p] :
    Module.finrank K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) = 2 ∧
      LieAlgebra.derivedSeries K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) 2 = ⊥ ∧
      (¬ ∃ v : Fin p → K, v ≠ 0 ∧
        ∀ X ∈ LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularShiftMat K p, modularDiagMat K p}, ∃ c : K, X.mulVec v = c • v) ∧
      ∃ Z ∈ LieAlgebra.derivedSeries K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) 1, Z.val ^ p ≠ 0 := by
  have hp2 : 2 ≤ p := hp.two_le
  set P := modularShiftMat K p
  set Q := modularDiagMat K p
  set S₂ : Submodule K (Matrix (Fin p) (Fin p) K) := Submodule.span K ({P, Q} : Set _)
  set L₂ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K) ({P, Q} : Set _)
  have hPQ : ⁅P, Q⁆ = P := modularShiftMat_lie_modularDiagMat
  have hQP : ⁅Q, P⁆ = -P := by rw [← lie_skew, hPQ]
  -- Show `L₂` equals the `2`-dimensional linear span of `{P, Q}` with derived series `≤ span {P}`.
  have hbr_in_P : ∀ ⦃X Y : Matrix (Fin p) (Fin p) K⦄, X ∈ S₂ → Y ∈ S₂ →
      ⁅X, Y⁆ ∈ Submodule.span K ({P} : Set _) := fun _ _ hX hY =>
    lie_mem_of_mem_span (by
      rintro A (rfl | rfl) B (rfl | rfl) <;> simp [hPQ, hQP]) hX hY
  have hL₂_eq : L₂.toSubmodule = S₂ :=
    lieSpan_eq_mk_span fun _ _ hX hY =>
      Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inl rfl)) (hbr_in_P hX hY)
  have hfin2 : Module.finrank K L₂ = 2 := by
    rw [show Module.finrank K L₂ = Module.finrank K L₂.toSubmodule from rfl, hL₂_eq]
    have hli : LinearIndependent K (![P, Q] : Fin 2 → Matrix (Fin p) (Fin p) K) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h01 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨1, by omega⟩
      have h11 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
      rw [Fin.sum_univ_two] at h01 h11
      have hc0 : c 0 = 0 := by
        simpa [P, Q, modularShiftMat, modularDiagMat, Nat.mod_eq_of_lt (by omega : 1 < p)] using h01
      fin_cases i
      · exact hc0
      · simpa [hc0, Q, modularDiagMat] using h11
    have hspan : Submodule.span K (Set.range (![P, Q] : Fin 2 → Matrix (Fin p) (Fin p) K)) = S₂ :=
      congrArg (Submodule.span K) (Set.ext fun X => by simp [or_comm])
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hder2 : LieAlgebra.derivedSeries K L₂ 2 = ⊥ := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      ← LieAlgebra.derivedSeries_def]
    refine lieIdeal_bracket_eq_bot fun A hA B hB => ?_
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero] at hA hB
    have hbr : ∀ X Y : L₂, ⁅X.val, Y.val⁆ ∈ Submodule.span K ({P} : Set _) :=
      fun X Y => hbr_in_P (hL₂_eq ▸ X.property) (hL₂_eq ▸ Y.property)
    rcases Submodule.mem_span_singleton.mp (bracket_top_le_of_forall hbr hA) with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp (bracket_top_le_of_forall hbr hB) with ⟨b, hb⟩
    exact Subtype.ext (show ⁅A.val, B.val⁆ = 0 by
      rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero])
  have hP_mem : P ∈ L₂ := LieSubalgebra.subset_lieSpan (Or.inl rfl)
  have hQ_mem : Q ∈ L₂ := LieSubalgebra.subset_lieSpan (Or.inr rfl)
  have hPp : P ^ p = 1 := Matrix.ext fun i j => by
    simp [P, modularShiftMat_pow_apply hp.pos, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt,
      Matrix.one_apply, Fin.ext_iff]
  -- Rule out any common eigenvector: `Q` forces 1-coordinate support, contradicting `P ^ p = 1`.
  have hno_eig : ¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₂, ∃ c : K, X.mulVec v = c • v := by
    rintro ⟨v, hv, heig⟩
    obtain ⟨cP, hcP⟩ := heig P hP_mem
    obtain ⟨cQ, hcQ⟩ := heig Q hQ_mem
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin p, v i₀ ≠ 0 := Function.ne_iff.mp hv
    have hcQ_eq : cQ = (i₀.val : K) :=
      mul_right_cancel₀ hi₀ ((congrFun hcQ i₀).symm.trans (modularDiagMat_mulVec_apply v i₀))
    have hcast_lt : ∀ a b : Fin p, (a.val : K) = (b.val : K) → a.val < b.val → False :=
      fun a b h hab => by
        have h0 : ((b.val - a.val : ℕ) : K) = 0 := by rw [Nat.cast_sub (le_of_lt hab), h, sub_self]
        have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p _).mp h0)
        omega
    have hother : ∀ j : Fin p, j ≠ i₀ → v j = 0 := fun j hj => by
      have hq : ((j.val : K) - (i₀.val : K)) * v j = 0 := by
        rw [sub_mul, ← modularDiagMat_mulVec_apply, congrFun hcQ j, Pi.smul_apply, smul_eq_mul,
          hcQ_eq, sub_self]
      refine (mul_eq_zero.mp hq).resolve_left fun hsub => ?_
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · exact hcast_lt j i₀ (sub_eq_zero.mp hsub) hlt
      · exact hcast_lt i₀ j (sub_eq_zero.mp hsub).symm hgt
    have hnext_ne : (⟨(i₀.val + 1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) ≠ i₀ := fun h => by
      have hdiv := Nat.div_add_mod (i₀.val + 1) p
      have hval : (i₀.val + 1) % p = i₀.val := congrArg Fin.val h
      rw [hval] at hdiv
      exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right (by omega : p * ((i₀.val + 1) / p) = 1))
    have hcP0 : cP = 0 := by
      have h1 := (congrFun hcP i₀).symm.trans (modularShiftMat_mulVec_apply hp.pos v i₀)
      rw [hother _ hnext_ne] at h1
      exact (mul_eq_zero.mp h1).resolve_right hi₀
    have hPv : P.mulVec v = 0 := by rwa [hcP0, zero_smul] at hcP
    have hPsplit : P ^ p = P ^ (p - 1) * P := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    refine hv ?_
    rw [← Matrix.one_mulVec v, ← hPp, hPsplit, ← Matrix.mulVec_mulVec, hPv, Matrix.mulVec_zero]
  have hP_der1 : (⟨P, hP_mem⟩ : L₂) ∈ LieAlgebra.derivedSeries K L₂ 1 := by
    rw [← (Subtype.ext hPQ : ⁅(⟨P, hP_mem⟩ : L₂), (⟨Q, hQ_mem⟩ : L₂)⁆ = ⟨P, hP_mem⟩),
      LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
  exact ⟨hfin2, hder2, hno_eig, ⟨P, hP_mem⟩, hP_der1, hPp.symm ▸ one_ne_zero⟩

private lemma modularDerivMat_lie_modularMulMat {p : ℕ} (hp2 : 2 ≤ p) [CharP K p] :
    ⁅modularDerivMat K p, modularMulMat K p⁆ = 1 := by
  ext i j
  rw [Ring.lie_def]
  simp only [Matrix.sub_apply, Matrix.mul_apply, modularDerivMat, modularMulMat, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have h1 : ∑ m : Fin p,
        (if i.val + 1 = m.val then (m.val : K) else 0) *
          (if i.val + 1 = m.val then (1 : K) else 0) =
        if i.val + 1 < p then ((i.val + 1 : ℕ) : K) else 0 := by
      split_ifs with hlt
      · rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
        · simp
        · exact fun m _ hm => by
            simp [show i.val + 1 ≠ m.val from fun heq => hm (Fin.ext heq.symm)]
        · exact fun hm => absurd (Finset.mem_univ _) hm
      · exact Finset.sum_eq_zero fun m _ => by simp [show i.val + 1 ≠ m.val by omega]
    have h2 : ∑ m : Fin p,
        (if m.val + 1 = i.val then (1 : K) else 0) *
          (if m.val + 1 = i.val then (i.val : K) else 0) =
        if 0 < i.val then (i.val : K) else 0 := by
      split_ifs with hpos
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · simp [Nat.sub_add_cancel hpos]
        · exact fun m _ hm => by
            simp [show m.val + 1 ≠ i.val from fun heq => hm (Fin.ext (Nat.eq_sub_of_add_eq heq))]
        · exact fun hm => absurd (Finset.mem_univ _) hm
      · exact Finset.sum_eq_zero fun m _ => by simp [show m.val + 1 ≠ i.val by omega]
    rw [h1, h2, ite_eq_left rfl]
    by_cases h0 : 0 < i.val
    · by_cases hlt : i.val + 1 < p
      · simp only [hlt, h0, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have hcast : (i.val : K) + 1 = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add, show i.val + 1 = p by omega, CharP.cast_eq_zero K p]
        simp only [hlt, h0, ↓reduceIte, zero_sub]
        exact eq_of_sub_eq_zero (by linear_combination -hcast)
    · simp [show i.val = 0 by omega, show 1 < p by omega]
  · rw [ite_eq_right hij, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_self]
    · exact fun m _ => by
        split_ifs with h1' h2'
        · exact absurd (Fin.ext (by omega)) hij
        all_goals simp
    · exact fun m _ => by
        split_ifs with h1' h2'
        · exact absurd (Fin.ext (by omega)) hij
        all_goals simp

private lemma modular_three_dim_counterexample {p : ℕ} (hp : p.Prime)
    (K : Type u) [Field K] [CharP K p] :
    Module.finrank K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularDerivMat K p, modularMulMat K p, 1}) = 3 ∧
      LieModule.lowerCentralSeries K
        (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1})
        (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1}) 2 = ⊥ ∧
      ¬ ∃ v : Fin p → K, v ≠ 0 ∧
        ∀ X ∈ LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1}, ∃ c : K, X.mulVec v = c • v := by
  have hp2 : 2 ≤ p := hp.two_le
  set D := modularDerivMat K p
  set M := modularMulMat K p
  set S₃ : Submodule K (Matrix (Fin p) (Fin p) K) :=
    Submodule.span K ({D, M, (1 : Matrix (Fin p) (Fin p) K)} : Set _)
  set L₃ := LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
    ({D, M, (1 : Matrix (Fin p) (Fin p) K)} : Set _)
  have hDM : ⁅D, M⁆ = 1 := modularDerivMat_lie_modularMulMat hp2
  have hMD : ⁅M, D⁆ = -1 := by rw [← lie_skew, hDM]
  have h1L : ∀ X : Matrix (Fin p) (Fin p) K, ⁅(1 : Matrix (Fin p) (Fin p) K), X⁆ = 0 := fun X => by
    rw [Ring.lie_def, Matrix.one_mul, Matrix.mul_one, sub_self]
  have hR1 : ∀ X : Matrix (Fin p) (Fin p) K, ⁅X, (1 : Matrix (Fin p) (Fin p) K)⁆ = 0 := fun X => by
    rw [← lie_skew, h1L, neg_zero]
  -- Show `L₃` is the `3`-dimensional Weyl-Heisenberg subalgebra with `[L₃, L₃] ≤ K · 1`.
  have hbr_mem : ∀ ⦃X Y : Matrix (Fin p) (Fin p) K⦄, X ∈ S₃ → Y ∈ S₃ →
      ⁅X, Y⁆ ∈ Submodule.span K ({(1 : Matrix (Fin p) (Fin p) K)} : Set _) := fun _ _ hX hY =>
    lie_mem_of_mem_span (by
      rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) <;> simp [hDM, hMD, h1L, hR1]) hX hY
  have hL₃_eq : L₃.toSubmodule = S₃ :=
    lieSpan_eq_mk_span fun _ _ hX hY =>
      Submodule.span_mono (fun _ hZ => Or.inr (Or.inr hZ)) (hbr_mem hX hY)
  have hfin3 : Module.finrank K L₃ = 3 := by
    rw [show Module.finrank K L₃ = Module.finrank K L₃.toSubmodule from rfl, hL₃_eq]
    let f : Fin 3 → Matrix (Fin p) (Fin p) K := ![D, M, 1]
    have hli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Fin.sum_univ_three] at hc
      have h01 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨1, by omega⟩
      have h10 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨0, by omega⟩
      have h00 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, f,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, D, M,
        modularDerivMat, modularMulMat] at h01 h10 h00
      fin_cases i
      · simpa using h01
      · simpa using h10
      · simpa using h00
    have hspan : Submodule.span K (Set.range f) = S₃ :=
      congrArg (Submodule.span K) (Set.ext fun X => by
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, f, Fin.exists_fin_succ,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false]
        tauto)
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  -- Establish step-2 nilpotency and refute any common eigenvector via `[D, M] = 1`.
  have hlcs1 : ∀ Z : L₃, Z ∈ LieModule.lowerCentralSeries K L₃ L₃ 1 →
      Z.val ∈ Submodule.span K ({(1 : Matrix (Fin p) (Fin p) K)} : Set _) := fun Z hZ => by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero] at hZ
    exact bracket_top_le_of_forall
      (fun A B => hbr_mem (hL₃_eq ▸ A.property) (hL₃_eq ▸ B.property)) hZ
  have hlcs2 : LieModule.lowerCentralSeries K L₃ L₃ 2 = ⊥ := by
    rw [LieModule.lowerCentralSeries_succ]
    refine lieIdeal_bracket_eq_bot fun A _ B hB => ?_
    rcases Submodule.mem_span_singleton.mp (hlcs1 B hB) with ⟨c, hc⟩
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, ← hc, lie_smul, hR1, smul_zero]
  have hno_eig3 : ¬ ∃ v : Fin p → K, v ≠ 0 ∧ ∀ X ∈ L₃, ∃ c : K, X.mulVec v = c • v := by
    rintro ⟨v, hv, heig⟩
    obtain ⟨cD, hcD⟩ := heig D (LieSubalgebra.subset_lieSpan (Or.inl rfl))
    obtain ⟨cM, hcM⟩ := heig M (LieSubalgebra.subset_lieSpan (Or.inr (Or.inl rfl)))
    refine hv ?_
    calc v = ⁅D, M⁆.mulVec v := by rw [hDM, Matrix.one_mulVec]
      _ = D.mulVec (M.mulVec v) - M.mulVec (D.mulVec v) := by
            rw [Ring.lie_def, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (cM * cD - cD * cM) • v := by
            rw [hcM, hcD, Matrix.mulVec_smul, Matrix.mulVec_smul, hcD, hcM, smul_smul,
              smul_smul, sub_smul]
      _ = 0 := by rw [mul_comm cM cD, sub_self, zero_smul]
  exact ⟨hfin3, hlcs2, hno_eig3⟩

/-- **All-prime modular failure of Lie's theorem:** over every field `K` of prime characteristic `p`
(including algebraically closed fields such as `AlgebraicClosure (ZMod p)`), both a `2`-dimensional
solvable matrix Lie subalgebra (with non-nilpotent commutator) and a `3`-dimensional step-`2`
nilpotent matrix Lie subalgebra lack a common eigenvector. -/
theorem lie_theorem_fails_every_prime_char {p : ℕ} (hp : p.Prime)
    (K : Type u) [Field K] [CharP K p] :
    (Module.finrank K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) = 2 ∧
      LieAlgebra.derivedSeries K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) 2 = ⊥ ∧
      (¬ ∃ v : Fin p → K, v ≠ 0 ∧
        ∀ X ∈ LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularShiftMat K p, modularDiagMat K p}, ∃ c : K, X.mulVec v = c • v) ∧
      ∃ Z ∈ LieAlgebra.derivedSeries K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularShiftMat K p, modularDiagMat K p}) 1, Z.val ^ p ≠ 0) ∧
    (Module.finrank K (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
        {modularDerivMat K p, modularMulMat K p, 1}) = 3 ∧
      LieModule.lowerCentralSeries K
        (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1})
        (LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1}) 2 = ⊥ ∧
      ¬ ∃ v : Fin p → K, v ≠ 0 ∧
        ∀ X ∈ LieSubalgebra.lieSpan K (Matrix (Fin p) (Fin p) K)
          {modularDerivMat K p, modularMulMat K p, 1}, ∃ c : K, X.mulVec v = c • v) :=
  ⟨modular_two_dim_counterexample hp K, modular_three_dim_counterexample hp K⟩

end Cslib.Algebra.LieAndSl2
