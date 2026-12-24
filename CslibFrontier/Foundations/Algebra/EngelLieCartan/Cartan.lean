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
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import CslibFrontier.Foundations.Algebra.EngelLieCartan.Lie
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cartan's Solvability Criteria, Semisimple Decomposition, and Killing-Form Witnesses

This module proves É. Cartan's trace and Killing-form solvability criteria in characteristic zero,
perfection (`[L, L] = L`) and finite simple-ideal direct-sum decomposition for finite-dimensional
Lie algebras satisfying Mathlib's `LieAlgebra.IsSemisimple` over arbitrary fields together with the
characteristic-zero corollary from `LieAlgebra.HasTrivialRadical` (via Cartan's criterion for
semisimplicity and J. Dieudonné's 1953 non-degenerate invariant-form theorem), and explicit
witnesses on `sl_2(K)`, the 3-dimensional Heisenberg algebra `strictUpperTri K 3`, and modular
`sl_3(F₃)`.

## Main results

* `Cslib.Algebra.LieAndSl2.cartan_matrix_solvable_iff_trace_eq_zero`: two-sided trace solvability
  criterion for matrix Lie subalgebras over any characteristic-zero field.
* `Cslib.Algebra.LieAndSl2.cartan_isSolvable_iff_killingForm_eq_zero`: two-sided Killing-form
  solvability criterion (supplying the converse to Mathlib's
  `LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero`).
* `Cslib.Algebra.LieAndSl2.semisimple_derivedSeries_one_eq_top_and_decomp`: `[L, L] = L` and
  explicit finite internal direct-sum decomposition into simple ideals for finite-dimensional
  Lie algebras satisfying Mathlib's `LieAlgebra.IsSemisimple` (direct sum of non-abelian atomic
  ideals, strictly stronger than `LieAlgebra.HasTrivialRadical` in positive characteristic) over
  any field.
* `Cslib.Algebra.LieAndSl2.hasTrivialRadical_derivedSeries_one_eq_top_and_decomp`:
  characteristic-zero corollary deducing `LieAlgebra.IsKilling`, `LieAlgebra.IsSemisimple`,
  `[L, L] = L`, and the finite simple-ideal direct-sum decomposition from
  `LieAlgebra.HasTrivialRadical` alone via Cartan's criterion for semisimplicity
  (`LieAlgebra.HasTrivialRadical.instIsKilling`) and J. Dieudonné's (1953) non-degenerate
  invariant-form theorem (`LieAlgebra.InvariantForm.isSemisimple_of_nondegenerate` /
  `LieAlgebra.IsKilling.instSemisimple`).
* `Cslib.Algebra.LieAndSl2.sl2BasisE`, `Cslib.Algebra.LieAndSl2.sl2BasisF`,
  `Cslib.Algebra.LieAndSl2.sl2BasisH`: standard Chevalley basis of `sl_2(K)`.
* `Cslib.Algebra.LieAndSl2.cartan_sl2_heisenberg_and_sl3_charThree_witnesses`: concrete witnesses
  for `sl_2(K)` (`det κ = -128`, Killing, simple), `strictUpperTri K 3` (`κ = 0`, step-2
  nilpotent), and modular `sl_3(F₃)` (`finrank = 8`, `[L, L] = L`, non-solvable, `κ = 0`).

## Implementation notes

* The forward direction of `cartan_matrix_solvable_iff_trace_eq_zero` base-changes `L` to
  `AlgebraicClosure K`, applies `lie_solvable_triangularization`, and uses that the product of an
  upper-triangular matrix and a strictly upper-triangular matrix has zero trace.
* The converse invokes Mathlib's `LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero` and
  applies `engel_matrix_triangularization` on `[[L, L], [L, L]]`.
* `sl2_brackets` and `sl2_decomp` are exposed for reuse in the `Sl2Rep` modules, and the
  Killing-form identity `killingForm_sl_eq` (`κ(x, y) = 2 n · Tr(x * y)` on `sl (Fin n) F`) is
  proved once for all `n` and specialized to both `sl_2(K)` and `sl_3(F₃)`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Algebra.LieAndSl2

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ### Base-change and derived-series helpers for Cartan's criteria -/

private lemma lieBracket_mapRingHom {K K' : Type*} [Field K] [Field K'] {n : ℕ}
    (φ : K →+* K') (X Y : Matrix (Fin n) (Fin n) K) :
    ⁅X, Y⁆.map φ = ⁅X.map φ, Y.map φ⁆ := by
  ext i j
  rw [Ring.lie_def, Ring.lie_def]
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul]

private lemma derivedSeries_succ_map_incl {K : Type*} {M : Type*} [Field K] [LieRing M]
    [LieAlgebra K M] (L : LieSubalgebra K M) (k : ℕ) :
    (LieAlgebra.derivedSeries K L (k + 1)).toSubmodule.map L.incl.toLinearMap =
      Submodule.span K {Z | ∃ A ∈ (LieAlgebra.derivedSeries K L k).toSubmodule.map
        L.incl.toLinearMap,
        ∃ B ∈ (LieAlgebra.derivedSeries K L k).toSubmodule.map L.incl.toLinearMap,
        Z = ⁅A, B⁆} := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, LieSubmodule.lieIdeal_oper_eq_linear_span,
    Submodule.map_span]
  congr 1
  ext Z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩
    exact ⟨a.val.val, ⟨a.val, a.property, rfl⟩, b.val.val, ⟨b.val, b.property, rfl⟩, rfl⟩
  · rintro ⟨A, hA, B, hB, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hA
    obtain ⟨b, hb, rfl⟩ := hB
    exact ⟨⁅a, b⁆, ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩, rfl⟩

private lemma isSolvable_of_derivedSeries_map_incl {K : Type*} {M : Type*} [Field K]
    [LieRing M] [LieAlgebra K M] (L : LieSubalgebra K M)
    (hsolv : LieAlgebra.IsSolvable ((LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl)) :
    LieAlgebra.IsSolvable L := by
  let e : LieAlgebra.derivedSeries K L 1 →ₗ⁅K⁆
      ((LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl) :=
    { toFun := fun z => ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  obtain ⟨k, hk⟩ := hsolv.solvable K
  have hL1 : LieAlgebra.derivedSeries K (LieAlgebra.derivedSeries K L 1) k = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [LieSubmodule.mem_bot]
    have hmem := LieIdeal.derivedSeries_map_le (f := e) k (LieIdeal.mem_map hz)
    rw [hk, LieSubmodule.mem_bot] at hmem
    have hval : (e z).val = 0 := congrArg Subtype.val hmem
    exact Subtype.ext (Subtype.ext hval)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hL1
  refine (LieAlgebra.isSolvable_iff K L).mpr ⟨1 + k, ?_⟩
  rwa [LieAlgebra.derivedSeries_def, add_comm 1 k, LieAlgebra.derivedSeriesOfIdeal_add]

private lemma span_bracket_mapMatrix {K K' : Type*} [Field K] [Field K'] {n : ℕ}
    (ι : K →+* K') (S T : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Submodule.span K'
      {Z | ∃ A ∈ Submodule.span K' ((fun M : Matrix (Fin n) (Fin n) K => M.map ι) '' S),
           ∃ B ∈ Submodule.span K' ((fun M : Matrix (Fin n) (Fin n) K => M.map ι) '' T),
           Z = ⁅A, B⁆} =
    Submodule.span K' ((fun M : Matrix (Fin n) (Fin n) K => M.map ι) ''
      (Submodule.span K {Z | ∃ A ∈ S, ∃ B ∈ T, Z = ⁅A, B⁆} : Set _)) := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    refine lie_mem_of_mem_span ?_ hA hB
    rintro _ ⟨A₀, hA₀, rfl⟩ _ ⟨B₀, hB₀, rfl⟩
    rw [← lieBracket_mapRingHom ι A₀ B₀]
    exact Submodule.subset_span ⟨⁅A₀, B₀⁆, Submodule.subset_span ⟨A₀, hA₀, B₀, hB₀, rfl⟩, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨Z, hZ, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hZ
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      dsimp only
      rw [lieBracket_mapRingHom]
      exact Submodule.subset_span ⟨A.map ι, Submodule.subset_span ⟨A, hA, rfl⟩,
        B.map ι, Submodule.subset_span ⟨B, hB, rfl⟩, rfl⟩
    · dsimp only
      rw [Matrix.map_zero ι (map_zero ι)]
      exact zero_mem _
    · intro Z₁ Z₂ _ _ h₁ h₂
      dsimp only
      rw [Matrix.map_add ι (map_add ι)]
      exact add_mem h₁ h₂
    · intro c Z₁ _ h₁
      have hsm : (c • Z₁).map ι = ι c • Z₁.map ι := Matrix.ext fun _ _ => map_mul ι _ _
      dsimp only
      rw [hsm]
      exact Submodule.smul_mem _ (ι c) h₁

private def matrixLieBaseChange {K K' : Type*} [Field K] [Field K'] {n : ℕ}
    (ι : K →+* K') (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieSubalgebra K' (Matrix (Fin n) (Fin n) K') where
  toSubmodule := Submodule.span K' ((fun M : Matrix (Fin n) (Fin n) K => M.map ι) ''
    (L.toSubmodule : Set _))
  lie_mem' {A B} hA hB := by
    have hmem : ⁅A, B⁆ ∈ Submodule.span K'
        {Z | ∃ A ∈ Submodule.span K' ((fun M : Matrix (Fin n) (Fin n) K => M.map ι) ''
            (L.toSubmodule : Set _)),
          ∃ B ∈ Submodule.span K' ((fun M : Matrix (Fin n) (Fin n) K => M.map ι) ''
            (L.toSubmodule : Set _)), Z = ⁅A, B⁆} :=
      Submodule.subset_span ⟨A, hA, B, hB, rfl⟩
    rw [span_bracket_mapMatrix ι L.toSubmodule L.toSubmodule] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨Z, hZ, rfl⟩
    refine ⟨Z, ?_, rfl⟩
    have hle : Submodule.span K {Z | ∃ A ∈ L.toSubmodule, ∃ B ∈ L.toSubmodule, Z = ⁅A, B⁆} ≤
        L.toSubmodule := Submodule.span_le.mpr (by
      rintro _ ⟨A₀, hA₀, B₀, hB₀, rfl⟩
      exact L.lie_mem hA₀ hB₀)
    exact hle hZ

private lemma derivedSeries_matrixLieBaseChange {K K' : Type*} [Field K] [Field K'] {n : ℕ}
    (ι : K →+* K') (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) (k : ℕ) :
    (LieAlgebra.derivedSeries K' (matrixLieBaseChange ι L) k).toSubmodule.map
        (matrixLieBaseChange ι L).incl.toLinearMap =
      Submodule.span K' ((fun M : Matrix (Fin n) (Fin n) K => M.map ι) ''
        (((LieAlgebra.derivedSeries K L k).toSubmodule.map
          L.incl.toLinearMap : Submodule K _) : Set _)) := by
  induction k with
  | zero =>
    simp only [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero,
      LieSubmodule.top_toSubmodule, Submodule.map_top]
    have hrL : LinearMap.range L.incl.toLinearMap = L.toSubmodule := Submodule.range_subtype _
    have hrLb : LinearMap.range (matrixLieBaseChange ι L).incl.toLinearMap =
        (matrixLieBaseChange ι L).toSubmodule := Submodule.range_subtype _
    rw [hrL, hrLb]
    rfl
  | succ k ih =>
    rw [derivedSeries_succ_map_incl (matrixLieBaseChange ι L) k,
      derivedSeries_succ_map_incl L k, ih, span_bracket_mapMatrix]

private lemma isSolvable_matrixLieBaseChange {K K' : Type*} [Field K] [Field K'] {n : ℕ}
    (ι : K →+* K') (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K))
    (hsolv : LieAlgebra.IsSolvable L) :
    LieAlgebra.IsSolvable (matrixLieBaseChange ι L) := by
  obtain ⟨k, hk⟩ := hsolv.solvable K
  refine (LieAlgebra.isSolvable_iff K' (matrixLieBaseChange ι L)).mpr ⟨k, ?_⟩
  have hmap : (LieAlgebra.derivedSeries K' (matrixLieBaseChange ι L) k).toSubmodule.map
      (matrixLieBaseChange ι L).incl.toLinearMap = ⊥ := by
    rw [derivedSeries_matrixLieBaseChange ι L k, hk, LieSubmodule.bot_toSubmodule,
      Submodule.map_bot, eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Z, hZ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot] at hZ
    subst hZ
    dsimp only
    rw [Matrix.map_zero ι (map_zero ι)]
    exact zero_mem _
  refine eq_bot_iff.mpr fun z hz => (LieSubmodule.mem_bot _).mpr (Subtype.ext ?_)
  exact (Submodule.mem_bot K').mp (hmap ▸ ⟨z, hz, rfl⟩)

private lemma trace_mul_eq_zero_of_isSolvable {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) (hsolv : LieAlgebra.IsSolvable L)
    (X : L) {Y : L} (hY : Y ∈ LieAlgebra.derivedSeries K L 1) :
    (X.val * Y.val).trace = 0 := by
  -- Base-change `L` to `AlgebraicClosure K`, triangularize via Lie's theorem, and compute trace.
  let Kbar := AlgebraicClosure K
  let ι : K →+* Kbar := algebraMap K Kbar
  let Lbar := matrixLieBaseChange ι L
  have : LieAlgebra.IsSolvable Lbar := isSolvable_matrixLieBaseChange ι L hsolv
  obtain ⟨_, ⟨P, hP⟩, _, _⟩ := lie_solvable_triangularization Lbar
  have hX_ut : ∀ i m : Fin n, m.val < i.val + 0 → conjLieEquiv P (X.val.map ι) i m = 0 := by
    intro i m hm
    rw [conjLieEquiv_apply]
    exact hP (X.val.map ι) (Submodule.subset_span ⟨X.val, X.property, rfl⟩) i m
      (Fin.lt_def.mpr (by omega))
  have hY_sut : ∀ m j : Fin n, j.val < m.val + 1 → conjLieEquiv P (Y.val.map ι) m j = 0 := by
    have hY_mem : Y.val.map ι ∈
        (LieAlgebra.derivedSeries Kbar Lbar 1).toSubmodule.map Lbar.incl.toLinearMap := by
      rw [derivedSeries_matrixLieBaseChange ι L 1]
      exact Submodule.subset_span ⟨Y.val, ⟨Y, hY, rfl⟩, rfl⟩
    rcases hY_mem with ⟨Ybar, hYbar, hYeq⟩
    intro m j hmj
    rw [← hYeq]
    exact conjLieEquiv_mem_strictUpperTri_of_mem_derivedSeries_one hP hYbar m j
      (Fin.le_def.mpr (by omega))
  have hPP : P.val * (P⁻¹).val = 1 := congrArg Units.val (mul_inv_cancel P)
  have htr0 : (X.val.map ι * Y.val.map ι).trace = 0 := by
    have hconj_mul : conjLieEquiv P (X.val.map ι) * conjLieEquiv P (Y.val.map ι) =
        (P⁻¹).val * (X.val.map ι * Y.val.map ι) * P.val := by
      rw [conjLieEquiv_apply, conjLieEquiv_apply]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P.val (P⁻¹).val, hPP, Matrix.one_mul]
    have htr_conj : ((P⁻¹).val * (X.val.map ι * Y.val.map ι) * P.val).trace =
        (X.val.map ι * Y.val.map ι).trace := by
      rw [Matrix.trace_mul_cycle, hPP, Matrix.one_mul]
    rw [← htr_conj, ← hconj_mul, Matrix.trace]
    exact Finset.sum_eq_zero fun i _ => matrix_mul_vanish_of_shift hX_ut hY_sut (by omega)
  have hmap_tr : ι ((X.val * Y.val).trace) = (X.val.map ι * Y.val.map ι).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul,
      Matrix.map_apply]
  exact ι.injective ((hmap_tr.trans htr0).trans (map_zero ι).symm)

private lemma trace_toLinAlgEquiv' {K : Type u} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    LinearMap.trace K (Fin n → K) (Matrix.toLinAlgEquiv' M) = M.trace := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))]
  congr 1
  ext i j
  simp

private lemma isSolvable_of_trace_mul_eq_zero {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K))
    (htr : ∀ X : L, ∀ Y ∈ LieAlgebra.derivedSeries K L 1, (X.val * Y.val).trace = 0) :
    LieAlgebra.IsSolvable L := by
  let DM : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
    (LieAlgebra.derivedSeries K L 1).toLieSubalgebra.map L.incl
  have htf0 : LieModule.traceForm K DM (MatVec K n) = 0 := by
    ext x y
    rw [LieModule.traceForm_apply_apply, LinearMap.zero_apply, LinearMap.zero_apply]
    have hcomp : (LieModule.toEnd K DM (MatVec K n) x).comp
        (LieModule.toEnd K DM (MatVec K n) y) = Matrix.toLinAlgEquiv' (x.val * y.val) := by
      rw [map_mul]
      rfl
    rw [hcomp, show LinearMap.trace K (MatVec K n) (Matrix.toLinAlgEquiv' (x.val * y.val)) =
      (x.val * y.val).trace from trace_toLinAlgEquiv' (x.val * y.val)]
    rcases x.property with ⟨x', _, hx'⟩
    rcases y.property with ⟨y', hy', hy'eq⟩
    rw [← hx', ← hy'eq]
    exact htr x' y' hy'
  have : IsNoetherian K (MatVec K n) := inferInstanceAs (IsNoetherian K (Fin n → K))
  have : Module.Free K (MatVec K n) := inferInstanceAs (Module.Free K (Fin n → K))
  have hnilDD : LieModule.IsNilpotent (LieAlgebra.derivedSeries K DM 1) (MatVec K n) :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf0
  let DDM : LieSubalgebra K (Matrix (Fin n) (Fin n) K) :=
    (LieAlgebra.derivedSeries K DM 1).toLieSubalgebra.map DM.incl
  have hDDM_nil : ∀ Z ∈ DDM, IsNilpotent Z := by
    rintro Z ⟨z, hz, rfl⟩
    obtain ⟨m, hm⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent K
      (LieAlgebra.derivedSeries K DM 1) (MatVec K n) ⟨z, hz⟩
    refine ⟨m, (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective ?_⟩
    rw [map_pow, map_zero]
    exact hm
  have hDDM_solv : LieAlgebra.IsSolvable DDM := (LieAlgebra.isSolvable_iff K DDM).mpr ⟨n - 1,
    le_bot_iff.mp ((LieModule.derivedSeries_le_lowerCentralSeries K DDM (n - 1)).trans
      (le_of_eq (engel_matrix_triangularization DDM hDDM_nil).right.right.right))⟩
  exact isSolvable_of_derivedSeries_map_incl L (isSolvable_of_derivedSeries_map_incl DM hDDM_solv)

/-! ### Cartan's criteria and semisimple decomposition -/

/-- **Cartan's trace criterion for solvability (1894, `iff`):** a matrix Lie subalgebra `L` over a
characteristic-zero field `K` is solvable iff `Tr(X * Y) = 0` for all `X ∈ L` and `Y ∈ [L, L]`. -/
theorem cartan_matrix_solvable_iff_trace_eq_zero {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : LieSubalgebra K (Matrix (Fin n) (Fin n) K)) :
    LieAlgebra.IsSolvable L ↔
      ∀ X : L, ∀ Y ∈ LieAlgebra.derivedSeries K L 1, (X.val * Y.val).trace = 0 :=
  ⟨fun hsolv X _ hY => trace_mul_eq_zero_of_isSolvable L hsolv X hY,
    isSolvable_of_trace_mul_eq_zero L⟩

/-- **Cartan's Killing-form criterion for solvability (1894, `iff`):** a finite-dimensional Lie
algebra over a characteristic-zero field `K` is solvable iff its Killing form vanishes on
`L × [L, L]` (supplying the converse to Mathlib's
`LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero`). -/
theorem cartan_isSolvable_iff_killingForm_eq_zero {K : Type u} {L : Type v} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    LieAlgebra.IsSolvable L ↔
      ∀ x : L, ∀ y ∈ LieAlgebra.derivedSeries K L 1, killingForm K L x y = 0 := by
  constructor
  · intro hsolv x y hy
    let d := Module.finrank K L
    let b : Module.Basis (Fin d) K L := Module.finBasis K L
    let toMat : Module.End K L ≃ₐ[K] Matrix (Fin d) (Fin d) K := LinearMap.toMatrixAlgEquiv b
    let adMat : L →ₗ⁅K⁆ Matrix (Fin d) (Fin d) K :=
      { toFun := fun a => toMat (LieAlgebra.ad K L a)
        map_add' := fun a c => by rw [map_add, map_add]
        map_smul' := fun c a => by
          rw [map_smul, map_smul]
          rfl
        map_lie' := fun {a c} => by
          rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul] }
    let M : LieSubalgebra K (Matrix (Fin d) (Fin d) K) := adMat.range
    let adSurj : L →ₗ⁅K⁆ M := adMat.rangeRestrict
    have : LieAlgebra.IsSolvable M :=
      Function.Surjective.lieAlgebra_isSolvable (f := adSurj) fun ⟨_, ⟨a, rfl⟩⟩ => ⟨a, rfl⟩
    have htr0 := (cartan_matrix_solvable_iff_trace_eq_zero M).mp this
      (adSurj x) (adSurj y) (LieIdeal.derivedSeries_map_le (f := adSurj) 1 (LieIdeal.mem_map hy))
    rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K b,
      show LinearMap.toMatrix b b ((LieAlgebra.ad K L x).comp (LieAlgebra.ad K L y)) =
        adMat x * adMat y from map_mul toMat (LieAlgebra.ad K L x) (LieAlgebra.ad K L y)]
    exact htr0
  · exact LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := K) (L := L)

private lemma semisimple_derivedSeries_one_eq_top {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [LieAlgebra.IsSemisimple K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ := by
  rw [eq_top_iff, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := K) (L := L)]
  refine sSup_le fun I hI => ?_
  have hne : ⁅I, I⁆ ≠ ⊥ := fun hbot =>
    LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI ⟨fun x y => Subtype.ext
      ((LieSubmodule.mem_bot _).mp (hbot ▸ LieSubmodule.lie_mem_lie x.property y.property))⟩
  have heq : ⁅I, I⁆ = I :=
    (hI.le_iff.mp (le_trans (LieSubmodule.lie_le_inf I I) inf_le_right)).resolve_left hne
  rw [← heq, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.toSubmodule_le_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a.val) (LieSubmodule.mem_top b.val)

private lemma semisimple_ideal_atom_decomp {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] :
    ∀ (d : ℕ) (M : LieIdeal K L), Module.finrank K M = d →
      ∃ (r : ℕ) (S : Fin r → LieIdeal K L),
        (∀ i : Fin r, IsAtom (S i)) ∧
        (⨆ i : Fin r, S i) = M ∧
        ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M hd
    classical
    by_cases hMbot : M = ⊥
    · subst hMbot
      exact ⟨0, Fin.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩
    · -- Pick a minimal-dimension nonzero ideal `I ≤ M`; it is necessarily an atom.
      let Sset : Set ℕ :=
        {m : ℕ | ∃ I : LieIdeal K L, I ≤ M ∧ I ≠ ⊥ ∧ Module.finrank K I = m}
      have hSset_ne : Sset.Nonempty := ⟨d, M, le_rfl, hMbot, hd⟩
      let m₀ := Nat.find hSset_ne
      obtain ⟨I, hIM, hIne, hIdim⟩ := Nat.find_spec hSset_ne
      have hIatom : IsAtom I := ⟨hIne, fun J hJlt => by
        by_contra hJne
        have hge : m₀ ≤ Module.finrank K J :=
          Nat.find_min' hSset_ne ⟨J, hJlt.le.trans hIM, hJne, rfl⟩
        have hlt : Module.finrank K J < Module.finrank K I :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun x hx => hJlt.le hx) fun heq =>
            hJlt.ne (LieSubmodule.toSubmodule_injective heq))
        omega⟩
      -- Split `M = I ⊕ M'` via the complemented ideal lattice of a semisimple Lie algebra.
      let M' : LieIdeal K L := M ⊓ Iᶜ
      have hsup : I ⊔ M' = M := by
        dsimp only [M']
        rw [sup_inf_left, sup_compl_eq_top, inf_top_eq, sup_eq_right.mpr hIM]
      have hdisjIM' : Disjoint I M' := disjoint_compl_right.mono_right inf_le_right
      have hIpos : 0 < Module.finrank K I := Nat.pos_of_ne_zero fun h0 =>
        hIne (LieSubmodule.toSubmodule_injective
          ((Submodule.finrank_eq_zero.mp h0).trans LieSubmodule.bot_toSubmodule.symm))
      have hM'_lt : Module.finrank K M' < d := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq I.toSubmodule M'.toSubmodule
        have hinf : I.toSubmodule ⊓ M'.toSubmodule = ⊥ :=
          (LieSubmodule.inf_toSubmodule I M').symm.trans
            (hdisjIM'.eq_bot ▸ LieSubmodule.bot_toSubmodule)
        rw [← LieSubmodule.sup_toSubmodule, hsup, hinf, finrank_bot, add_zero] at hadd
        have hadd' : Module.finrank K M = Module.finrank K I + Module.finrank K M' := hadd
        omega
      obtain ⟨r', S', hS'_atom, hS'_sup, hS'_disj⟩ := ih (Module.finrank K M') hM'_lt M' rfl
      let S : Fin (r' + 1) → LieIdeal K L := Fin.cons I S'
      refine ⟨r' + 1, S, fun i => Fin.cases hIatom hS'_atom i, ?_, fun i => Fin.cases ?_ ?_ i⟩
      · have hsup_all : (⨆ i : Fin (r' + 1), S i) = I ⊔ ⨆ j : Fin r', S' j := le_antisymm
          (iSup_le fun i => Fin.cases le_sup_left (fun j => le_sup_of_le_right (le_iSup S' j)) i)
          (sup_le (le_iSup S 0) (iSup_le fun j => le_iSup S j.succ))
        rw [hsup_all, hS'_sup, hsup]
      · refine hdisjIM'.mono_right (iSup_le fun j => Fin.cases (by simp) (fun j' => ?_) j)
        simp only [Fin.succ_ne_zero, ↓reduceIte, S, Fin.cons_succ]
        exact hS'_sup ▸ le_iSup S' j'
      · intro i'
        have hle : (⨆ j : Fin (r' + 1), if j = i'.succ then (⊥ : LieIdeal K L) else S j) ≤
            I ⊔ ⨆ j' : Fin r', if j' = i' then (⊥ : LieIdeal K L) else S' j' := by
          refine iSup_le fun j => Fin.cases ?_ (fun j' => ?_) j
          · simp only [(Fin.succ_ne_zero i').symm, ↓reduceIte, S, Fin.cons_zero]
            exact le_sup_left
          · by_cases hji : j' = i'
            · subst hji
              simp
            · rw [ite_eq_right (mt Fin.succ_inj.mp hji)]
              exact le_sup_of_le_right (le_iSup_of_le j' (ite_eq_right hji).ge)
        refine Disjoint.mono_right hle (disjoint_iff.mpr ?_)
        rw [inf_sup_left]
        have h1 : S' i' ⊓ I = ⊥ := (hdisjIM'.symm.mono_left (hS'_sup ▸ le_iSup S' i')).eq_bot
        simp only [S, Fin.cons_succ, h1, (hS'_disj i').eq_bot, bot_sup_eq]

/-- **Perfection and finite simple-ideal direct-sum decomposition under
`LieAlgebra.IsSemisimple`:** over any field `K`, a finite-dimensional Lie algebra `L` satisfying
Mathlib's `LieAlgebra.IsSemisimple K L` satisfies `[L, L] = L`
(`LieAlgebra.derivedSeries K L 1 = ⊤`) and decomposes as a finite internal direct sum of simple
(minimal non-abelian) ideals.

Note on scope: Mathlib defines `LieAlgebra.IsSemisimple K L` directly as an internal direct sum of
non-abelian atomic ideals, which is strictly stronger than `LieAlgebra.HasTrivialRadical K L`
(no nonzero solvable ideals) in positive characteristic; see the docstrings of
`LieAlgebra.IsSemisimple` and `LieAlgebra.HasTrivialRadical`. Over a field of characteristic zero,
the two coincide via Cartan's criterion and Dieudonné's (1953) non-degenerate invariant-form
theorem; see `hasTrivialRadical_derivedSeries_one_eq_top_and_decomp`. -/
theorem semisimple_derivedSeries_one_eq_top_and_decomp {K : Type u} {L : Type v} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] :
    LieAlgebra.derivedSeries K L 1 = ⊤ ∧
    ∃ (r : ℕ) (S : Fin r → LieIdeal K L),
      (∀ i : Fin r, IsAtom (S i) ∧ LieAlgebra.IsSimple K (S i)) ∧
      (⨆ i : Fin r, S i) = ⊤ ∧
      ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j) := by
  obtain ⟨r, S, hS_atom, hS_sup, hS_disj⟩ :=
    semisimple_ideal_atom_decomp (K := K) (L := L) (Module.finrank K (⊤ : LieIdeal K L)) ⊤ rfl
  exact ⟨semisimple_derivedSeries_one_eq_top, r, S,
    fun i => ⟨hS_atom i, LieAlgebra.IsSemisimple.isSimple_of_isAtom (S i) (hS_atom i)⟩,
    hS_sup, hS_disj⟩

/-- **Characteristic-zero Cartan-Dieudonné semisimplicity and finite simple-ideal decomposition:**
over any characteristic-zero field `K`, a finite-dimensional Lie algebra `L` with trivial solvable
radical (`LieAlgebra.HasTrivialRadical K L`) has non-degenerate Killing form
(`LieAlgebra.IsKilling K L`, by Cartan's criterion for semisimplicity,
`LieAlgebra.HasTrivialRadical.instIsKilling`), is therefore semisimple in Mathlib's sense
(`LieAlgebra.IsSemisimple K L`, by J. Dieudonné's 1953 non-degenerate invariant-form theorem via
`LieAlgebra.InvariantForm.isSemisimple_of_nondegenerate` and
`LieAlgebra.IsKilling.instSemisimple`), satisfies `[L, L] = L`, and decomposes as a finite
internal direct sum of simple ideals. -/
theorem hasTrivialRadical_derivedSeries_one_eq_top_and_decomp {K : Type u} {L : Type v} [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [LieAlgebra.HasTrivialRadical K L] :
    LieAlgebra.IsKilling K L ∧
    LieAlgebra.IsSemisimple K L ∧
    LieAlgebra.derivedSeries K L 1 = ⊤ ∧
    ∃ (r : ℕ) (S : Fin r → LieIdeal K L),
      (∀ i : Fin r, IsAtom (S i) ∧ LieAlgebra.IsSimple K (S i)) ∧
      (⨆ i : Fin r, S i) = ⊤ ∧
      ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j) := by
  have : LieAlgebra.IsKilling K L := inferInstance
  have : LieAlgebra.IsSemisimple K L := inferInstance
  exact ⟨inferInstance, inferInstance, semisimple_derivedSeries_one_eq_top_and_decomp⟩

/-! ### Standard Chevalley basis of `sl_2(K)` and concrete Cartan witnesses -/

variable {K : Type u} [Field K]

/-- Standard Chevalley raising element `E = E_{0,1}` in `LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisE (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.single (R := K) (0 : Fin 2) 1 (by decide) 1

/-- Standard Chevalley lowering element `F = E_{1,0}` in `LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisF (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.single (R := K) (1 : Fin 2) 0 (by decide) 1

/-- Standard Chevalley Cartan element `H = E_{0,0} - E_{1,1}` in
`LieAlgebra.SpecialLinear.sl (Fin 2) K`. -/
@[expose] def sl2BasisH (K : Type u) [Field K] : LieAlgebra.SpecialLinear.sl (Fin 2) K :=
  LieAlgebra.SpecialLinear.singleSubSingle (R := K) (0 : Fin 2) 1 1

/-- Commutation relations `[H, E] = 2 E`, `[H, F] = -2 F`, `[E, F] = H` in `sl_2(K)`. -/
lemma sl2_brackets (K : Type u) [Field K] :
    ⁅sl2BasisH K, sl2BasisE K⁆ = (2 : K) • sl2BasisE K ∧
    ⁅sl2BasisH K, sl2BasisF K⁆ = (-2 : K) • sl2BasisF K ∧
    ⁅sl2BasisE K, sl2BasisF K⁆ = sl2BasisH K := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext
    ext i j
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisE, sl2BasisH, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply Subtype.ext
    ext i j
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisF, sl2BasisH, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · apply Subtype.ext
    ext i j
    rw [LieSubalgebra.coe_bracket, Ring.lie_def]
    fin_cases i <;> fin_cases j <;>
      simp [sl2BasisE, sl2BasisF, sl2BasisH]

/-- Chevalley coordinate decomposition of any element of `sl_2(K)`. -/
lemma sl2_decomp (x : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    x = x.val 0 1 • sl2BasisE K + x.val 1 0 • sl2BasisF K + x.val 0 0 • sl2BasisH K := by
  have htr : x.val 0 0 + x.val 1 1 = 0 := by
    have hx : x.val.trace = 0 := x.property
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hx
  have h11 : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right htr
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2BasisE, sl2BasisF, sl2BasisH, h11]

private lemma matrix_double_lie_single_apply {F : Type u} [Field F] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) F) (a b : Fin n) :
    ⁅X, ⁅Y, Matrix.single a b (1 : F)⁆⁆ a b =
      (X * Y) a a - X a a * Y b b - Y a a * X b b + (Y * X) b b := by
  have hstep : ⁅X, ⁅Y, Matrix.single a b (1 : F)⁆⁆ =
      (X * Y) * Matrix.single a b 1 - X * Matrix.single a b 1 * Y -
        Y * Matrix.single a b 1 * X + Matrix.single a b 1 * (Y * X) := by
    rw [Ring.lie_def, Ring.lie_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hmid : ∀ A B : Matrix (Fin n) (Fin n) F,
      (A * Matrix.single a b (1 : F) * B) a b = A a a * B b b := fun A B => by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [Matrix.mul_single_apply_same, mul_one]
    · exact fun m _ hmb => by rw [Matrix.mul_single_apply_of_ne (1 : F) a b a m hmb A, zero_mul]
    · exact fun hb => absurd (Finset.mem_univ b) hb
  rw [hstep, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_single_apply_same,
    Matrix.single_mul_apply_same, mul_one, one_mul, hmid, hmid]

/-- Killing form formula `κ(x, y) = 2 n · Tr(x * y)` on `sl (Fin n) F` over any field `F`. -/
private lemma killingForm_sl_eq {F : Type u} [Field F] {n : ℕ}
    (x y : LieAlgebra.SpecialLinear.sl (Fin n) F) :
    killingForm F (LieAlgebra.SpecialLinear.sl (Fin n) F) x y =
      (2 * (n : F)) * (x.val * y.val).trace := by
  let L := LieAlgebra.SpecialLinear.sl (Fin n) F
  let adM : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun Z => ⁅x.val, ⁅y.val, Z⁆⁆
      map_add' := fun Z₁ Z₂ => by rw [lie_add, lie_add]
      map_smul' := fun c Z => by
        rw [lie_smul, lie_smul]
        rfl }
  have hadM_mem : ∀ Z, adM Z ∈ L.toSubmodule := fun Z => L.lie_mem x.property (by
    have htr : (y.val * Z - Z * y.val).trace = 0 := by
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    exact htr)
  let stdM : Module.Basis (Fin n × Fin n) F (Matrix (Fin n) (Fin n) F) :=
    Matrix.stdBasis F (Fin n) (Fin n)
  have htr_M : LinearMap.trace F (Matrix (Fin n) (Fin n) F) adM =
      (2 * (n : F)) * (x.val * y.val).trace := by
    rw [LinearMap.trace_eq_matrix_trace F stdM, Matrix.trace]
    have hdiag : ∀ p : Fin n × Fin n,
        LinearMap.toMatrix stdM stdM adM p p =
          (x.val * y.val) p.fst p.fst - x.val p.fst p.fst * y.val p.snd p.snd -
            y.val p.fst p.fst * x.val p.snd p.snd + (y.val * x.val) p.snd p.snd := by
      rintro ⟨a, b⟩
      rw [LinearMap.toMatrix_apply,
        show stdM.repr (adM (stdM (a, b))) (a, b) = adM (stdM (a, b)) a b by
          simp [stdM, Matrix.stdBasis], Matrix.stdBasis_eq_single]
      exact matrix_double_lie_single_apply x.val y.val a b
    simp_rw [Matrix.diag_apply, hdiag, Fintype.sum_prod_type]
    have hx0 : x.val.trace = 0 := x.property
    have htot : ∑ a : Fin n, ∑ b : Fin n,
        ((x.val * y.val) a a - x.val a a * y.val b b -
          y.val a a * x.val b b + (y.val * x.val) b b) =
        (n : F) * (x.val * y.val).trace + (n : F) * (y.val * x.val).trace -
          x.val.trace * y.val.trace - y.val.trace * x.val.trace := by
      sum_ring [Fintype.card_fin, Matrix.trace, Matrix.diag_apply]
    rw [htot, hx0, Matrix.trace_mul_comm y.val x.val]
    ring
  let f : Matrix (Fin n) (Fin n) F →ₗ[F] L := adM.codRestrict L.toSubmodule hadM_mem
  let g : L →ₗ[F] Matrix (Fin n) (Fin n) F := L.toSubmodule.subtype
  have hfg : f.comp g = (LieAlgebra.ad F L x).comp (LieAlgebra.ad F L y) :=
    LinearMap.ext fun _ => rfl
  have hgf : g.comp f = adM := LinearMap.ext fun _ => rfl
  rw [killingForm_apply_apply, ← hfg, ← LinearMap.trace_comp_comm' f g, hgf, htr_M]

private lemma sl2_isSimple (K : Type u) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) := by
  set L := LieAlgebra.SpecialLinear.sl (Fin 2) K
  obtain ⟨hHE, hHF, hEF⟩ := sl2_brackets K
  have hnonab : ¬ IsLieAbelian L := fun hab => by
    have h00 := congrFun (congrFun (congrArg Subtype.val (hEF.symm.trans (hab.trivial _ _))) 0) 0
    simp [sl2BasisH] at h00
  refine ⟨fun J => ?_, hnonab⟩
  by_cases hJbot : J = ⊥
  · exact Or.inl hJbot
  · right
    obtain ⟨v, hvJ, hv0⟩ : ∃ v ∈ J, v ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hJbot (eq_bot_iff.mpr fun x hx => (LieSubmodule.mem_bot _).mpr (hnone x hx))
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have hmem_of_smul : ∀ {c : K} {x : L}, c ≠ 0 → c • x ∈ J → x ∈ J := fun {c _} hc hx => by
      simpa [smul_smul, inv_mul_cancel₀ hc] using J.smul_mem c⁻¹ hx
    have hgen_E : sl2BasisE K ∈ J → J = ⊤ := fun hE => by
      have hH : sl2BasisH K ∈ J := by
        rw [← hEF, ← lie_skew]
        exact J.neg_mem (J.lie_mem hE)
      have hF : sl2BasisF K ∈ J := hmem_of_smul (neg_ne_zero.mpr h2ne) (by
        rw [← hHF, ← lie_skew]
        exact J.neg_mem (J.lie_mem hH))
      refine eq_top_iff.mpr fun x _ => sl2_decomp x ▸
        add_mem (add_mem (J.smul_mem _ hE) (J.smul_mem _ hF)) (J.smul_mem _ hH)
    have hEH : ⁅sl2BasisE K, sl2BasisH K⁆ = (-2 : K) • sl2BasisE K := by
      rw [← lie_skew, hHE, ← neg_smul]
    have h1 : ⁅sl2BasisE K, v⁆ ∈ J := J.lie_mem hvJ
    have h2 : ⁅sl2BasisE K, ⁅sl2BasisE K, v⁆⁆ ∈ J := J.lie_mem h1
    have hv_eq : ⁅sl2BasisE K, v⁆ =
        v.val 1 0 • sl2BasisH K + (-2 * v.val 0 0) • sl2BasisE K := by
      conv_lhs => rw [sl2_decomp v]
      simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, hEF, hEH, smul_smul]
      ring_nf
    have hv2_eq : ⁅sl2BasisE K, ⁅sl2BasisE K, v⁆⁆ = (-2 * v.val 1 0) • sl2BasisE K := by
      rw [hv_eq, lie_add, lie_smul, lie_smul, lie_self, smul_zero, add_zero, hEH, smul_smul]
      ring_nf
    by_cases h10 : v.val 1 0 = 0
    · by_cases h00 : v.val 0 0 = 0
      · have h01 : v.val 0 1 ≠ 0 := fun h01 => hv0 (by
          rw [sl2_decomp v, h01, h10, h00]
          simp)
        have hvE : v = v.val 0 1 • sl2BasisE K := by
          conv_lhs => rw [sl2_decomp v]
          rw [h10, h00, zero_smul, zero_smul, add_zero, add_zero]
        exact hgen_E (hmem_of_smul h01 (hvE ▸ hvJ))
      · rw [hv_eq, h10, zero_smul, zero_add] at h1
        exact hgen_E (hmem_of_smul (mul_ne_zero (neg_ne_zero.mpr h2ne) h00) h1)
    · exact hgen_E (hmem_of_smul (mul_ne_zero (neg_ne_zero.mpr h2ne) h10) (hv2_eq ▸ h2))

private lemma cartan_sl2_witness (K : Type u) [Field K] [CharZero K] :
    (Matrix.of fun i j =>
      killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)).det = -128 ∧
    LieAlgebra.IsKilling K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
    LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
    LieAlgebra.derivedSeries K (LieAlgebra.SpecialLinear.sl (Fin 2) K) 1 = ⊤ := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) K
  have hE_val : (sl2BasisE K).val = Matrix.single 0 1 1 := rfl
  have hF_val : (sl2BasisF K).val = Matrix.single 1 0 1 := rfl
  have hH_val : (sl2BasisH K).val = Matrix.single 0 0 1 - Matrix.single 1 1 1 := rfl
  have htrE : ∀ x : L, ((sl2BasisE K).val * x.val).trace = x.val 1 0 := fun x => by
    rw [hE_val, Matrix.trace_single_mul, one_smul]
  have htrF : ∀ x : L, ((sl2BasisF K).val * x.val).trace = x.val 0 1 := fun x => by
    rw [hF_val, Matrix.trace_single_mul, one_smul]
  have htrH : ∀ x : L, ((sl2BasisH K).val * x.val).trace = x.val 0 0 - x.val 1 1 := fun x => by
    rw [hH_val, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_single_mul,
      Matrix.trace_single_mul, one_smul, one_smul]
  have hdet : (Matrix.of fun i j =>
      killingForm K L (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
        (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)).det = -128 := by
    rw [Matrix.det_fin_three]
    simp only [L, Matrix.of_apply, killingForm_sl_eq,
      show (![sl2BasisE K, sl2BasisF K, sl2BasisH K] : Fin 3 → L) 0 = sl2BasisE K from rfl,
      show (![sl2BasisE K, sl2BasisF K, sl2BasisH K] : Fin 3 → L) 1 = sl2BasisF K from rfl,
      show (![sl2BasisE K, sl2BasisF K, sl2BasisH K] : Fin 3 → L) 2 = sl2BasisH K from rfl,
      htrE, htrF, htrH]
    simp only [hE_val, hF_val, hH_val, Matrix.sub_apply, Matrix.single_apply, Fin.isValue,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      and_self, and_false, false_and, ↓reduceIte]
    norm_num
  -- Nondegeneracy of the Killing form (`IsKilling`) directly from `κ(x, y) = 4 Tr(x * y)`.
  have hKil : LieAlgebra.IsKilling K L := by
    refine ⟨?_⟩
    ext x
    simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_bot]
    refine ⟨fun hx => ?_, fun h => by
      subst h
      intro y _
      simp⟩
    have htr : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right (by
      have hxp : x.val.trace = 0 := x.property
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hxp)
    have h4ne : (2 * ((2 : ℕ) : K)) ≠ 0 := by norm_num
    have htr0 : ∀ a : L, (a.val * x.val).trace = 0 := fun a =>
      (mul_eq_zero.mp ((killingForm_sl_eq a x).symm.trans
        (hx a (LieSubmodule.mem_top _)))).resolve_left h4ne
    have hx10 : x.val 1 0 = 0 := (htrE x).symm.trans (htr0 (sl2BasisE K))
    have hx01 : x.val 0 1 = 0 := (htrF x).symm.trans (htr0 (sl2BasisF K))
    have hx00 : x.val 0 0 = 0 := by
      have h2x : x.val 0 0 - -x.val 0 0 = 0 := htr ▸ (htrH x).symm.trans (htr0 (sl2BasisH K))
      have h2 : (2 : K) * x.val 0 0 = 0 := by linear_combination h2x
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [sl2_decomp x, hx01, hx10, hx00, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  exact ⟨hdet, hKil, sl2_isSimple K, semisimple_derivedSeries_one_eq_top (K := K) (L := L)⟩

private lemma cartan_heisenberg_witness (K : Type u) [Field K] [CharZero K] :
    LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ ∧
    LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ ∧
    LieRing.IsNilpotent (strictUpperTri K 3) ∧
    ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) ∧
    killingForm K (strictUpperTri K 3) = 0 := by
  have hs := engel_strictUpperTri_sharp K 3
  have hlcs1_ne : LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ :=
    hs.right.right.right (by decide)
  have hlcs2 : LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ :=
    (engel_matrix_triangularization (strictUpperTri K 3) fun X hX =>
      ⟨3, hs.right.left X hX⟩).right.right.right
  have hnil : LieRing.IsNilpotent (strictUpperTri K 3) :=
    (LieModule.isNilpotent_iff K (strictUpperTri K 3) (strictUpperTri K 3)).mpr ⟨2, hlcs2⟩
  have hkill0 : killingForm K (strictUpperTri K 3) = 0 := by
    ext x y
    rw [killingForm_apply_apply]
    have hcomp : (LieAlgebra.ad K (strictUpperTri K 3) x).comp
        (LieAlgebra.ad K (strictUpperTri K 3) y) = 0 := LinearMap.ext fun z => by
      have h1 : ⁅y, z⁆ ∈ LieModule.lowerCentralSeries K (strictUpperTri K 3)
          (strictUpperTri K 3) 1 := by
        rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top z)
      have h2 : ⁅x, ⁅y, z⁆⁆ ∈ LieModule.lowerCentralSeries K (strictUpperTri K 3)
          (strictUpperTri K 3) 2 := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) h1
      exact (LieSubmodule.mem_bot _).mp (hlcs2 ▸ h2)
    rw [hcomp, map_zero]
    rfl
  have hnot_tr : ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) := fun hTR => by
    have hKil : LieAlgebra.IsKilling K (strictUpperTri K 3) :=
      (LieAlgebra.hasTrivialRadical_iff_isKilling K (strictUpperTri K 3)).mp hTR
    let e01 : strictUpperTri K 3 :=
      ⟨Matrix.single (0 : Fin 3) 1 (1 : K), fun i j hij => by
        simp only [Matrix.single, Matrix.of_apply]
        exact ite_eq_right fun ⟨ha, hb⟩ => absurd (hb ▸ ha ▸ hij) (by decide)⟩
    have hmem : e01 ∈ LieIdeal.killingCompl K (strictUpperTri K 3) ⊤ :=
      (LieIdeal.mem_killingCompl ..).mpr fun y _ => by
        rw [hkill0]
        rfl
    rw [hKil.killingCompl_top_eq_bot, LieSubmodule.mem_bot] at hmem
    have h01 := congrFun (congrFun (congrArg Subtype.val hmem) 0) 1
    simp [e01] at h01
  exact ⟨hlcs1_ne, hlcs2, hnil, hnot_tr, hkill0⟩

private lemma lieBracket_single_single {n : ℕ} (a b c d : Fin n) :
    ⁅Matrix.single a b (1 : K), Matrix.single c d (1 : K)⁆ =
      (if b = c then Matrix.single a d (1 : K) else 0) -
        (if d = a then Matrix.single c b (1 : K) else 0) := by
  rw [Ring.lie_def]
  congr 1
  · split_ifs with hbc
    · subst hbc
      rw [Matrix.single_mul_single_same, one_mul]
    · exact Matrix.single_mul_single_of_ne (1 : K) a b c hbc (1 : K)
  · split_ifs with hda
    · subst hda
      rw [Matrix.single_mul_single_same, one_mul]
    · exact Matrix.single_mul_single_of_ne (1 : K) c d a hda (1 : K)

private lemma sl3_finrank_eq_eight (F : Type u) [Field F] :
    Module.finrank F (LieAlgebra.SpecialLinear.sl (Fin 3) F) = 8 := by
  set trLin : Matrix (Fin 3) (Fin 3) F →ₗ[F] F := Matrix.traceLinearMap (Fin 3) F F
  set L := LieAlgebra.SpecialLinear.sl (Fin 3) F
  have hsurj : LinearMap.range trLin = ⊤ := eq_top_iff.mpr fun c _ =>
    ⟨Matrix.single (0 : Fin 3) 0 c, by simp [trLin, Matrix.trace]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker trLin
  have hmat9 : Module.finrank F (Matrix (Fin 3) (Fin 3) F) = 9 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  have hker : LinearMap.ker trLin = L.toSubmodule := rfl
  rw [hsurj, finrank_top, Module.finrank_self, hmat9, hker] at hrn
  exact (by omega : Module.finrank F L.toSubmodule = 8)

private lemma sl3_derivedSeries_one_eq_top (F : Type u) [Field F] :
    LieAlgebra.derivedSeries F (LieAlgebra.SpecialLinear.sl (Fin 3) F) 1 = ⊤ := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 3) F
  let eij (i j : Fin 3) (h : i ≠ j) : L :=
    LieAlgebra.SpecialLinear.single (R := F) i j h 1
  let h01 : L := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (0 : Fin 3) 1 1
  let h12 : L := LieAlgebra.SpecialLinear.singleSubSingle (R := F) (1 : Fin 3) 2 1
  have hbr_mem : ∀ a b : L, ⁅a, b⁆ ∈ LieAlgebra.derivedSeries F L 1 := fun a b => by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
  have heij_mem : ∀ (i k j : Fin 3) (hik : i ≠ k) (hkj : k ≠ j) (hij : i ≠ j),
      eij i j hij ∈ LieAlgebra.derivedSeries F L 1 := fun i k j hik hkj hij => by
    have h : ⁅eij i k hik, eij k j hkj⁆ = eij i j hij := Subtype.ext (by
      rw [LieSubalgebra.coe_bracket]
      dsimp only [eij]
      rw [LieAlgebra.SpecialLinear.val_single, LieAlgebra.SpecialLinear.val_single,
        LieAlgebra.SpecialLinear.val_single, lieBracket_single_single, ite_eq_left rfl,
        ite_eq_right hij.symm, sub_zero])
    exact h ▸ hbr_mem _ _
  have hdiag_mem : ∀ (i j : Fin 3) (hij : i ≠ j),
      LieAlgebra.SpecialLinear.singleSubSingle (R := F) i j 1 ∈
        LieAlgebra.derivedSeries F L 1 := fun i j hij => by
    have h : ⁅eij i j hij, eij j i hij.symm⁆ =
        LieAlgebra.SpecialLinear.singleSubSingle (R := F) i j 1 := Subtype.ext (by
      rw [LieSubalgebra.coe_bracket]
      dsimp only [eij]
      rw [LieAlgebra.SpecialLinear.val_single, LieAlgebra.SpecialLinear.val_single,
        LieAlgebra.SpecialLinear.val_singleSubSingle, lieBracket_single_single, ite_eq_left rfl,
        ite_eq_left rfl])
    exact h ▸ hbr_mem _ _
  -- Expand an arbitrary traceless `3 × 3` matrix in the 8 Chevalley generators.
  have hB_span : ∀ x : L, x =
      x.val 0 1 • eij 0 1 (by decide) + x.val 0 2 • eij 0 2 (by decide) +
      x.val 1 0 • eij 1 0 (by decide) + x.val 1 2 • eij 1 2 (by decide) +
      x.val 2 0 • eij 2 0 (by decide) + x.val 2 1 • eij 2 1 (by decide) +
      x.val 0 0 • h01 + (-x.val 2 2) • h12 := fun x => by
    have htr : x.val 0 0 + x.val 1 1 + x.val 2 2 = 0 := by
      have hx : x.val.trace = 0 := x.property
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using hx
    apply Subtype.ext
    ext i j
    simp only [AddMemClass.coe_add, SetLike.val_smul, eij, h01, h12,
      LieAlgebra.SpecialLinear.val_single, LieAlgebra.SpecialLinear.val_singleSubSingle,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp
    linear_combination htr
  refine eq_top_iff.mpr fun x _ => hB_span x ▸ ?_
  let D := LieAlgebra.derivedSeries F L 1
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (D.smul_mem _ (heij_mem 0 2 1 (by decide) (by decide) (by decide)))
    (D.smul_mem _ (heij_mem 0 1 2 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (heij_mem 1 2 0 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (heij_mem 1 0 2 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (heij_mem 2 1 0 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (heij_mem 2 0 1 (by decide) (by decide) (by decide))))
    (D.smul_mem _ (hdiag_mem 0 1 (by decide))))
    (D.smul_mem _ (hdiag_mem 1 2 (by decide)))

private lemma sl3_charThree_killingForm_eq_zero (F₃ : Type u) [Field F₃] [CharP F₃ 3] :
    killingForm F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0 := by
  ext x y
  simp only [LinearMap.zero_apply, killingForm_sl_eq, CharP.cast_eq_zero F₃ 3, mul_zero, zero_mul]

private lemma cartan_sl3_charThree_witness (F₃ : Type u) [Field F₃] [CharP F₃ 3] :
    Module.finrank F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 8 ∧
    LieAlgebra.derivedSeries F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) 1 = ⊤ ∧
    ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) ∧
    killingForm F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0 := by
  have hfin8 := sl3_finrank_eq_eight F₃
  have hder1 := sl3_derivedSeries_one_eq_top F₃
  have hnot_solv : ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) := by
    intro hsolv
    obtain ⟨k, hk⟩ := hsolv.solvable F₃
    have hall : ∀ m : ℕ,
        LieAlgebra.derivedSeries F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) m = ⊤ := fun m => by
      induction m with
      | zero => rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero]
      | succ m ihm =>
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          ← LieAlgebra.derivedSeries_def, ihm]
        exact hder1
    have hsub : (⊤ : Submodule F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃)) = ⊥ :=
      congrArg LieSubmodule.toSubmodule ((hall k).symm.trans hk)
    rw [← finrank_top F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃), hsub, finrank_bot] at hfin8
    omega
  exact ⟨hfin8, hder1, hnot_solv, sl3_charThree_killingForm_eq_zero F₃⟩

/-- Concrete Cartan witnesses on Mathlib's explicit Lie algebras:
`LieAlgebra.SpecialLinear.sl (Fin 2) K` (`det κ = -128`, Killing, simple, `[L, L] = L`),
the 3-dimensional Heisenberg algebra `strictUpperTri K 3` (`lowerCentral 1 ≠ ⊥`,
`lowerCentral 2 = ⊥`, nilpotent, nontrivial radical (`¬ HasTrivialRadical`), `κ = 0`), and modular
`LieAlgebra.SpecialLinear.sl (Fin 3) F₃` in characteristic `3` (`finrank = 8`, `[L, L] = L`,
non-solvable, `κ = 0`). -/
theorem cartan_sl2_heisenberg_and_sl3_charThree_witnesses (K : Type u) [Field K] [CharZero K] :
    ((Matrix.of fun i j =>
        killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K)
          (![sl2BasisE K, sl2BasisF K, sl2BasisH K] i)
          (![sl2BasisE K, sl2BasisF K, sl2BasisH K] j)).det = -128 ∧
      LieAlgebra.IsKilling K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
      LieAlgebra.IsSimple K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ∧
      LieAlgebra.derivedSeries K (LieAlgebra.SpecialLinear.sl (Fin 2) K) 1 = ⊤) ∧
    (LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 1 ≠ ⊥ ∧
      LieModule.lowerCentralSeries K (strictUpperTri K 3) (strictUpperTri K 3) 2 = ⊥ ∧
      LieRing.IsNilpotent (strictUpperTri K 3) ∧
      ¬ LieAlgebra.HasTrivialRadical K (strictUpperTri K 3) ∧
      killingForm K (strictUpperTri K 3) = 0) ∧
    (∀ (F₃ : Type u) [Field F₃] [CharP F₃ 3],
      Module.finrank F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 8 ∧
      LieAlgebra.derivedSeries F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) 1 = ⊤ ∧
      ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) ∧
      killingForm F₃ (LieAlgebra.SpecialLinear.sl (Fin 3) F₃) = 0) :=
  ⟨cartan_sl2_witness K, cartan_heisenberg_witness K, fun F₃ _ _ => cartan_sl3_charThree_witness F₃⟩

-- Checked witness exercising `hasTrivialRadical_derivedSeries_one_eq_top_and_decomp` from
-- `LieAlgebra.HasTrivialRadical` alone on `sl_2(ℚ)`, without assuming `IsKilling` or
-- `IsSemisimple`.
private example :
    LieAlgebra.IsKilling ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) ∧
    LieAlgebra.IsSemisimple ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) ∧
    LieAlgebra.derivedSeries ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) 1 = ⊤ ∧
    ∃ (r : ℕ) (S : Fin r → LieIdeal ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)),
      (∀ i : Fin r, IsAtom (S i) ∧ LieAlgebra.IsSimple ℚ (S i)) ∧
      (⨆ i : Fin r, S i) = ⊤ ∧
      ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j) := by
  have : LieAlgebra.HasTrivialRadical ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
    have : LieAlgebra.IsSimple ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) :=
      (cartan_sl2_heisenberg_and_sl3_charThree_witnesses ℚ).1.2.2.1
    inferInstance
  exact hasTrivialRadical_derivedSeries_one_eq_top_and_decomp

-- Checked negative witness: the 3-dimensional Heisenberg algebra `strictUpperTri ℚ 3` fails
-- Mathlib's `LieAlgebra.IsSemisimple` (since `IsSemisimple` implies `HasTrivialRadical`).
private example : ¬ LieAlgebra.IsSemisimple ℚ (strictUpperTri ℚ 3) := fun _ =>
  (cartan_sl2_heisenberg_and_sl3_charThree_witnesses ℚ).2.1.2.2.2.1 inferInstance

end Cslib.Algebra.LieAndSl2
