/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.MatrixRank
import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Sharp Width-2 Freezing-Stable Strong Concentration over All Fields

This module proves sharp width-2 freezing-stable strong support concentration over **every** field
`K` (finite, infinite, positive characteristic including `ZMod 2`, and imperfect fields such as
`FractionRing (ZMod p)[X]`), descending from the infinite field `FractionRing K[X]` via
`isStronglyConcentratedMat_iff_map` and `rank_eval_eq_genericRank_baseChange`, and using only
division-free factorization `A i₀ j₀ • A = col j₀ ⊗ row i₀` from `MatrixRank` (no
`MvPowerSeries`, `AlgebraicClosure`, or `ringKrullDim`).

## Main results

* `invertible_w2_row_conc`: strong `1`-concentration of width-2 row products over an invertible
  shifted frozen interval.
* `strong_four_concentration_interval_w2`: freezing-stable strong `4`-concentration of every
  shifted interval over every field `K`.
* `strong_four_concentration_of_preservesAllPaddedRanks`: bridge from `PreservesAllPaddedRanks`
  to interval strong `4`-concentration.
* `strong_two_concentration_prefix_w2`: freezing-stable strong `2`-concentration of every shifted
  prefix row vector over every field `K`.
* `strong_two_concentration_suffix_w2`: freezing-stable strong `2`-concentration of every shifted
  suffix column vector over every field `K` (via reversed-order transposition).
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-! ### §1. Elementary Specialization, Support, and Shift-Freeze Helpers -/

private theorem exists_support_subset_of_aeval_ne_zero {K : Type*} [CommSemiring K] {n : ℕ}
    {S : Finset (Fin n)} {g : MvPolynomial (Fin n) K} {σ : Fin n → MvPolynomial (Fin n) K}
    (hzero : ∀ i, i ∉ S → σ i = 0) (hne : MvPolynomial.aeval σ g ≠ 0) :
    ∃ τ : Fin n →₀ ℕ, τ.support ⊆ S ∧ g.coeff τ ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  apply hne
  rw [MvPolynomial.as_sum g, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨i, hid, hiS⟩ := Finset.not_subset.mp fun h => mem_support_iff.mp hd (hall d h)
  rw [aeval_monomial, Finsupp.prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hid
    (by rw [hzero i hiS, zero_pow (Finsupp.mem_support_iff.mp hid)]))

/-- Evaluating a polynomial supported on `S` under a substitution that is constant on `S` yields
the corresponding constant polynomial. -/
private theorem aeval_eq_C_eval_of_mem_supported {R σ : Type*} [CommSemiring R]
    {S : Set σ} (pt : σ → R) {g : σ → MvPolynomial σ R}
    {f : MvPolynomial σ R} (hsupp : f ∈ MvPolynomial.supported R S)
    (hg : ∀ v ∈ S, g v = C (pt v)) :
    MvPolynomial.aeval g f = C (MvPolynomial.eval pt f) := by
  rw [MvPolynomial.aeval_congr_of_mem_supported hsupp hg, MvPolynomial.eval,
    MvPolynomial.map_eval₂Hom, RingHom.comp_id, MvPolynomial.aeval_def,
    MvPolynomial.algebraMap_eq]
  rfl

private theorem isUnit_layer_eval_of_rank_two {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (t : Fin n)
    (hr : ((P.intervalProd t.val (t.val + 1)).map (MvPolynomial.eval a)).rank = 2) :
    IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := by
  have hev : (P.intervalProd t.val (t.val + 1)).map (MvPolynomial.eval a) =
      (P.layer t).map (Polynomial.eval (a (P.order t))) := Matrix.ext fun i j => by
    rw [Matrix.map_apply, P.intervalProd_singleton t, Matrix.map_apply, Matrix.map_apply]
    change MvPolynomial.aeval a (Polynomial.aeval (X (P.order t)) (P.layer t i j)) = _
    rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval]
  rw [← hev]
  exact (isUnit_iff_rank_eq _).mpr hr

private theorem isUnit_intervalProd_eval_of_all_isUnit {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) {p₀ q₀ : ℕ}
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t))))) :
    IsUnit ((P.intervalProd p₀ q₀).map (MvPolynomial.eval a)) := by
  have hev : (P.intervalProd p₀ q₀).map (MvPolynomial.eval a) =
      ((UnknownOrderROABP.sliceOrder P.order p₀ q₀).map
        fun x => (P.layer (P.order.symm x)).map (Polynomial.eval (a x))).prod :=
    Matrix.ext fun i j => eval_roabpProd P.layerByVar _ a i j
  rw [hev]
  refine List.prod_isUnit fun M hM => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hM
  obtain ⟨h1, h2⟩ := (UnknownOrderROABP.mem_sliceOrder_iff P.order p₀ q₀ x).mp hx
  simpa only [Equiv.apply_symm_apply] using hinv (P.order.symm x) h1 h2

/-- A singular layer whose evaluated rank is `1` has a pivot nonzero at `0` witnessing the
division-free outer-product factorization `M i j • M = col j * row i`. -/
private theorem exists_shifted_pivot {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n)) (t : Fin n)
    (hr : genericRank (P.intervalProd t.val (t.val + 1)) = 1)
    (he : ((P.intervalProd t.val (t.val + 1)).map (MvPolynomial.eval a)).rank = 1) :
    let M := shiftedFrozenInterval P a F₀ t.val (t.val + 1)
    ∃ i j, MvPolynomial.eval 0 (M i j) ≠ 0 ∧
      M i j • M = (Matrix.of fun r (_ : Fin 1) => M r j) *
        (Matrix.of fun (_ : Fin 1) s => M i s) := by
  intro M
  have hne : M.map (MvPolynomial.eval 0) ≠ 0 := by
    rw [eval_zero_shiftedFrozenInterval]
    exact Matrix.rank_eq_zero_iff.not.mp (by omega : _ ≠ 0)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨j, h⟩ := Function.ne_iff.mp hi
  refine ⟨i, j, h, (smul_eq_outer_of_det_zero M ?_ i j).trans (Matrix.ext fun r s => by
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one])⟩
  change ((shiftFreeze a F₀).toRingHom.mapMatrix (P.intervalProd t.val (t.val + 1))).det = 0
  rw [← RingHom.map_det, ((genericRank_one_iff_two_by_two _).mp hr).right, map_zero]

private theorem mul_fin1_mul {R : Type*} [CommSemiring R] {a b : ℕ}
    (L : Matrix (Fin a) (Fin 1) R) (S : Matrix (Fin 1) (Fin 1) R)
    (R' : Matrix (Fin 1) (Fin b) R) : L * S * R' = S 0 0 • (L * R') :=
  Matrix.ext fun i j => by
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one]
    ring

private theorem shiftedFrozenInterval_mem_supported {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p q : ℕ} {S : Set (Fin n)}
    (hS : ∀ v, p ≤ (P.order.symm v).val → (P.order.symm v).val < q → v ∈ S) (i j : Fin w) :
    shiftedFrozenInterval P a F₀ p q i j ∈ MvPolynomial.supported K S := by
  rw [MvPolynomial.mem_supported]
  intro v hv
  obtain ⟨e, he, hev⟩ := (MvPolynomial.mem_vars_iff_mem_support v).mp (Finset.mem_coe.mp hv)
  obtain ⟨_, h1, h2⟩ := shiftedFrozenInterval_coeff_support P a F₀ p q (mem_support_iff.mp he) hev
  exact hS v h1 h2

private theorem shiftedFrozenInterval_singleton_mem_supported {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) (t : Fin n)
    {S : Set (Fin n)} (ht : P.order t ∈ S) (i j : Fin w) :
    shiftedFrozenInterval P a F₀ t.val (t.val + 1) i j ∈ MvPolynomial.supported K S :=
  shiftedFrozenInterval_mem_supported P a F₀ (fun v h1 h2 => by
    have hv : v = P.order t := by
      rw [← Equiv.apply_symm_apply P.order v]
      exact congrArg P.order (Fin.ext (by omega))
    exact hv ▸ ht) i j

private theorem map_aeval_ite_C_eval {K : Type*} [CommSemiring K] {n a b : ℕ}
    (S₀ : Finset (Fin n)) (pt : Fin n → K) (f : Fin a → Fin b → MvPolynomial (Fin n) K)
    (hf : ∀ i j, f i j ∈ MvPolynomial.supported K (S₀ : Set (Fin n))) :
    (Matrix.of f).map (MvPolynomial.aeval fun v => if v ∈ S₀ then C (pt v) else X v) =
      Matrix.of fun i j => (C : K →+* MvPolynomial (Fin n) K) (MvPolynomial.eval pt (f i j)) :=
  Matrix.ext fun i j => aeval_eq_C_eval_of_mem_supported pt (hf i j) fun v hv => by
    simp [Finset.mem_coe.mp hv]

private theorem aeval_shiftedFrozenInterval_eq_self {K : Type*} [Field K] {n d w : ℕ}
    (P : UnknownOrderROABP K n d w) (a : Fin n → K) (F₀ : Finset (Fin n)) {p q : ℕ}
    {σ : Fin n → MvPolynomial (Fin n) K}
    (hσ : ∀ v, v ∉ F₀ → p ≤ (P.order.symm v).val → (P.order.symm v).val < q → σ v = X v) :
    (shiftedFrozenInterval P a F₀ p q).map (MvPolynomial.aeval σ) =
      shiftedFrozenInterval P a F₀ p q := Matrix.ext fun i j => by
  refine (aeval_congr_of_coeff_zero (σ₂ := X) fun v ⟨m, hm, hmv⟩ => ?_).trans
    (MvPolynomial.aeval_X_left_apply _)
  obtain ⟨hnF, h1, h2⟩ := shiftedFrozenInterval_coeff_support P a F₀ p q hm
    (Finsupp.mem_support_iff.mpr hmv)
  exact hσ v hnF h1 h2

/-- Over an infinite field `K`, a division-free rank-1 pivot factorization `h • M = μ • Out` with
`eval 0 h ≠ 0`, `eval 0 μ ≠ 0`, `h` supported on `S₀`, `Out` supported on `S₀ ∪ A`, `μ` supported
on `S₀ ∪ Aᶜ`, and uniform strong `k`-concentration of `Out` under every specialization of `S₀`
implies strong `ℓ`-concentration of `M` for `S₀.card + k ≤ ℓ`. -/
private theorem isStronglyConcentratedMat_of_pivot_factorization {K : Type*} [Field K] [Infinite K]
    {n a b k ℓ : ℕ} (S₀ : Finset (Fin n)) (A : Set (Fin n)) (hℓ : S₀.card + k ≤ ℓ)
    {M Out : Matrix (Fin a) (Fin b) (MvPolynomial (Fin n) K)}
    {h μ : MvPolynomial (Fin n) K} (hfac : h • M = μ • Out)
    (hh0 : MvPolynomial.eval 0 h ≠ 0) (hμ0 : MvPolynomial.eval 0 μ ≠ 0)
    (hh_supp : h ∈ MvPolynomial.supported K (S₀ : Set (Fin n)))
    (hOut_supp : ∀ i j, Out i j ∈ MvPolynomial.supported K ((S₀ : Set (Fin n)) ∪ A))
    (hμ_supp : μ ∈ MvPolynomial.supported K ((S₀ : Set (Fin n)) ∪ Aᶜ))
    (hconc : ∀ pt : Fin n → K, IsStronglyConcentratedMat k
      (Out.map (MvPolynomial.aeval fun v => if v ∈ S₀ then C (pt v) else X v))) :
    IsStronglyConcentratedMat ℓ M := by
  classical
  let zKeep : Fin n → MvPolynomial (Fin n) K := fun i =>
    if i ∈ (S₀ : Set (Fin n)) ∪ A then X i else 0
  have hzh : MvPolynomial.aeval zKeep h = h :=
    (MvPolynomial.aeval_congr_of_mem_supported hh_supp fun v hv =>
      ite_eq_left (Or.inl hv)).trans (MvPolynomial.aeval_X_left_apply _)
  have hzO : Out.map (MvPolynomial.aeval zKeep) = Out := Matrix.ext fun i j =>
    (MvPolynomial.aeval_congr_of_mem_supported (hOut_supp i j) fun v hv =>
      ite_eq_left hv).trans (MvPolynomial.aeval_X_left_apply _)
  have hzμ : MvPolynomial.aeval zKeep μ ∈ MvPolynomial.supported K (S₀ : Set (Fin n)) :=
    MvPolynomial.aeval_mem_of_mem_supported hμ_supp _ fun w hw => by
      by_cases hwS : w ∈ (S₀ : Set (Fin n))
      · rw [show zKeep w = X w from ite_eq_left (Or.inl hwS)]
        exact Algebra.subset_adjoin ⟨w, hwS, rfl⟩
      · rw [show zKeep w = 0 from ite_eq_right fun h => h.elim hwS (hw.resolve_left hwS)]
        exact zero_mem _
  rw [IsStronglyConcentratedMat, isStronglyConcentrated_iff_dual]
  intro Λ hΛ m
  by_contra hΛm
  have hΛ_ne : applyDualMat Λ M ≠ 0 := fun hz => hΛm (by
    rw [← coeff_applyDualMat, hz]
    rfl)
  have hdual : h * applyDualMat Λ M = μ * applyDualMat Λ Out := by
    rw [← applyDualMat_smul, hfac, applyDualMat_smul]
  have hh_ne : h ≠ 0 := fun hh => hh0 (hh ▸ map_zero _)
  have hout_ne : applyDualMat Λ Out ≠ 0 := fun hz =>
    mul_ne_zero hh_ne hΛ_ne (by rw [hdual, hz, mul_zero])
  set μz := MvPolynomial.aeval zKeep μ
  have hμz_ne : μz ≠ 0 := fun hz => hμ0 (by
    have hev := MvPolynomial.comp_aeval_apply zKeep (MvPolynomial.aeval (0 : Fin n → K)) μ
    rw [show (fun i => MvPolynomial.aeval (0 : Fin n → K) (zKeep i)) = 0 from
      funext fun i => by
        dsimp only [zKeep]
        split_ifs <;> simp] at hev
    exact hev.symm.trans ((congrArg (MvPolynomial.eval 0) hz).trans (map_zero _)))
  have hdual_z : h * MvPolynomial.aeval zKeep (applyDualMat Λ M) = μz * applyDualMat Λ Out := by
    have hz := congrArg (MvPolynomial.aeval zKeep) hdual
    rwa [map_mul, map_mul, hzh, aeval_applyDualMat Λ zKeep Out, hzO] at hz
  obtain ⟨pt, hpt⟩ : ∃ pt : Fin n → K, MvPolynomial.eval pt (μz * applyDualMat Λ Out) ≠ 0 :=
    by_contra fun hall => mul_ne_zero hμz_ne hout_ne
      (MvPolynomial.funext fun x => (not_exists.mp hall x |> not_not.mp).trans (map_zero _).symm)
  rw [map_mul] at hpt
  let u := MvPolynomial.aeval (R := K) fun v : Fin n => if v ∈ S₀ then C (pt v) else X v
  have hμz_c : u μz = C (MvPolynomial.eval pt μz) :=
    aeval_eq_C_eval_of_mem_supported pt hzμ fun v hv => by simp [Finset.mem_coe.mp hv]
  have hu_out_ne : applyDualMat Λ (Out.map u) ≠ 0 := fun hz =>
    right_ne_zero_of_mul hpt (by
      have hev := MvPolynomial.comp_aeval_apply
        (fun v => if v ∈ S₀ then C (pt v) else X v) (MvPolynomial.aeval pt) (applyDualMat Λ Out)
      rw [show (fun v => MvPolynomial.aeval pt (if v ∈ S₀ then C (pt v) else X v)) = pt from
        funext fun v => by split_ifs <;> simp] at hev
      exact hev.symm.trans ((congrArg (MvPolynomial.aeval pt)
        ((aeval_applyDualMat Λ _ Out).trans hz)).trans (map_zero _)))
  obtain ⟨τ₀, hτ₀_card, hτ₀_ne⟩ := exists_coeff_applyDualMat_ne_zero (hconc pt) hu_out_ne
  let kill := MvPolynomial.aeval (R := K) fun i : Fin n =>
    if i ∈ (τ₀.support : Set (Fin n)) then (X i : MvPolynomial (Fin n) K) else 0
  have hk_ne : kill (u (MvPolynomial.aeval zKeep (applyDualMat Λ M))) ≠ 0 := fun hz => by
    have hk := congrArg (fun p => kill (u p)) hdual_z
    rw [map_mul, map_mul, map_mul, map_mul, hμz_c, aeval_applyDualMat Λ _ Out, hz, mul_zero] at hk
    have hkG : kill (applyDualMat Λ (Out.map u)) = 0 :=
      (mul_eq_zero.mp hk.symm).resolve_left (by simp [kill, left_ne_zero_of_mul hpt])
    have hc := MvPolynomial.coeff_aeval_ite_mem_X_zero (τ₀.support : Set (Fin n))
      (applyDualMat Λ (Out.map u)) τ₀
    rw [ite_eq_left fun _ hi => Finset.mem_coe.mpr hi] at hc
    change (kill (applyDualMat Λ (Out.map u))).coeff τ₀ = _ at hc
    rw [hkG] at hc
    exact hτ₀_ne hc.symm
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply] at hk_ne
  obtain ⟨τ, hτ_sub, hτ_ne⟩ := exists_support_subset_of_aeval_ne_zero
    (S := S₀ ∪ τ₀.support) (fun i hi => by
      have hiS : i ∉ S₀ := fun h => hi (Finset.mem_union_left _ h)
      have hiT : i ∉ τ₀.support := fun h => hi (Finset.mem_union_right _ h)
      dsimp only [zKeep]
      split_ifs
      · simp only [kill, aeval_X, ite_eq_right hiS, Finset.mem_coe, ite_eq_right hiT]
      · simp)
    hk_ne
  rw [coeff_applyDualMat] at hτ_ne
  exact hτ_ne (hΛ τ ((Finset.card_le_card hτ_sub).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add_left hτ₀_card S₀.card).trans hℓ))))

/-! ### §2. Invertible Width-2 Row/Column Concentration and Disjoint Outer Pairs -/

theorem invertible_w2_row_conc {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n)) {p₀ q₀ : ℕ}
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (row : Fin 2 → K) :
    IsStronglyConcentratedMat 1
      ((Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (row j)) *
        shiftedFrozenInterval P a F₀ p₀ q₀) := by
  have h1 : (Matrix.of fun (_ : Fin 1) j => (C : K →+* MvPolynomial (Fin n) K) (row j)) =
      (Matrix.of fun (_ : Fin 1) j => row j).map (C : K → MvPolynomial (Fin n) K) :=
    Matrix.ext fun _ _ => rfl
  rw [h1]
  exact isStronglyConcentrated_shiftedFrozenInterval_of_isUnit _ P a F₀ hinv

/-- Strong `1`-concentration of a width-2 column product over an invertible shifted frozen
interval (symmetric counterpart to `invertible_w2_row_conc` via transposition). -/
private theorem invertible_w2_col_conc {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀) (hq : q₀ ≤ n)
    (hinv : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (col : Fin 2 → K) :
    IsStronglyConcentratedMat 1
      (shiftedFrozenInterval P a F₀ p₀ q₀ * (Matrix.of fun i (_ : Fin 1) => C (col i))) := by
  have hinv_tr : ∀ t : Fin n, n - q₀ ≤ t.val → t.val < n - p₀ →
      IsUnit ((P.transpose.layer t).map (Polynomial.eval (a (P.transpose.order t)))) := by
    intro t ht1 ht2
    have hu := hinv t.rev (by simp only [Fin.val_rev]; omega) (by simp only [Fin.val_rev]; omega)
    rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
    have hmat : (P.transpose.layer t).map (Polynomial.eval (a (P.transpose.order t))) =
        ((P.layer t.rev).map (Polynomial.eval (a (P.order t.rev)))).transpose :=
      Matrix.ext fun i j => by simp [UnknownOrderROABP.transpose, Matrix.transpose_apply]
    rwa [hmat, Matrix.det_transpose]
  have htr : shiftedFrozenInterval P a F₀ p₀ q₀ * (Matrix.of fun i (_ : Fin 1) => C (col i)) =
      ((Matrix.of fun (_ : Fin 1) j => C (col j)) *
        shiftedFrozenInterval P.transpose a F₀ (n - q₀) (n - p₀)).transpose := by
    rw [Matrix.transpose_mul]
    congr 1
    simp only [shiftedFrozenInterval, P.intervalProd_transpose hpq hq]
    exact Matrix.ext fun _ _ => rfl
  let trLin : Matrix (Fin 1) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 1) K :=
    { toFun := Matrix.transpose
      map_add' := fun _ _ => Matrix.transpose_add _ _
      map_smul' := fun _ _ => Matrix.transpose_smul _ _ }
  rw [htr]
  exact IsStronglyConcentrated.map (invertible_w2_row_conc P.transpose a F₀ hinv_tr col) trLin

/-- The outer product `(UL * col) * (row * UR)` over disjoint invertible intervals `[p₀, tMin)`
and `(tMax, q₀)` is strongly `2`-concentrated over `K`. -/
private theorem isStronglyConcentratedMat_disjoint_outer_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} {tMin tMax : Fin n} (htMin : p₀ ≤ tMin.val) (hmm : tMin.val ≤ tMax.val)
    (hinvL : ∀ t : Fin n, p₀ ≤ t.val → t.val < tMin.val →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (hinvR : ∀ t : Fin n, tMax.val + 1 ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))))
    (pV qV : Fin 2 → K) :
    IsStronglyConcentratedMat 2
      ((shiftedFrozenInterval P a F₀ p₀ tMin.val *
          Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r)) *
        (Matrix.of (fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) *
          shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀)) := by
  classical
  set p : Fin n → Prop := fun v => (P.order.symm v).val < tMin.val
  set colP := shiftedFrozenInterval P a F₀ p₀ tMin.val *
    Matrix.of fun r (_ : Fin 1) => (C : K →+* MvPolynomial (Fin n) K) (pV r)
  set rowQ := Matrix.of (fun (_ : Fin 1) c => (C : K →+* MvPolynomial (Fin n) K) (qV c)) *
    shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀
  have hcol_only : ∀ i m, (colP i 0).coeff m ≠ 0 → ∀ v, m v ≠ 0 → p v := fun i m hm v hmv => by
    simp only [colP, Matrix.mul_apply, Matrix.of_apply, coeff_sum] at hm
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [mul_comm, coeff_C_mul] at hk
    exact (shiftedFrozenInterval_coeff_support P a F₀ p₀ tMin.val (right_ne_zero_of_mul hk)
      (Finsupp.mem_support_iff.mpr hmv)).2.2
  have hrow_only : ∀ j m, (rowQ 0 j).coeff m ≠ 0 → ∀ v, m v ≠ 0 → ¬ p v := fun j m hm v hmv => by
    simp only [rowQ, Matrix.mul_apply, Matrix.of_apply, coeff_sum, coeff_C_mul] at hm
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hge := (shiftedFrozenInterval_coeff_support P a F₀ (tMax.val + 1) q₀
      (right_ne_zero_of_mul hk) (Finsupp.mem_support_iff.mpr hmv)).2.1
    simp only [p]
    omega
  have hprod_coeff : ∀ s : Fin n →₀ ℕ, matCoeff (colP * rowQ) s =
      matCoeff colP (s.filter p) * matCoeff rowQ (s.filter fun v => ¬ p v) := fun s =>
    Matrix.ext fun i j => by
      simp only [matCoeff, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_one]
      exact coeff_mul_of_disjoint_pred p (hcol_only i) (hrow_only j) s
  intro s
  rw [hprod_coeff s]
  refine Submodule.span_induction ?_ (by simpa only [Matrix.zero_mul] using Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by simpa only [Matrix.add_mul] using Submodule.add_mem _ hx hy)
    (fun _ _ _ hx => by simpa only [Matrix.smul_mul] using Submodule.smul_mem _ _ hx)
    (invertible_w2_col_conc P a F₀ htMin (by omega) hinvL pV (s.filter p))
  rintro _ ⟨τL, hτL, rfl⟩
  by_cases hL : matCoeff colP τL = 0
  · rw [hL, Matrix.zero_mul]
    exact Submodule.zero_mem _
  · obtain ⟨i, hi⟩ : ∃ i : Fin 2, (colP i 0).coeff τL ≠ 0 := by_contra fun hall =>
      hL (Matrix.ext fun r c => Fin.eq_zero c ▸ not_not.mp (not_exists.mp hall r))
    refine Submodule.span_induction ?_ (by simpa only [Matrix.mul_zero] using Submodule.zero_mem _)
      (fun _ _ _ _ hx hy => by simpa only [Matrix.mul_add] using Submodule.add_mem _ hx hy)
      (fun _ _ _ hx => by simpa only [Matrix.mul_smul] using Submodule.smul_mem _ _ hx)
      (invertible_w2_row_conc P a F₀ hinvR qV (s.filter fun v => ¬ p v))
    rintro _ ⟨τR, hτR, rfl⟩
    by_cases hR : matCoeff rowQ τR = 0
    · rw [hR, Matrix.mul_zero]
      exact Submodule.zero_mem _
    · obtain ⟨j, hj⟩ : ∃ j : Fin 2, (rowQ 0 j).coeff τR ≠ 0 := by_contra fun hall =>
        hR (Matrix.ext fun r c => Fin.eq_zero r ▸ not_not.mp (not_exists.mp hall c))
      have hL_p := hcol_only i τL hi
      have hR_p := hrow_only j τR hj
      refine Submodule.subset_span ⟨τL + τR,
        (Finset.card_le_card Finsupp.support_add).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hτL hτR)), ?_⟩
      rw [hprod_coeff (τL + τR), Finsupp.filter_add, Finsupp.filter_add,
        (Finsupp.filter_eq_self_iff p τL).mpr hL_p,
        (Finsupp.filter_eq_zero_iff p τR).mpr fun v hv => by_contra fun h => hR_p v h hv,
        (Finsupp.filter_eq_self_iff _ τR).mpr hR_p,
        (Finsupp.filter_eq_zero_iff _ τL).mpr fun v hv => by_contra fun h => hv (hL_p v h),
        add_zero, zero_add]

/-! ### §3. Sharp Width-2 Interval Strong `4`-Concentration -/

private theorem strong_four_concentration_interval_w2_infinite {K : Type*} [Field K] [Infinite K]
    {n d : ℕ} (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀)
    (hpres : ∀ p q : ℕ, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      ((P.intervalProd p q).map (MvPolynomial.eval a)).rank = genericRank (P.intervalProd p q)) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p₀ q₀) := by
  classical
  set r := genericRank (P.intervalProd p₀ q₀)
  have hr_le : r ≤ 2 := Matrix.rank_le_height _
  by_cases hr0 : r = 0
  · rw [show shiftedFrozenInterval P a F₀ p₀ q₀ = 0 by
      rw [shiftedFrozenInterval, (genericRank_eq_zero_iff _).mp hr0,
        Matrix.map_zero _ (map_zero _)]]
    exact isStronglyConcentratedMat_zero 4
  have hinv_ne1 : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ →
      genericRank (P.intervalProd t.val (t.val + 1)) ≠ 1 →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht1 ht2 hne1 => by
    have hge := genericRank_intervalProd_le_sub P ht1 (Nat.le_add_right _ 1) ht2
    have hle : genericRank (P.intervalProd t.val (t.val + 1)) ≤ 2 := Matrix.rank_le_height _
    exact isUnit_layer_eval_of_rank_two P a t
      ((hpres t.val (t.val + 1) ht1 (Nat.le_succ _) ht2).trans (by omega))
  by_cases hr2 : r = 2
  · exact (show IsStronglyConcentratedMat 3 (shiftedFrozenInterval P a F₀ p₀ q₀) by
      rw [← Matrix.one_mul (shiftedFrozenInterval P a F₀ p₀ q₀),
        ← Matrix.map_one (C : K → MvPolynomial (Fin n) K) (map_zero _) (map_one _)]
      exact isStronglyConcentrated_shiftedFrozenInterval_of_isUnit _ P a F₀ fun t h1 h2 =>
        hinv_ne1 t h1 h2 (by
          have := genericRank_intervalProd_le_sub P h1 (Nat.le_add_right _ 1) h2
          omega)).mono (by decide)
  have hr1 : r = 1 := by omega
  have hev_full_ne : (P.intervalProd p₀ q₀).map (MvPolynomial.eval a) ≠ 0 :=
    ((rank_one_iff_two_by_two _).mp ((hpres p₀ q₀ le_rfl hpq le_rfl).trans hr1)).1
  set R1 : Finset (Fin n) := Finset.univ.filter fun t =>
    p₀ ≤ t.val ∧ t.val < q₀ ∧ genericRank (P.intervalProd t.val (t.val + 1)) = 1
  have hinv_not_R1 : ∀ t : Fin n, p₀ ≤ t.val → t.val < q₀ → t ∉ R1 →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t h1 h2 hnot =>
    hinv_ne1 t h1 h2 fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h⟩)
  have hR1_ne : R1.Nonempty := by_contra fun hempty => by
    have h2 := (isUnit_iff_rank_eq _).mp (isUnit_intervalProd_eval_of_all_isUnit P a
      fun t h1 h2 => hinv_not_R1 t h1 h2
        ((Finset.not_nonempty_iff_eq_empty.mp hempty) ▸ Finset.notMem_empty t))
    have h1 := (hpres p₀ q₀ le_rfl hpq le_rfl).trans hr1
    omega
  set tMin := R1.min' hR1_ne
  set tMax := R1.max' hR1_ne
  obtain ⟨htMin_ge, htMin_lt, htMin_r1⟩ := (Finset.mem_filter.mp (Finset.min'_mem R1 hR1_ne)).2
  obtain ⟨htMax_ge, htMax_lt, htMax_r1⟩ := (Finset.mem_filter.mp (Finset.max'_mem R1 hR1_ne)).2
  have hmm : tMin.val ≤ tMax.val := Finset.min'_le R1 tMax (Finset.max'_mem R1 hR1_ne)
  have hinvL : ∀ t : Fin n, p₀ ≤ t.val → t.val < tMin.val →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t h1 h2 =>
    hinv_not_R1 t h1 (by omega) fun hm => not_le.mpr h2 (Finset.min'_le R1 t hm)
  have hinvR : ∀ t : Fin n, tMax.val + 1 ≤ t.val → t.val < q₀ →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t h1 h2 =>
    hinv_not_R1 t (by omega) h2 fun hm => not_le.mpr h1 (Finset.le_max' R1 t hm)
  obtain ⟨iL, jL, hL0, hML_fac⟩ := exists_shifted_pivot P a F₀ tMin htMin_r1
    ((hpres tMin.val (tMin.val + 1) htMin_ge (Nat.le_succ _) htMin_lt).trans htMin_r1)
  set UL := shiftedFrozenInterval P a F₀ p₀ tMin.val
  set ML := shiftedFrozenInterval P a F₀ tMin.val (tMin.val + 1)
  set UR := shiftedFrozenInterval P a F₀ (tMax.val + 1) q₀
  set S₀ : Finset (Fin n) := {P.order tMin, P.order tMax}
  set A : Set (Fin n) := {v | (P.order.symm v).val < tMin.val ∨ tMax.val < (P.order.symm v).val}
  have hML_supp : ∀ r c, ML r c ∈ MvPolynomial.supported K (S₀ : Set (Fin n)) :=
    shiftedFrozenInterval_singleton_mem_supported P a F₀ tMin (Finset.mem_coe.mpr (by simp [S₀]))
  obtain ⟨h, μ, qR, hfac, hh0, hμ0, hh_supp, hqR_supp, hμ_supp⟩ :
      ∃ (h μ : MvPolynomial (Fin n) K) (qR : Fin 2 → MvPolynomial (Fin n) K),
        h • shiftedFrozenInterval P a F₀ p₀ q₀ =
          μ • ((UL * Matrix.of fun r (_ : Fin 1) => ML r jL) *
            (Matrix.of (fun (_ : Fin 1) c => qR c) * UR)) ∧
        MvPolynomial.eval 0 h ≠ 0 ∧ MvPolynomial.eval 0 μ ≠ 0 ∧
        h ∈ MvPolynomial.supported K (S₀ : Set (Fin n)) ∧
        (∀ c, qR c ∈ MvPolynomial.supported K (S₀ : Set (Fin n))) ∧
        μ ∈ MvPolynomial.supported K ((S₀ : Set (Fin n)) ∪ Aᶜ) := by
    by_cases hsame : tMin = tMax
    · refine ⟨ML iL jL, 1, fun c => ML iL c, ?_, hL0, by simp,
        hML_supp iL jL, fun c => hML_supp iL c, one_mem _⟩
      rw [show shiftedFrozenInterval P a F₀ p₀ q₀ = UL * ML * UR by
        dsimp only [UL, ML, UR]
        rw [← hsame, shiftedFrozenInterval_mul P a F₀ htMin_ge (Nat.le_succ _),
          shiftedFrozenInterval_mul P a F₀ (by omega) htMin_lt],
        one_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, hML_fac]
      simp only [Matrix.mul_assoc]
    · have hlt : tMin.val < tMax.val := lt_of_le_of_ne hmm fun h => hsame (Fin.ext h)
      obtain ⟨iR, jR, hR0, hMR_fac⟩ := exists_shifted_pivot P a F₀ tMax htMax_r1
        ((hpres tMax.val (tMax.val + 1) htMax_ge (Nat.le_succ _) htMax_lt).trans htMax_r1)
      set MR := shiftedFrozenInterval P a F₀ tMax.val (tMax.val + 1)
      set Mmid := shiftedFrozenInterval P a F₀ (tMin.val + 1) tMax.val
      have hMR_supp : ∀ r c, MR r c ∈ MvPolynomial.supported K (S₀ : Set (Fin n)) :=
        shiftedFrozenInterval_singleton_mem_supported P a F₀ tMax
          (Finset.mem_coe.mpr (by simp [S₀]))
      set μM := Matrix.of (fun (_ : Fin 1) c => ML iL c) * Mmid *
        Matrix.of (fun r (_ : Fin 1) => MR r jR)
      have hfac' : (ML iL jL * MR iR jR) • shiftedFrozenInterval P a F₀ p₀ q₀ =
          μM 0 0 • ((UL * Matrix.of fun r (_ : Fin 1) => ML r jL) *
            (Matrix.of (fun (_ : Fin 1) c => MR iR c) * UR)) := by
        rw [show shiftedFrozenInterval P a F₀ p₀ q₀ = UL * ML * Mmid * MR * UR by
          dsimp only [UL, ML, Mmid, MR, UR]
          rw [shiftedFrozenInterval_mul P a F₀ htMin_ge (Nat.le_succ _),
            shiftedFrozenInterval_mul P a F₀ (by omega) hlt,
            shiftedFrozenInterval_mul P a F₀ (by omega) (Nat.le_succ _),
            shiftedFrozenInterval_mul P a F₀ (by omega) htMax_lt],
          mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul (UL * ML * Mmid), hMR_fac,
          ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.mul_smul, hML_fac,
          ← mul_fin1_mul (UL * Matrix.of fun r (_ : Fin 1) => ML r jL) μM]
        simp only [μM, Matrix.mul_assoc]
      refine ⟨ML iL jL * MR iR jR, μM 0 0, fun c => MR iR c, hfac',
        by rw [map_mul]; exact mul_ne_zero hL0 hR0, fun hz => hev_full_ne (by
          rw [← eval_zero_shiftedFrozenInterval P a F₀ p₀ q₀]
          refine Matrix.ext fun i j => ?_
          have hij := congrArg (MvPolynomial.eval 0) (congrFun (congrFun hfac' i) j)
          simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hz, zero_mul] at hij
          exact (mul_eq_zero.mp hij).resolve_left (mul_ne_zero hL0 hR0)),
        mul_mem (hML_supp iL jL) (hMR_supp iR jR), fun c => hMR_supp iR c, ?_⟩
      have hmid_s : ∀ {p q}, tMin.val ≤ p → q ≤ tMax.val + 1 → ∀ i j,
          shiftedFrozenInterval P a F₀ p q i j ∈
            MvPolynomial.supported K ((S₀ : Set (Fin n)) ∪ Aᶜ) := fun hp hq =>
        shiftedFrozenInterval_mem_supported P a F₀ fun _ h1 h2 =>
          Or.inr (by rintro (h | h) <;> omega)
      simp only [μM, Matrix.mul_apply, Matrix.of_apply]
      exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem
        (hmid_s le_rfl (by omega) iL l) (hmid_s (by omega) (by omega) l k))
        (hmid_s (by omega) le_rfl k jR)
  refine isStronglyConcentratedMat_of_pivot_factorization (k := 2) S₀ A
    (by have : S₀.card ≤ 2 := Finset.card_le_two; omega) hfac hh0 hμ0 hh_supp
    (fun i j => by
      simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one]
      exact mul_mem (sum_mem fun r _ => mul_mem
        (shiftedFrozenInterval_mem_supported P a F₀ (fun _ _ h2 => Or.inr (Or.inl h2)) i r)
        (MvPolynomial.supported_mono Set.subset_union_left (hML_supp r jL)))
        (sum_mem fun c _ => mul_mem
          (MvPolynomial.supported_mono Set.subset_union_left (hqR_supp c))
          (shiftedFrozenInterval_mem_supported P a F₀ (fun _ h1 _ => Or.inr (Or.inr h1)) c j)))
    hμ_supp fun pt => by
      have hS₀_ord : ∀ v ∈ S₀,
          (P.order.symm v).val = tMin.val ∨ (P.order.symm v).val = tMax.val := fun v hv =>
        (Finset.mem_insert.mp hv).elim (fun h => Or.inl (by simp [h]))
          (fun h => Or.inr (by simp [Finset.mem_singleton.mp h]))
      have hUL_u := aeval_shiftedFrozenInterval_eq_self P a F₀ (p := p₀) (q := tMin.val)
        (σ := fun v => if v ∈ S₀ then C (pt v) else X v) fun v _ _ hlt =>
          ite_eq_right fun hv => by rcases hS₀_ord v hv with h | h <;> omega
      have hUR_u := aeval_shiftedFrozenInterval_eq_self P a F₀ (p := tMax.val + 1) (q := q₀)
        (σ := fun v => if v ∈ S₀ then C (pt v) else X v) fun v _ hge _ =>
          ite_eq_right fun hv => by rcases hS₀_ord v hv with h | h <;> omega
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hUL_u, hUR_u,
        map_aeval_ite_C_eval S₀ pt (fun r (_ : Fin 1) => ML r jL) (fun r _ => hML_supp r jL),
        map_aeval_ite_C_eval S₀ pt (fun (_ : Fin 1) c => qR c) (fun _ c => hqR_supp c)]
      exact isStronglyConcentratedMat_disjoint_outer_w2 P a F₀ htMin_ge hmm hinvL hinvR _ _

private theorem infinite_fracPoly (K : Type*) [CommRing K] [IsDomain K] :
    Infinite (FractionRing K[X]) :=
  Infinite.of_injective (algebraMap K[X] (FractionRing K[X]))
    (IsFractionRing.injective K[X] (FractionRing K[X]))

private theorem shiftFreeze_map_algebraMap {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {n : ℕ} (a : Fin n → K) (F₀ : Finset (Fin n)) (f : MvPolynomial (Fin n) K) :
    shiftFreeze (fun i => algebraMap K L (a i)) F₀ (MvPolynomial.map (algebraMap K L) f) =
      MvPolynomial.map (algebraMap K L) (shiftFreeze a F₀ f) := by
  have h : (shiftFreeze (fun i => algebraMap K L (a i)) F₀).toRingHom.comp
      (MvPolynomial.map (algebraMap K L)) =
      (MvPolynomial.map (algebraMap K L)).comp (shiftFreeze a F₀).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ => by simp [shiftFreeze]) fun i => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_X, shiftFreeze,
        aeval_X]
      split_ifs <;> simp
  exact congrArg (fun g : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L => g f) h

/-- **Sharp width-2 interval strong `4`-concentration (all fields `K`):** For every width-2
ROABP `P` over **any** field `K` (finite, infinite, positive characteristic, or imperfect), if
`a : Fin n → K` preserves the exact generic rank of every sub-interval of `[p₀, q₀)`, then
`shiftedFrozenInterval P a F₀ p₀ q₀` is strongly `4`-concentrated over `K` for every `F₀`. -/
theorem strong_four_concentration_interval_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p₀ q₀ : ℕ} (hpq : p₀ ≤ q₀)
    (hpres : ∀ p q : ℕ, p₀ ≤ p → p ≤ q → q ≤ q₀ →
      ((P.intervalProd p q).map (MvPolynomial.eval a)).rank = genericRank (P.intervalProd p q)) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p₀ q₀) := by
  let L := FractionRing K[X]
  let aL : Fin n → L := fun i => algebraMap K L (a i)
  have : Infinite L := infinite_fracPoly K
  have hinf := strong_four_concentration_interval_w2_infinite (P.baseChange (E := L)) aL F₀ hpq
    fun p q hp hpq' hq' => by
      rw [P.intervalProd_baseChange]
      exact (rank_eval_eq_genericRank_baseChange (L := L) (P.intervalProd p q) a).mpr
        (hpres p q hp hpq' hq')
  have hsf : shiftedFrozenInterval (P.baseChange (E := L)) aL F₀ p₀ q₀ =
      (shiftedFrozenInterval P a F₀ p₀ q₀).map (MvPolynomial.map (algebraMap K L)) :=
    Matrix.ext fun i j => by
      simp only [shiftedFrozenInterval, P.intervalProd_baseChange, Matrix.map_apply]
      exact shiftFreeze_map_algebraMap a F₀ _
  exact (isStronglyConcentratedMat_iff_map (L := L) _).mpr (hsf ▸ hinf)

/-- Convenience bridge: `PreservesAllPaddedRanks` implies strong `4`-concentration of every
unpadded interval `[p, q)` of a width-2 ROABP over any field `K`. -/
theorem strong_four_concentration_of_preservesAllPaddedRanks {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedMat 4 (shiftedFrozenInterval P a F₀ p q) := by
  refine strong_four_concentration_interval_w2 P a F₀ hpq fun p' q' _ hpq' hq' => ?_
  by_cases heq : p' = q'
  · subst heq
    rw [P.intervalProd_empty le_rfl, genericRank_one,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.rank_one, Fintype.card_fin]
  · have h := hpres (p' + 1) q' (by omega) (by omega)
    rwa [P.paddedIntervalProd_eq_intervalProd (by omega)] at h

/-! ### §4. Sharp Width-2 Prefix & Suffix Strong `2`-Concentration -/

private theorem strong_two_concentration_prefix_w2_infinite {K : Type*} [Field K] [Infinite K]
    {n d : ℕ} (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {b : ℕ} (hb : b ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenPrefix P a F₀ b) := by
  classical
  let prefMat : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) :=
    Matrix.of fun _ j => shiftedFrozenPrefix P a F₀ b j
  suffices hmat : IsStronglyConcentratedMat 2 prefMat by
    let fromRow : Matrix (Fin 1) (Fin 2) K →ₗ[K] (Fin 2 → K) :=
      { toFun := fun A j => A 0 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact IsStronglyConcentrated.map hmat fromRow
  have hpad_eq : ∀ q ≤ n, P.paddedIntervalProd 0 q =
      UnknownOrderROABP.leftBoundaryMat (fun j => C (P.leftVec j)) * P.intervalProd 0 q := by
    rintro (_ | q') hq
    · rw [P.paddedIntervalProd_singleton ⟨0, by omega⟩, P.intervalProd_empty le_rfl, Matrix.mul_one]
      simp [UnknownOrderROABP.paddedLayer]
    · rw [← P.paddedIntervalProd_mul (m := 0) le_rfl (Nat.succ_pos _),
        P.paddedIntervalProd_singleton ⟨0, by omega⟩, P.paddedIntervalProd_eq_intervalProd hq]
      simp [UnknownOrderROABP.paddedLayer]
  by_cases hzero : genericRank (P.paddedIntervalProd 0 b) = 0
  · have hz := (genericRank_eq_zero_iff _).mp hzero
    rw [show prefMat = 0 from Matrix.ext fun _ j => by
      have h0 := congrArg (shiftFreeze a F₀) (congrFun (congrFun (hpad_eq b hb ▸ hz) 0) j)
      simpa only [prefMat, Matrix.of_apply, shiftedFrozenPrefix, shiftedFrozenInterval,
        UnknownOrderROABP.leftBoundaryMat, Matrix.mul_apply, Fin.val_zero, ↓reduceIte,
        Matrix.map_apply, map_sum, map_mul, shiftFreeze, aeval_C, algebraMap_eq,
        Matrix.zero_apply, map_zero] using h0]
    exact isStronglyConcentratedMat_zero 2
  set R1 : Finset (Fin n) := Finset.univ.filter fun t =>
    t.val < b ∧ genericRank (P.intervalProd t.val (t.val + 1)) = 1
  have hinv_not_R1 : ∀ t : Fin n, t.val < b → t ∉ R1 →
      IsUnit ((P.layer t).map (Polynomial.eval (a (P.order t)))) := fun t ht hnot => by
    have hfac := genericRank_paddedIntervalProd_le_sub P (Nat.zero_le (t.val + 1)) le_rfl ht
    rw [P.paddedIntervalProd_eq_intervalProd (by omega)] at hfac
    simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
    have hle : genericRank (P.intervalProd t.val (t.val + 1)) ≤ 2 := Matrix.rank_le_height _
    have hp := hpres (t.val + 1) (t.val + 1) le_rfl (by omega)
    rw [P.paddedIntervalProd_eq_intervalProd (by omega)] at hp
    have hne1 := hnot ht
    exact isUnit_layer_eval_of_rank_two P a t (hp.trans (by omega))
  by_cases hR1 : R1.Nonempty
  · set tMax := R1.max' hR1
    obtain ⟨htMax_lt, htMax_r1⟩ := (Finset.mem_filter.mp (Finset.max'_mem R1 hR1)).2
    set MR := shiftedFrozenInterval P a F₀ tMax.val (tMax.val + 1)
    set UR := shiftedFrozenInterval P a F₀ (tMax.val + 1) b
    have hp_tMax := hpres (tMax.val + 1) (tMax.val + 1) le_rfl (by omega)
    rw [P.paddedIntervalProd_eq_intervalProd (by omega), htMax_r1] at hp_tMax
    obtain ⟨iR, jR, hR0, hMR_fac⟩ := exists_shifted_pivot P a F₀ tMax htMax_r1 hp_tMax
    set uRow : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) :=
      Matrix.of fun _ j => C (P.leftVec j)
    set Mleft := shiftedFrozenInterval P a F₀ 0 tMax.val
    set pR : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin n) K) := Matrix.of fun i _ => MR i jR
    set qR : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin n) K) := Matrix.of fun _ j => MR iR j
    set μ₀ := (uRow * Mleft * pR) 0 0
    have hfac_l : MR iR jR • (uRow * Mleft * MR) = μ₀ • qR := by
      rw [← Matrix.mul_smul, hMR_fac, ← Matrix.mul_assoc (uRow * Mleft),
        ← Matrix.one_mul (uRow * Mleft * pR), mul_fin1_mul, Matrix.one_mul]
    have houter : MR iR jR • prefMat = μ₀ • (qR * UR) := by
      rw [show prefMat = uRow * Mleft * MR * UR by
          rw [show prefMat = uRow * shiftedFrozenInterval P a F₀ 0 b from Matrix.ext fun _ _ => rfl,
            ← shiftedFrozenInterval_mul P a F₀ (Nat.zero_le (tMax.val + 1)) htMax_lt,
            ← shiftedFrozenInterval_mul P a F₀ (Nat.zero_le tMax.val) (Nat.le_succ _)]
          simp only [Mleft, MR, UR, Matrix.mul_assoc],
        ← Matrix.smul_mul, hfac_l, Matrix.smul_mul]
    have hμ0_ev0 : MvPolynomial.eval 0 μ₀ ≠ 0 := fun hz => by
      have hpad_ne : genericRank (P.paddedIntervalProd 0 (tMax.val + 1)) ≠ 0 := fun h0 =>
        hzero (Nat.eq_zero_of_le_zero
          ((genericRank_paddedIntervalProd_le_sub P le_rfl (Nat.zero_le _) htMax_lt).trans_eq h0))
      refine (Matrix.rank_eq_zero_iff.not.mp (by
        rw [hpres 0 (tMax.val + 1) (Nat.zero_le _) (by omega)]
        exact hpad_ne)) (Matrix.ext fun i j => ?_)
      rw [hpad_eq (tMax.val + 1) (by omega), Matrix.map_mul,
        show (P.intervalProd 0 (tMax.val + 1)).map (MvPolynomial.aeval a) =
            (shiftedFrozenInterval P a F₀ 0 (tMax.val + 1)).map (MvPolynomial.eval 0) from
          (eval_zero_shiftedFrozenInterval P a F₀ 0 (tMax.val + 1)).symm]
      fin_cases i
      · have h0 := congrArg (MvPolynomial.eval 0) (congrFun (congrFun hfac_l 0) j)
        simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hz, zero_mul] at h0
        have heq0 := (mul_eq_zero.mp h0).resolve_left hR0
        rw [Matrix.mul_assoc, shiftedFrozenInterval_mul P a F₀ (Nat.zero_le tMax.val)
          (Nat.le_succ _)] at heq0
        simpa only [Matrix.map_apply, Matrix.mul_apply, UnknownOrderROABP.leftBoundaryMat,
          Matrix.of_apply, ↓reduceIte, uRow, map_sum, map_mul, aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply, eval_C, Matrix.zero_apply] using heq0
      · simp [UnknownOrderROABP.leftBoundaryMat, Matrix.mul_apply]
    set x₂ := P.order tMax
    have hMR_supp : ∀ r c,
        MR r c ∈ MvPolynomial.supported K (({x₂} : Finset (Fin n)) : Set (Fin n)) :=
      shiftedFrozenInterval_singleton_mem_supported P a F₀ tMax (Finset.mem_coe.mpr (by simp [x₂]))
    refine isStronglyConcentratedMat_of_pivot_factorization (k := 1) ({x₂} : Finset (Fin n))
      {v | tMax.val < (P.order.symm v).val} (by simp) houter hR0 hμ0_ev0 (hMR_supp iR jR)
      (fun _ j => by
        simp only [Matrix.mul_apply, qR, Matrix.of_apply]
        exact sum_mem fun k _ => mul_mem
          (MvPolynomial.supported_mono Set.subset_union_left (hMR_supp iR k))
          (shiftedFrozenInterval_mem_supported P a F₀ (fun _ h1 _ => Or.inr h1) k j))
      (by
        simp only [μ₀, Matrix.mul_apply, uRow, pR, Matrix.of_apply]
        exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem
          ((MvPolynomial.supported K _).algebraMap_mem _)
          (shiftedFrozenInterval_mem_supported P a F₀
            (fun _ _ h2 => Or.inr (show ¬ tMax.val < _ by omega)) l k))
          (MvPolynomial.supported_mono Set.subset_union_left (hMR_supp k jR)))
      fun pt => by
        have hUR_u := aeval_shiftedFrozenInterval_eq_self P a F₀ (p := tMax.val + 1) (q := b)
          (σ := fun v => if v ∈ ({x₂} : Finset (Fin n)) then C (pt v) else X v) fun v _ hge _ =>
            ite_eq_right fun h => by
              rw [Finset.mem_singleton.mp h, Equiv.symm_apply_apply] at hge
              omega
        rw [Matrix.map_mul, hUR_u]
        dsimp only [qR]
        rw [map_aeval_ite_C_eval {x₂} pt (fun _ j => MR iR j) fun _ j => hMR_supp iR j]
        exact invertible_w2_row_conc P a F₀ (fun t ht1 ht2 => hinv_not_R1 t ht2 fun hm =>
          not_le.mpr (show tMax < t from ht1) (Finset.le_max' R1 t hm)) _
  · rw [Finset.not_nonempty_iff_eq_empty] at hR1
    rw [show prefMat = (Matrix.of fun (_ : Fin 1) j => C (P.leftVec j)) *
      shiftedFrozenInterval P a F₀ 0 b from Matrix.ext fun _ _ => rfl]
    exact (invertible_w2_row_conc P a F₀
      (fun t _ ht => hinv_not_R1 t ht (hR1 ▸ Finset.notMem_empty t)) P.leftVec).mono (by decide)

/-- **Sharp width-2 prefix row-vector strong `2`-concentration (all fields `K`):** If `a`
preserves all padded interval generic ranks of a width-2 ROABP `P`, then for every frozen `F₀`
and `b ≤ n`, `shiftedFrozenPrefix P a F₀ b` is strongly `2`-concentrated over `K`. -/
theorem strong_two_concentration_prefix_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {b : ℕ} (hb : b ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenPrefix P a F₀ b) := by
  let L := FractionRing K[X]
  let aL : Fin n → L := fun i => algebraMap K L (a i)
  have : Infinite L := infinite_fracPoly K
  have hinf := strong_two_concentration_prefix_w2_infinite (P.baseChange (E := L)) aL F₀ hb
    fun p q hpq hq => by
      rw [P.paddedIntervalProd_baseChange]
      exact (rank_eval_eq_genericRank_baseChange (L := L) (P.paddedIntervalProd p q) a).mpr
        (hpres p q hpq hq)
  have hvec : shiftedFrozenPrefix (P.baseChange (E := L)) aL F₀ b =
      fun j => MvPolynomial.map (algebraMap K L) (shiftedFrozenPrefix P a F₀ b j) :=
    funext fun j => by
      simp only [shiftedFrozenPrefix, map_sum, map_mul, map_C, shiftedFrozenInterval,
        P.intervalProd_baseChange, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (shiftFreeze_map_algebraMap a F₀ _)
  exact isStronglyConcentratedVec_of_map (L := L) (hvec ▸ hinf)

/-- **Sharp width-2 suffix column-vector strong `2`-concentration (all fields `K`):** By
reversed-order transposition, if `a` preserves all padded interval generic ranks of a width-2
ROABP `P`, then for every frozen `F₀` and `a₀ ≤ n`, `shiftedFrozenSuffix P a F₀ a₀` is strongly
`2`-concentrated over `K`. -/
theorem strong_two_concentration_suffix_w2 {K : Type*} [Field K] {n d : ℕ}
    (P : UnknownOrderROABP K n d 2) (a : Fin n → K) (F₀ : Finset (Fin n))
    {a₀ : ℕ} (ha₀ : a₀ ≤ n) (hpres : PreservesAllPaddedRanks P a) :
    IsStronglyConcentratedVec 2 (shiftedFrozenSuffix P a F₀ a₀) := by
  have hpres_tr : PreservesAllPaddedRanks P.transpose a := fun p q hpq hq => by
    have hsub := P.paddedIntervalProd_transpose (p := n + 1 - q) (q := n + 1 - p)
      (by omega) (by omega)
    rw [show n + 1 - (n + 1 - p) = p by omega, show n + 1 - (n + 1 - q) = q by omega] at hsub
    rw [hsub, Matrix.transpose_map, Matrix.rank_transpose, genericRank, Matrix.transpose_map,
      Matrix.rank_transpose]
    exact hpres (n + 1 - q) (n + 1 - p) (by omega) (by omega)
  have heq : shiftedFrozenSuffix P a F₀ a₀ = shiftedFrozenPrefix P.transpose a F₀ (n - a₀) :=
    funext fun i => by
      simp only [shiftedFrozenSuffix, shiftedFrozenPrefix, shiftedFrozenInterval]
      have htr := P.intervalProd_transpose ha₀ le_rfl
      rw [Nat.sub_self] at htr
      rw [htr]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [UnknownOrderROABP.transpose, Matrix.map_apply, Matrix.transpose_apply, mul_comm]
  rw [heq]
  exact strong_two_concentration_prefix_w2 P.transpose a F₀ (b := n - a₀) (by omega) hpres_tr

end Cslib.Circuits.Arithmetic.SumROABPPit
