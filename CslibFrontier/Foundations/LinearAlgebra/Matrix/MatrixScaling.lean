/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, matrix scaling for nonnegative matrices)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Matrix scaling for nonnegative real matrices

Self-contained formalization of row/column diagonal scaling, combinatorial **Property-S**, the
matrix scaling theorem of Rothblum and Schneider [RothblumSchneider1989, Theorem 3]
([DvirSarafWigderson2014, Theorem 2.3]), and the `ℓ₂`-norm scaling corollary
[BarakDvirWigdersonYehudayoff2011] ([DvirSarafWigderson2014, Corollary 2.4]).

## Main definitions

* `Cslib.LinearAlgebra.MatrixScaling.scaleMatrix`: entrywise scaling `(i, j) ↦ ρ i * A i j * γ j`.
* `Cslib.LinearAlgebra.MatrixScaling.IsRowColScaling`: positive real row/column scaling relation.
* `Cslib.LinearAlgebra.MatrixScaling.HasPropertyS`: Property-S zero-submatrix condition.

## Main results

* `Cslib.LinearAlgebra.MatrixScaling.rank_scaleMatrix`,
  `Cslib.LinearAlgebra.MatrixScaling.IsRowColScaling.rank_eq`: scaling preserves `Matrix.rank`.
* `Cslib.LinearAlgebra.MatrixScaling.hasPropertyS_dual_nonneg`: dual nonnegativity inequality for
  Property-S via finite layer-cake summation.
* `Cslib.LinearAlgebra.MatrixScaling.hasPropertyS_iff_exists_balanced_support`: Farkas/layer-cake
  characterization of Property-S via nonnegative balanced support matrices.
* `Cslib.LinearAlgebra.MatrixScaling.exists_exact_scaling_of_pos`: exact positive row/column
  scaling for strictly positive matrices (Sinkhorn–Knopp / [RothblumSchneider1989]).
* `Cslib.LinearAlgebra.MatrixScaling.exists_scaling_of_propertyS`: [RothblumSchneider1989,
  Theorem 3] / [DvirSarafWigderson2014, Theorem 2.3].
* `Cslib.LinearAlgebra.MatrixScaling.exists_l2_scaling_of_propertyS`:
  [BarakDvirWigdersonYehudayoff2011] / [DvirSarafWigderson2014, Corollary 2.4].

## References

* [U. Rothblum and H. Schneider, *Scaling of matrices which have prespecified row sums and column
  sums via optimization*][RothblumSchneider1989], Theorem 3
* [B. Barak, Z. Dvir, A. Wigderson, and A. Yehudayoff, *Rank bounds for design matrices with
  applications to combinatorial geometry and locally correctable
  codes*][BarakDvirWigdersonYehudayoff2011]
* [Z. Dvir, S. Saraf, and A. Wigderson, *Improved rank bounds for design matrices and a new proof
  of Kelly's theorem*][DvirSarafWigderson2014], Section 2 (Definitions 2.1–2.2, Theorem 2.3,
  Corollary 2.4)
-/

public section

namespace Cslib.LinearAlgebra.MatrixScaling

open Finset Matrix
open scoped BigOperators

/-! ### Row/column diagonal scaling -/

/-- Entrywise row/column scaling `SC(A, ρ, γ)` multiplying entry `(i, j)` by `ρ i * γ j`
([DvirSarafWigderson2014, Definition 2.1]). -/
@[expose] def scaleMatrix {m n K : Type*} [Mul K] (A : Matrix m n K) (ρ : m → K) (γ : n → K) :
    Matrix m n K :=
  Matrix.of fun i j => ρ i * A i j * γ j

/-- Entrywise evaluation of `scaleMatrix`. -/
@[simp, scoped grind =]
theorem scaleMatrix_apply {m n K : Type*} [Mul K] (A : Matrix m n K) (ρ : m → K) (γ : n → K)
    (i : m) (j : n) : scaleMatrix A ρ γ i j = ρ i * A i j * γ j := rfl

/-- `scaleMatrix A ρ γ` equals `diagonal ρ * A * diagonal γ`. -/
theorem scaleMatrix_eq_diagonal_mul_mul_diagonal {m n K : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Semiring K]
    (A : Matrix m n K) (ρ : m → K) (γ : n → K) :
    scaleMatrix A ρ γ = Matrix.diagonal ρ * A * Matrix.diagonal γ := by
  ext i j
  simp only [scaleMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Scaling by nonzero row and column coefficients preserves the zero/nonzero support pattern. -/
@[scoped grind =]
theorem scaleMatrix_ne_zero_iff {m n K : Type*} [MulZeroClass K] [NoZeroDivisors K]
    (A : Matrix m n K) {ρ : m → K} {γ : n → K} (i : m) (j : n)
    (hρ : ρ i ≠ 0) (hγ : γ j ≠ 0) : scaleMatrix A ρ γ i j ≠ 0 ↔ A i j ≠ 0 :=
  ⟨fun h => (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2,
   fun h => mul_ne_zero (mul_ne_zero hρ h) hγ⟩

/-- Scaling by nonzero row and column coefficients over a field preserves `Matrix.rank`
([DvirSarafWigderson2014, Definition 2.1]). -/
theorem rank_scaleMatrix {m n K : Type*} [Finite m] [Finite n] [Field K]
    (A : Matrix m n K) {ρ : m → K} {γ : n → K} (hρ : ∀ i, ρ i ≠ 0) (hγ : ∀ j, γ j ≠ 0) :
    (scaleMatrix A ρ γ).rank = A.rank := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have h2 : A = Matrix.diagonal (fun i => (ρ i)⁻¹) * scaleMatrix A ρ γ *
      Matrix.diagonal (fun j => (γ j)⁻¹) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, scaleMatrix_apply]
    field_simp [hρ i, hγ j]
  refine le_antisymm ?_ ?_
  · rw [scaleMatrix_eq_diagonal_mul_mul_diagonal]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Positive real row/column scaling relation between two real matrices of the same shape
([DvirSarafWigderson2014, Definition 2.1 & Theorem 2.3]). -/
@[expose] def IsRowColScaling {m n : Type*} (A A' : Matrix m n ℝ) : Prop :=
  ∃ (r : m → ℝ) (c : n → ℝ),
    (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧ ∀ i j, A' i j = r i * A i j * c j

/-- `IsRowColScaling` is reflexive. -/
theorem IsRowColScaling.refl {m n : Type*} (A : Matrix m n ℝ) : IsRowColScaling A A :=
  ⟨fun _ => 1, fun _ => 1, fun _ => zero_lt_one, fun _ => zero_lt_one,
    fun _ _ => by simp only [one_mul, mul_one]⟩

/-- `IsRowColScaling` is symmetric. -/
theorem IsRowColScaling.symm {m n : Type*} {A A' : Matrix m n ℝ} (h : IsRowColScaling A A') :
    IsRowColScaling A' A := by
  rcases h with ⟨r, c, hr, hc, hEq⟩
  refine ⟨fun i => (r i)⁻¹, fun j => (c j)⁻¹, fun i => inv_pos.mpr (hr i),
    fun j => inv_pos.mpr (hc j), fun i j => ?_⟩
  rw [hEq i j]
  field_simp [(hr i).ne', (hc j).ne']

/-- `IsRowColScaling` is transitive. -/
theorem IsRowColScaling.trans {m n : Type*} {A B C : Matrix m n ℝ}
    (hAB : IsRowColScaling A B) (hBC : IsRowColScaling B C) : IsRowColScaling A C := by
  rcases hAB with ⟨r₁, c₁, hr₁, hc₁, h₁⟩
  rcases hBC with ⟨r₂, c₂, hr₂, hc₂, h₂⟩
  refine ⟨fun i => r₂ i * r₁ i, fun j => c₁ j * c₂ j, fun i => mul_pos (hr₂ i) (hr₁ i),
    fun j => mul_pos (hc₁ j) (hc₂ j), fun i j => ?_⟩
  rw [h₂ i j, h₁ i j]
  ring

/-- Positive row/column scaling preserves matrix rank over `ℝ`. -/
theorem IsRowColScaling.rank_eq {m n : Type*} [Finite m] [Finite n] {A A' : Matrix m n ℝ}
    (h : IsRowColScaling A A') : A'.rank = A.rank := by
  rcases h with ⟨r, c, hr, hc, hEq⟩
  rw [Matrix.ext hEq]
  exact rank_scaleMatrix A (fun i => (hr i).ne') (fun j => (hc j).ne')

/-- Positive row/column scaling preserves the zero/nonzero support pattern. -/
theorem IsRowColScaling.ne_zero_iff {m n : Type*} {A A' : Matrix m n ℝ}
    (h : IsRowColScaling A A') (i : m) (j : n) : A' i j ≠ 0 ↔ A i j ≠ 0 := by
  rcases h with ⟨r, c, hr, hc, hEq⟩
  have hmat : A' = scaleMatrix A r c := Matrix.ext hEq
  have hρ : r i ≠ 0 := (hr i).ne'
  have hγ : c j ≠ 0 := (hc j).ne'
  rw [hmat]
  grind

/-! ### Property-S and balanced support equivalence -/

/-- **Property-S** ([DvirSarafWigderson2014, Definition 2.2]): every zero submatrix `I × J` of an
`m × n` matrix `A` satisfies `|I| * |n| + |J| * |m| ≤ |m| * |n|`. -/
@[expose] def HasPropertyS {m n α : Type*} [Fintype m] [Fintype n] [Zero α] (A : Matrix m n α) :
    Prop :=
  ∀ (I : Finset m) (J : Finset n),
    (∀ i ∈ I, ∀ j ∈ J, A i j = 0) →
    I.card * Fintype.card n + J.card * Fintype.card m ≤ Fintype.card m * Fintype.card n

/-- Division form of `HasPropertyS` for nonempty dimensions. -/
theorem hasPropertyS_iff_div {m n α : Type*} [Fintype m] [Fintype n] [Zero α]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n) (A : Matrix m n α) :
    HasPropertyS A ↔
      ∀ (I : Finset m) (J : Finset n), (∀ i ∈ I, ∀ j ∈ J, A i j = 0) →
        (I.card : ℝ) / Fintype.card m + (J.card : ℝ) / Fintype.card n ≤ 1 := by
  have hmR : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  refine ⟨fun hA I J hz => ?_, fun hA I J hz => ?_⟩
  · have hnat := hA I J hz
    rw [div_add_div _ _ hmR.ne' hnR.ne', div_le_one (mul_pos hmR hnR)]
    cast_linarith
  · have hdiv := hA I J hz
    rw [div_add_div _ _ hmR.ne' hnR.ne', div_le_one (mul_pos hmR hnR)] at hdiv
    exact_mod_cast (show (I.card : ℝ) * Fintype.card n + (J.card : ℝ) * Fintype.card m ≤
      (Fintype.card m : ℝ) * Fintype.card n by linarith)

/-- `HasPropertyS` depends only on the zero/nonzero support pattern of a matrix. -/
theorem hasPropertyS_congr_support {m n α β : Type*} [Fintype m] [Fintype n] [Zero α] [Zero β]
    {A : Matrix m n α} {B : Matrix m n β} (h : ∀ i j, A i j = 0 ↔ B i j = 0) :
    HasPropertyS A ↔ HasPropertyS B :=
  ⟨fun hS I J hz => hS I J fun i hi j hj => (h i j).mpr (hz i hi j hj),
   fun hS I J hz => hS I J fun i hi j hj => (h i j).mp (hz i hi j hj)⟩

private lemma sum_clamp_sub {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b) (f : ι → ℝ)
    (hmin : ∀ x, f x = a ∨ b ≤ f x) :
    (∑ x : ι, max b (f x)) - ∑ x : ι, f x =
    (b - a) * ((Fintype.card ι : ℝ) - ((Finset.univ.filter fun x : ι => b ≤ f x).card : ℝ)) := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ x, max b (f x) - f x = if b ≤ f x then 0 else b - a := fun x => (hmin x).elim
    (fun h => by rw [ite_eq_right (not_le.mpr (h ▸ hab)), h, max_eq_left hab.le])
    (fun h => by rw [ite_eq_left h, max_eq_right h, sub_self])
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hcompl := (Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun x => b ≤ f x)).trans Finset.card_univ
  have hcast : ((Finset.univ.filter fun x => ¬ b ≤ f x).card : ℝ) =
      (Fintype.card ι : ℝ) - ((Finset.univ.filter fun x => b ≤ f x).card : ℝ) := by
    cast_linarith [hcompl]
  rw [hcast]
  ring

private lemma mul_sum_le_mul_sum_of_threshold {m n : Type*} [Fintype m] [Fintype n]
    {u : m → ℝ} {w : n → ℝ}
    (hthresh : ∀ t : ℝ,
      letI := Classical.decPred fun j : n => t ≤ w j
      letI := Classical.decPred fun i : m => t ≤ u i
      (Fintype.card m : ℝ) * ((Finset.univ.filter fun j => t ≤ w j).card : ℝ) ≤
      (Fintype.card n : ℝ) * ((Finset.univ.filter fun i => t ≤ u i).card : ℝ)) :
    (Fintype.card m : ℝ) * ∑ j, w j ≤ (Fintype.card n : ℝ) * ∑ i, u i := by
  classical
  induction hk : (Finset.univ.image u ∪ Finset.univ.image w).card
      using Nat.strong_induction_on generalizing u w with
  | ind k ih =>
    set S := Finset.univ.image u ∪ Finset.univ.image w
    have huS : ∀ i, u i ∈ S := fun i =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i))
    have hwS : ∀ j, w j ∈ S := fun j =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem w (Finset.mem_univ j))
    by_cases h1 : S.card ≤ 1
    · rcases Finset.card_le_one_iff_subset_singleton.mp h1 with ⟨c, hsub⟩
      simp only [fun i => Finset.mem_singleton.mp (hsub (huS i)),
        fun j => Finset.mem_singleton.mp (hsub (hwS j)),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    have ha_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' ha_ne
    have ha_mem : a ∈ S := Finset.min'_mem S ha_ne
    have hb_ne : (S.erase a).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha_mem]
      omega)
    let b := (S.erase a).min' hb_ne
    have hb_mem : b ∈ S.erase a := Finset.min'_mem _ hb_ne
    have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b (Finset.mem_of_mem_erase hb_mem))
      (Finset.ne_of_mem_erase hb_mem).symm
    have hmin : ∀ x ∈ S, x = a ∨ b ≤ x := fun x hx =>
      (eq_or_ne x a).imp_right fun hne => Finset.min'_le _ x (Finset.mem_erase.mpr ⟨hne, hx⟩)
    have hsub' : (Finset.univ.image fun i => max b (u i)) ∪
        (Finset.univ.image fun j => max b (w j)) ⊆ S.erase a := fun y hy => by
      have hclamp : ∀ x ∈ S, max b x ∈ S.erase a := fun x hx => (hmin x hx).elim
        (fun h => by simpa only [h, max_eq_left hab.le] using hb_mem)
        (fun h => by
          simpa only [max_eq_right h] using Finset.mem_erase.mpr ⟨(lt_of_lt_of_le hab h).ne', hx⟩)
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [hclamp (u i) (huS i), hclamp (w j) (hwS j)]
    have hih := ih _ (hk ▸ (Finset.card_le_card hsub').trans_lt
        (Finset.card_erase_lt_of_mem ha_mem)) (u := fun i => max b (u i))
      (w := fun j => max b (w j)) (fun t => by
        by_cases ht : t ≤ b
        · simp only [Finset.filter_true_of_mem fun _ _ => ht.trans (le_max_left b _),
            Finset.card_univ]
          linarith
        · convert hthresh t using 2 <;>
            exact congrArg (Nat.cast (R := ℝ) ∘ Finset.card)
              (Finset.filter_congr fun _ _ => by simp only [le_max_iff, ht, false_or])) rfl
    have hdu := sum_clamp_sub hab u fun i => hmin (u i) (huS i)
    have hdw := sum_clamp_sub hab w fun j => hmin (w j) (hwS j)
    nlinarith [hthresh b]

private lemma sum_support_subtype {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (x : {p : m × n // A p.1 p.2 ≠ 0} → ℝ)
    (P : m × n → Prop) [DecidablePred P] :
    (∑ e : {p : m × n // A p.1 p.2 ≠ 0}, if P e.val then x e else 0) =
      ∑ p : m × n, if P p then (if h : A p.1 p.2 ≠ 0 then x ⟨p, h⟩ else 0) else 0 := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun p : m × n => A p.1 p.2 ≠ 0) fun p _ hne hA0 => by
    apply hne
    simp only [dite_eq_right (not_not.mpr hA0), ite_self]]
  exact Finset.sum_bij (fun e _ => e.val)
    (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.property⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun e _ => by simp only [dite_eq_left e.property])

/-- **Dual nonnegativity for Property-S**: if `A : Matrix m n ℝ` satisfies Property-S and
`0 ≤ u i + v j` whenever `A i j ≠ 0`, then `0 ≤ |n| * ∑ i, u i + |m| * ∑ j, v j`. -/
theorem hasPropertyS_dual_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hS : HasPropertyS A)
    {u : m → ℝ} {v : n → ℝ} (huv : ∀ i j, A i j ≠ 0 → 0 ≤ u i + v j) :
    0 ≤ (Fintype.card n : ℝ) * ∑ i : m, u i + (Fintype.card m : ℝ) * ∑ j : n, v j := by
  classical
  have hlayer := mul_sum_le_mul_sum_of_threshold (u := u) (w := fun j => -v j) fun t => by
    let I := Finset.univ.filter fun i : m => u i < t
    let J := Finset.univ.filter fun j : n => t ≤ -v j
    have hzero : ∀ i ∈ I, ∀ j ∈ J, A i j = 0 := fun i hi j hj => by
      by_contra hne
      linarith [huv i j hne, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
    have hIcard : I.card + (Finset.univ.filter fun i : m => t ≤ u i).card = Fintype.card m := by
      rw [Finset.filter_congr (q := fun i : m => ¬ u i < t) fun _ _ => not_lt.symm]
      exact (Finset.card_filter_add_card_filter_not (s := Finset.univ) _).trans Finset.card_univ
    have hnat : J.card * Fintype.card m ≤
        (Finset.univ.filter fun i : m => t ≤ u i).card * Fintype.card n := by
      have := hS I J hzero
      nlinarith
    cast_linarith [hnat]
  rw [Finset.sum_neg_distrib] at hlayer
  linarith

/-- **Balanced support characterization of Property-S**: for finite `m`, nonempty finite `n`, and
a real matrix `A : Matrix m n ℝ`, `HasPropertyS A` holds if and only if there exists a nonnegative
matrix `W` supported on `supp(A)` with all row sums `1` and all column sums `|m| / |n|`. -/
theorem hasPropertyS_iff_exists_balanced_support {m n : Type*} [Fintype m] [Fintype n]
    (hn : 0 < Fintype.card n) (A : Matrix m n ℝ) :
    HasPropertyS A ↔
      ∃ W : Matrix m n ℝ,
        (∀ i j, 0 ≤ W i j) ∧ (∀ i j, A i j = 0 → W i j = 0) ∧
        (∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = (Fintype.card m : ℝ) / Fintype.card n) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    exact ⟨fun _ => ⟨0, fun i => isEmptyElim i, fun i => isEmptyElim i,
        fun i => isEmptyElim i, fun _ => by simp⟩,
      fun _ I _ _ => by simp [Finset.eq_empty_of_isEmpty I]⟩
  have hmR : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
  constructor
  · intro hS
    let E := {p : m × n // A p.1 p.2 ≠ 0}
    let T : Matrix (m ⊕ n) E ℝ := Matrix.of fun s e =>
      match s with
      | Sum.inl i => if e.val.1 = i then 1 else 0
      | Sum.inr j => if e.val.2 = j then 1 else 0
    let b : m ⊕ n → ℝ := Sum.elim (fun _ => 1) (fun _ => (Fintype.card m : ℝ) / Fintype.card n)
    have hFarkas : ∃ x : E → ℝ, 0 ≤ x ∧ T *ᵥ x = b := by
      rw [Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff]
      intro y hy
      have hnonneg := hasPropertyS_dual_nonneg hS (u := fun i => y (Sum.inl i))
        (v := fun j => y (Sum.inr j)) fun i j hne => by
          simpa only [Pi.zero_apply, vecMul, dotProduct, Fintype.sum_sum_type, T, Matrix.of_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using
            hy ⟨(i, j), hne⟩
      have hdot : y ⬝ᵥ b = ((Fintype.card n : ℝ) * ∑ i : m, y (Sum.inl i) +
          (Fintype.card m : ℝ) * ∑ j : n, y (Sum.inr j)) / Fintype.card n := by
        simp only [dotProduct, Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr, mul_one,
          ← Finset.sum_mul]
        field_simp [hnR.ne']
      rw [hdot]
      exact div_nonneg hnonneg hnR.le
    rcases hFarkas with ⟨x, hx0, hTx⟩
    let W : Matrix m n ℝ := Matrix.of fun i j => if h : A i j ≠ 0 then x ⟨(i, j), h⟩ else 0
    refine ⟨W, fun i j => by
        simp only [W, Matrix.of_apply]
        split_ifs with h
        exacts [hx0 _, le_rfl],
      fun i j h0 => by simp only [W, Matrix.of_apply, dite_eq_right (not_not.mpr h0)],
      fun i => ?_, fun j => ?_⟩
    · have hi := congrFun hTx (Sum.inl i)
      simp only [mulVec, dotProduct, T, Matrix.of_apply, b, Sum.elim_inl, ite_mul, one_mul,
        zero_mul] at hi
      rw [← hi, sum_support_subtype x (fun p => p.1 = i), Fintype.sum_prod_type, Finset.sum_comm]
      simp only [W, Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · have hj := congrFun hTx (Sum.inr j)
      simp only [mulVec, dotProduct, T, Matrix.of_apply, b, Sum.elim_inr, ite_mul, one_mul,
        zero_mul] at hj
      rw [← hj, sum_support_subtype x (fun p => p.2 = j), Fintype.sum_prod_type]
      simp only [W, Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · rintro ⟨W, hW0, hWsupp, hWrow, hWcol⟩
    rw [hasPropertyS_iff_div hm hn]
    intro I J hzero
    have hsum2 : ∑ j ∈ Jᶜ, ∑ i ∈ I, W i j = (I.card : ℝ) := by
      rw [Finset.sum_comm]
      calc ∑ i ∈ I, ∑ j ∈ Jᶜ, W i j
          = ∑ i ∈ I, ∑ j : n, W i j := Finset.sum_congr rfl fun i hi => by
              rw [← Finset.sum_add_sum_compl J (fun j => W i j),
                Finset.sum_eq_zero fun j hj => hWsupp i j (hzero i hi j hj), zero_add]
        _ = (I.card : ℝ) := by simp only [hWrow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : (I.card : ℝ) ≤ ((Fintype.card n : ℝ) - J.card) *
        ((Fintype.card m : ℝ) / Fintype.card n) := by
      rw [← Nat.cast_sub (Finset.card_le_univ J)]
      exact hsum2 ▸ (Finset.sum_le_sum fun j _ =>
        Finset.sum_le_univ_sum_of_nonneg fun i => hW0 i j).trans_eq (by
          simp only [hWcol, Finset.sum_const, Finset.card_compl, nsmul_eq_mul])
    have hle' : (I.card : ℝ) / Fintype.card m ≤ 1 - (J.card : ℝ) / Fintype.card n := by
      rw [div_le_iff₀ hmR, show (1 - (J.card : ℝ) / Fintype.card n) * Fintype.card m =
        ((Fintype.card n : ℝ) - J.card) * ((Fintype.card m : ℝ) / Fintype.card n) by
          field_simp [hnR.ne']]
      exact hle
    linarith

/-! ### Convex potential minimization

Potential minimization proving [RothblumSchneider1989] Theorem 3 /
[DvirSarafWigderson2014] Theorem 2.3. -/

private noncomputable def scalingPot {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) : ℝ :=
  (∑ i : m, ∑ j : n, A i j * Real.exp (x i + y j)) -
    (∑ i : m, x i) - ((Fintype.card m : ℝ) / Fintype.card n) * ∑ j : n, y j

private noncomputable def expEnergy {m n : Type*} [Fintype m] [Fintype n]
    (x : m → ℝ) (y : n → ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, Real.exp (x i + y j)

private noncomputable def coerciveRadius (m n : Type*) [Fintype m] [Fintype n]
    (δ v : ℝ) : ℝ :=
  let M : ℝ := Fintype.card m
  let N : ℝ := Fintype.card n
  (1 + M + N) * (max 0 (v + max 0 (2 * M * (Real.log (2 * M / δ) - 1))) / M)

private lemma scalingPot_shift {m n : Type*} [Fintype m] [Fintype n]
    (hn : 0 < Fintype.card n) (P : Matrix m n ℝ) (x : m → ℝ) (y : n → ℝ) (c : ℝ) :
    scalingPot P (fun i => x i + c) (fun j => y j - c) = scalingPot P x y := by
  have hnR : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [scalingPot, show ∀ i j, x i + c + (y j - c) = x i + y j from fun _ _ => by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hnR]
  ring

private lemma sum_balanced_mul_add {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix m n ℝ} (hWrow : ∀ i, ∑ j, W i j = 1)
    (hWcol : ∀ j, ∑ i, W i j = (Fintype.card m : ℝ) / Fintype.card n)
    (x : m → ℝ) (y : n → ℝ) :
    ∑ i : m, ∑ j : n, W i j * (x i + y j) =
      (∑ i : m, x i) + ((Fintype.card m : ℝ) / Fintype.card n) * ∑ j : n, y j := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hWrow i, one_mul]
  · rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hWcol j]

private lemma scalingPot_ge_of_balanced {m n : Type*} [Fintype m] [Fintype n]
    {A W : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hW0 : ∀ i j, 0 ≤ W i j) (hWsupp : ∀ i j, A i j = 0 → W i j = 0)
    (hWrow : ∀ i, ∑ j, W i j = 1)
    (hWcol : ∀ j, ∑ i, W i j = (Fintype.card m : ℝ) / Fintype.card n)
    (x : m → ℝ) (y : n → ℝ) :
    (Fintype.card m : ℝ) -
      ∑ i : m, ∑ j : n, (if W i j = 0 then 0 else W i j * Real.log (W i j / A i j)) ≤
    scalingPot A x y := by
  classical
  have hsum :
      ∑ i : m, ∑ j : n, (W i j + W i j * (x i + y j) -
        (if W i j = 0 then 0 else W i j * Real.log (W i j / A i j))) ≤
      ∑ i : m, ∑ j : n, A i j * Real.exp (x i + y j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      by_cases h0 : W i j = 0
      · rw [h0, ite_eq_left rfl]
        simp only [zero_add, zero_mul, sub_zero]
        exact mul_nonneg (hA i j) (Real.exp_pos _).le
      · rw [ite_eq_right h0]
        have hWp : 0 < W i j := lt_of_le_of_ne (hW0 i j) (Ne.symm h0)
        have hAp : 0 < A i j := lt_of_le_of_ne (hA i j) fun h => h0 (hWsupp i j h.symm)
        have hlog := Real.add_one_le_exp (x i + y j - Real.log (W i j / A i j))
        rw [Real.exp_sub, Real.exp_log (div_pos hWp hAp)] at hlog
        have hrhs : W i j * (Real.exp (x i + y j) / (W i j / A i j)) =
            A i j * Real.exp (x i + y j) := by field_simp [hWp.ne', hAp.ne']
        linarith [mul_le_mul_of_nonneg_left hlog hWp.le]
  have hWsum : ∑ i : m, ∑ j : n, W i j = (Fintype.card m : ℝ) := by
    simp only [hWrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hWsum,
    sum_balanced_mul_add hWrow hWcol x y] at hsum
  simp only [scalingPot]
  linarith

private lemma spread_and_avg_le {ι : Type*} [Fintype ι] (hι : 0 < Fintype.card ι)
    {f : ι → ℝ} {M : ℝ} (hM : ∀ i, f i ≤ M) :
    (∑ k : ι, f k) / (Fintype.card ι : ℝ) ≤ M ∧
    ∀ i : ι, M - f i ≤ (Fintype.card ι : ℝ) * (M - (∑ k : ι, f k) / (Fintype.card ι : ℝ)) := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hι
  refine ⟨(div_le_iff₀ hpos).mpr <| by
      simpa only [Finset.card_univ, nsmul_eq_mul, mul_comm] using
        Finset.sum_le_card_nsmul Finset.univ f M fun k _ => hM k,
    fun i => ?_⟩
  have hsum := Finset.single_le_sum (f := fun k => M - f k)
    (fun k _ => sub_nonneg.mpr (hM k)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have heq : (Fintype.card ι : ℝ) * M - ∑ k : ι, f k =
      (Fintype.card ι : ℝ) * (M - (∑ k : ι, f k) / (Fintype.card ι : ℝ)) := by
    field_simp [hpos.ne']
  linarith

private lemma scalingPot_coercive_bound {m n : Type*} [Fintype m] [Fintype n]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n)
    {P : Matrix m n ℝ} {δ : ℝ} (hδ : 0 < δ) (hP : ∀ i j, δ ≤ P i j)
    (j₀ : n) {x : m → ℝ} {y : n → ℝ} (hy0 : y j₀ = 0) {v : ℝ} (hv : scalingPot P x y ≤ v) :
    (∀ i, |x i| ≤ coerciveRadius m n δ v) ∧ (∀ j, |y j| ≤ coerciveRadius m n δ v) := by
  set M : ℝ := (Fintype.card m : ℝ)
  set N : ℝ := (Fintype.card n : ℝ)
  set C : ℝ := max 0 (2 * M * (Real.log (2 * M / δ) - 1))
  have hM : 0 < M := Nat.cast_pos.mpr hm
  have hN : 0 < N := Nat.cast_pos.mpr hn
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ x (Finset.card_pos.mp hm)
  obtain ⟨j_max, -, hj_max⟩ := Finset.exists_max_image Finset.univ y (Finset.card_pos.mp hn)
  set U := x i_max + y j_max
  set D := U - ((∑ i : m, x i) / M + (∑ j : n, y j) / N)
  obtain ⟨hxbar_le, hx_sp0⟩ := spread_and_avg_le hm fun i => hi_max i (Finset.mem_univ i)
  obtain ⟨hybar_le, hy_sp0⟩ := spread_and_avg_le hn fun j => hj_max j (Finset.mem_univ j)
  have hnn : ∀ i j, 0 ≤ P i j * Real.exp (x i + y j) := fun i j =>
    mul_nonneg (hδ.le.trans (hP i j)) (Real.exp_pos _).le
  have hexp_ge : δ * Real.exp U ≤ ∑ i : m, ∑ j : n, P i j * Real.exp (x i + y j) := by
    have h1 := Finset.single_le_sum (fun j _ => hnn i_max j) (Finset.mem_univ j_max)
    have h2 := Finset.single_le_sum (f := fun i => ∑ j : n, P i j * Real.exp (x i + y j))
      (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ i_max)
    nlinarith [hP i_max j_max, Real.exp_pos U]
  have hlin : (∑ i : m, x i) + (M / N) * ∑ j : n, y j = M * U - M * D := by
    simp only [D]
    field_simp [hM.ne', hN.ne']
    ring
  have habs_ge : M * |U| - C ≤ δ * Real.exp U - M * U := by
    rcases le_total U 0 with hU | hU
    · rw [abs_of_nonpos hU]
      nlinarith [Real.exp_pos U, le_max_left (0 : ℝ) (2 * M * (Real.log (2 * M / δ) - 1))]
    · have hlog := Real.add_one_le_exp (U - Real.log (2 * M / δ))
      rw [Real.exp_sub, Real.exp_log (div_pos (by positivity) hδ)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * M by positivity)
      rw [show 2 * M * (Real.exp U / (2 * M / δ)) = δ * Real.exp U by
        field_simp [hM.ne', hδ.ne']] at hmul
      rw [abs_of_nonneg hU]
      linarith [le_max_right (0 : ℝ) (2 * M * (Real.log (2 * M / δ) - 1))]
  set K := max 0 (v + C) / M
  have hUD : |U| + D ≤ K := (le_div_iff₀ hM).mpr <| by
    simp only [scalingPot] at hv
    linarith [le_max_right (0 : ℝ) (v + C)]
  have hU_abs := abs_le.mp (show |U| ≤ K by linarith)
  have hym_nonneg : 0 ≤ y j_max := hy0 ▸ hj_max j₀ (Finset.mem_univ j₀)
  dsimp only [coerciveRadius]
  refine ⟨fun i => abs_le.mpr ⟨?_, ?_⟩, fun j => abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [hx_sp0 i, hy_sp0 j₀, hM.le, hN.le, abs_nonneg U]
  · nlinarith [hi_max i (Finset.mem_univ i), hM.le, hN.le, abs_nonneg U]
  · nlinarith [hy_sp0 j, hM.le, hN.le, abs_nonneg U]
  · nlinarith [hj_max j (Finset.mem_univ j), hy_sp0 j₀, hM.le, hN.le, abs_nonneg U]

private lemma exists_globalMin_scalingPot {m n : Type*} [Fintype m] [Fintype n]
    (hm : 0 < Fintype.card m) (hn : 0 < Fintype.card n)
    {P : Matrix m n ℝ} {δ : ℝ} (hδ : 0 < δ) (hP : ∀ i j, δ ≤ P i j) :
    ∃ (x : m → ℝ) (y : n → ℝ), ∀ x' y', scalingPot P x y ≤ scalingPot P x' y' := by
  obtain ⟨j₀, _⟩ := Finset.card_pos.mp hn
  let R : ℝ := coerciveRadius m n δ (scalingPot P 0 0)
  have hR0 : 0 ≤ R :=
    mul_nonneg (by positivity) (div_nonneg (le_max_left _ _) (Nat.cast_nonneg _))
  let S : Set ((m → ℝ) × (n → ℝ)) :=
    (Set.pi Set.univ fun _ => Set.Icc (-R) R) ×ˢ (Set.pi Set.univ fun _ => Set.Icc (-R) R)
  have hS_compact : IsCompact S :=
    IsCompact.prod (isCompact_univ_pi fun _ => isCompact_Icc)
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have h0_mem : ((0 : m → ℝ), (0 : n → ℝ)) ∈ S :=
    ⟨fun _ _ => ⟨neg_nonpos.mpr hR0, hR0⟩, fun _ _ => ⟨neg_nonpos.mpr hR0, hR0⟩⟩
  have hcont : Continuous (fun p : (m → ℝ) × (n → ℝ) => scalingPot P p.1 p.2) := by
    unfold scalingPot
    fun_prop
  obtain ⟨⟨x, y⟩, -, hxy_min⟩ := hS_compact.exists_isMinOn ⟨(0, 0), h0_mem⟩ hcont.continuousOn
  refine ⟨x, y, fun x' y' => ?_⟩
  let x₁ : m → ℝ := fun i => x' i + y' j₀
  let y₁ : n → ℝ := fun j => y' j - y' j₀
  rw [← scalingPot_shift hn P x' y' (y' j₀)]
  by_cases hle0 : scalingPot P x₁ y₁ ≤ scalingPot P 0 0
  · have hbounds := scalingPot_coercive_bound hm hn hδ hP j₀ (sub_self (y' j₀)) hle0
    exact isMinOn_iff.mp hxy_min (x₁, y₁)
      ⟨fun i _ => abs_le.mp (hbounds.1 i), fun j _ => abs_le.mp (hbounds.2 j)⟩
  · exact (isMinOn_iff.mp hxy_min (0, 0) h0_mem).trans (le_of_not_ge hle0)

private lemma eq_of_exp_linear_min {f : ℝ → ℝ} {c r : ℝ} (hmin : ∀ t, f 0 ≤ f t)
    (heq : ∀ t, f t = f 0 + c * (Real.exp t - 1) - r * t) : c = r := by
  have h1 : HasDerivAt (fun t : ℝ => f 0 + c * (Real.exp t - 1) - r * t)
      (0 + c * (Real.exp 0 - 0) - r * 1) 0 :=
    ((hasDerivAt_const 0 (f 0)).add
      (((Real.hasDerivAt_exp 0).sub (hasDerivAt_const 0 1)).const_mul c)).sub
      ((hasDerivAt_id 0).const_mul r)
  simp only [Real.exp_zero, sub_zero, mul_one, zero_add] at h1
  have hloc : IsLocalMin f 0 := Filter.Eventually.of_forall hmin
  linarith [hloc.hasDerivAt_eq_zero (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))]

private lemma sum_update_sub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (i₀ : ι) (t : ℝ) :
    (∑ i : ι, Function.update v i₀ (v i₀ + t) i) - (∑ i : ι, v i) = t := by
  rw [← Finset.sum_sub_distrib]
  have h : ∀ i : ι, Function.update v i₀ (v i₀ + t) i - v i = if i = i₀ then t else 0 := fun i =>
    by
      by_cases hi : i = i₀
      · subst hi
        simp only [Function.update_self, add_sub_cancel_left, ↓reduceIte]
      · simp only [Function.update_of_ne hi, sub_self, ite_eq_right hi]
  simp_rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_exp_update_sub {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : α → β → ℝ) (x : α → ℝ) (y : β → ℝ) (a₀ : α) (t : ℝ) :
    (∑ a : α, ∑ b : β, B a b * Real.exp (Function.update x a₀ (x a₀ + t) a + y b)) -
    (∑ a : α, ∑ b : β, B a b * Real.exp (x a + y b)) =
    (∑ b : β, B a₀ b * Real.exp (x a₀ + y b)) * (Real.exp t - 1) := by
  rw [← Finset.sum_sub_distrib]
  have h : ∀ a : α,
      (∑ b : β, B a b * Real.exp (Function.update x a₀ (x a₀ + t) a + y b)) -
      (∑ b : β, B a b * Real.exp (x a + y b)) =
      if a = a₀ then (∑ b : β, B a₀ b * Real.exp (x a₀ + y b)) * (Real.exp t - 1) else 0 := by
    intro a
    by_cases ha : a = a₀
    · subst ha
      rw [ite_eq_left rfl, Function.update_self, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show x a + t + y b = (x a + y b) + t by ring, Real.exp_add]
      ring
    · rw [ite_eq_right ha, Function.update_of_ne ha, sub_self]
  simp_rw [h]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma scalingPot_row_sum_eq_one_of_min {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℝ} {x : m → ℝ} {y : n → ℝ}
    (hmin : ∀ x' y', scalingPot P x y ≤ scalingPot P x' y') (i₀ : m) :
    ∑ j : n, P i₀ j * Real.exp (x i₀ + y j) = 1 := by
  classical
  have hupd0 : Function.update x i₀ (x i₀ + 0) = x := by rw [add_zero, Function.update_eq_self]
  refine eq_of_exp_linear_min (f := fun t => scalingPot P (Function.update x i₀ (x i₀ + t)) y)
    (fun t => hupd0.symm ▸ hmin _ _) fun t => ?_
  rw [hupd0]
  simp only [scalingPot]
  linarith [sum_exp_update_sub P x y i₀ t, sum_update_sub_eq x i₀ t]

private lemma scalingPot_col_sum_eq_div_of_min {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℝ} {x : m → ℝ} {y : n → ℝ}
    (hmin : ∀ x' y', scalingPot P x y ≤ scalingPot P x' y') (j₀ : n) :
    ∑ i : m, P i j₀ * Real.exp (x i + y j₀) = (Fintype.card m : ℝ) / Fintype.card n := by
  classical
  have hupd0 : Function.update y j₀ (y j₀ + 0) = y := by rw [add_zero, Function.update_eq_self]
  refine eq_of_exp_linear_min (f := fun t => scalingPot P x (Function.update y j₀ (y j₀ + t)))
    (fun t => hupd0.symm ▸ hmin _ _) fun t => ?_
  rw [hupd0]
  simp only [scalingPot]
  have h1 := sum_exp_update_sub (fun j i => P i j) y x j₀ t
  simp_rw [add_comm (Function.update y j₀ (y j₀ + t) _) (x _), add_comm (y _) (x _)] at h1
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => P i j * Real.exp (x i + y j))]
  have h2 := congrArg (((Fintype.card m : ℝ) / Fintype.card n) * ·) (sum_update_sub_eq y j₀ t)
  simp only [mul_sub] at h2
  linarith

/-! ### Main scaling theorems -/

/-- **Exact scaling for strictly positive matrices** (Sinkhorn–Knopp / [RothblumSchneider1989]):
every strictly positive real `m × n` matrix `P` (`0 < |n|`) admits a positive row/column scaling
`P'` with all row sums equal to `1` and all column sums equal to `|m| / |n|`. -/
theorem exists_exact_scaling_of_pos {m n : Type*} [Fintype m] [Fintype n]
    (hn : 0 < Fintype.card n) {P : Matrix m n ℝ} (hP : ∀ i j, 0 < P i j) :
    ∃ P' : Matrix m n ℝ,
      IsRowColScaling P P' ∧
      (∀ i : m, ∑ j : n, P' i j = 1) ∧
      (∀ j : n, ∑ i : m, P' i j = (Fintype.card m : ℝ) / Fintype.card n) := by
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    exact ⟨P, .refl P, fun i => isEmptyElim i, fun _ => by simp⟩
  have hne : (Finset.univ : Finset (m × n)).Nonempty :=
    ⟨((Finset.card_pos.mp hm).choose, (Finset.card_pos.mp hn).choose), Finset.mem_univ _⟩
  let δ : ℝ := Finset.univ.inf' hne fun p : m × n => P p.1 p.2
  have hδ : 0 < δ := by
    obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf' hne fun p : m × n => P p.1 p.2
    rw [show δ = P p.1 p.2 from hp]
    exact hP p.1 p.2
  obtain ⟨x, y, hmin⟩ := exists_globalMin_scalingPot hm hn hδ fun i j =>
    Finset.inf'_le (fun p : m × n => P p.1 p.2) (Finset.mem_univ (i, j))
  refine ⟨scaleMatrix P (fun i => Real.exp (x i)) (fun j => Real.exp (y j)),
    ⟨fun i => Real.exp (x i), fun j => Real.exp (y j),
      fun _ => Real.exp_pos _, fun _ => Real.exp_pos _, fun _ _ => rfl⟩,
    fun i => ?_, fun j => ?_⟩
  · simpa only [scaleMatrix_apply, mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add] using
      scalingPot_row_sum_eq_one_of_min hmin i
  · simpa only [scaleMatrix_apply, mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add] using
      scalingPot_col_sum_eq_div_of_min hmin j

/-- **Matrix scaling theorem** ([RothblumSchneider1989, Theorem 3]; [DvirSarafWigderson2014,
Theorem 2.3]): every nonnegative real `m × n` matrix `A` satisfying Property-S admits, for every
`ε > 0`, a positive scaling `A'` with row sums `≤ 1 + ε` and column sums `≥ |m| / |n| - ε`. -/
theorem exists_scaling_of_propertyS {m n : Type*} [Fintype m] [Fintype n]
    (hn : 0 < Fintype.card n) {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hS : HasPropertyS A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : Matrix m n ℝ,
      IsRowColScaling A A' ∧
      (∀ i : m, ∑ j : n, A' i j ≤ 1 + ε) ∧
      (∀ j : n, (Fintype.card m : ℝ) / Fintype.card n - ε ≤ ∑ i : m, A' i j) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm
  · have : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    exact ⟨A, .refl A, fun i => isEmptyElim i, fun _ => by simp [hε.le]⟩
  obtain ⟨W, hW0, hWsupp, hWrow, hWcol⟩ := (hasPropertyS_iff_exists_balanced_support hn A).mp hS
  let S : Set ℝ := Set.range (Function.uncurry (scalingPot A))
  obtain ⟨_, ⟨⟨x₀, y₀⟩, rfl⟩, hx₀⟩ :=
    exists_lt_of_csInf_lt (show S.Nonempty from ⟨scalingPot A 0 0, (0, 0), rfl⟩)
      (show sInf S < sInf S + ε / 2 by linarith)
  have hE0_pos : 0 < expEnergy x₀ y₀ := Finset.sum_pos
    (fun _ _ => Finset.sum_pos (fun _ _ => Real.exp_pos _) (Finset.card_pos.mp hn))
    (Finset.card_pos.mp hm)
  let δ : ℝ := (ε / 2) / expEnergy x₀ y₀
  have hδ : 0 < δ := div_pos (half_pos hε) hE0_pos
  let P : Matrix m n ℝ := Matrix.of fun i j => A i j + δ
  have hP_pos : ∀ i j, 0 < P i j := fun i j => add_pos_of_nonneg_of_pos (hA i j) hδ
  obtain ⟨P', ⟨r, c, hr, hc, hP'⟩, hP'row, hP'col⟩ := exists_exact_scaling_of_pos hn hP_pos
  let x : m → ℝ := fun i => Real.log (r i)
  let y : n → ℝ := fun j => Real.log (c j)
  have hP'_exp : ∀ i j, P' i j = P i j * Real.exp (x i + y j) := fun i j => by
    rw [hP' i j, Real.exp_add, Real.exp_log (hr i), Real.exp_log (hc j)]
    ring
  have hpot_le : scalingPot P x y ≤ scalingPot P x₀ y₀ := by
    have hP'_pos : ∀ i j, 0 < P' i j := fun i j =>
      hP' i j ▸ mul_pos (mul_pos (hr i) (hP_pos i j)) (hc j)
    have hge := scalingPot_ge_of_balanced (fun i j => (hP_pos i j).le)
      (fun i j => (hP'_pos i j).le) (fun i j h0 => absurd h0 (hP_pos i j).ne')
      hP'row hP'col x₀ y₀
    have hlog : ∑ i : m, ∑ j : n,
          (if P' i j = 0 then 0 else P' i j * Real.log (P' i j / P i j)) =
        (∑ i : m, x i) + ((Fintype.card m : ℝ) / Fintype.card n) * ∑ j : n, y j := by
      rw [← sum_balanced_mul_add hP'row hP'col x y]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [ite_eq_right (hP'_pos i j).ne', hP' i j,
        show r i * P i j * c j / P i j = r i * c j by field_simp [(hP_pos i j).ne'],
        Real.log_mul (hr i).ne' (hc j).ne']
    have hsumP' : ∑ i : m, ∑ j : n, P i j * Real.exp (x i + y j) = (Fintype.card m : ℝ) := by
      simp_rw [← hP'_exp, hP'row, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [scalingPot, hsumP']
    linarith
  have hδE_lt : δ * expEnergy x y < ε := by
    have hL : sInf S ≤ scalingPot A x y := csInf_le ⟨_, by
        rintro _ ⟨⟨x', y'⟩, rfl⟩
        exact scalingPot_ge_of_balanced hA hW0 hWsupp hWrow hWcol x' y'⟩ ⟨(x, y), rfl⟩
    have hsplit : ∀ u v, scalingPot P u v = scalingPot A u v + δ * expEnergy u v := fun u v => by
      simp only [scalingPot, expEnergy, P, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      ring
    have hδE0 : δ * expEnergy x₀ y₀ = ε / 2 := div_mul_cancel₀ (ε / 2) hE0_pos.ne'
    simp only [Function.uncurry] at hx₀
    linarith [hsplit x y, hsplit x₀ y₀]
  refine ⟨scaleMatrix A r c, ⟨r, c, hr, hc, fun _ _ => rfl⟩, fun i => ?_, fun j => ?_⟩
  · have hle : ∑ j : n, scaleMatrix A r c i j ≤ ∑ j : n, P' i j :=
      Finset.sum_le_sum fun j _ => by
        rw [scaleMatrix_apply, hP' i j]
        simp only [P, Matrix.of_apply]
        nlinarith [mul_pos (hr i) (hc j)]
    linarith [hP'row i]
  · have hsplit : ∑ i : m, P' i j =
        (∑ i : m, scaleMatrix A r c i j) + δ * ∑ i : m, Real.exp (x i + y j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hP' i j, scaleMatrix_apply, Real.exp_add, Real.exp_log (hr i), Real.exp_log (hc j)]
      simp only [P, Matrix.of_apply]
      ring
    have hcol_le_E : ∑ i : m, Real.exp (x i + y j) ≤ expEnergy x y := by
      rw [expEnergy, Finset.sum_comm]
      exact Finset.single_le_sum (f := fun j' => ∑ i : m, Real.exp (x i + y j'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
    linarith [hP'col j, mul_le_mul_of_nonneg_left hcol_le_E hδ.le]

/-- **`ℓ₂`-norm matrix scaling corollary** ([BarakDvirWigdersonYehudayoff2011];
[DvirSarafWigderson2014, Corollary 2.4]): every real `m × n` matrix `A` satisfying Property-S
admits, for every `ε > 0`, a positive scaling `A'` with row squared `ℓ₂` norms `≤ 1 + ε` and
column squared `ℓ₂` norms `≥ |m| / |n| - ε`. -/
theorem exists_l2_scaling_of_propertyS {m n : Type*} [Fintype m] [Fintype n]
    (hn : 0 < Fintype.card n) {A : Matrix m n ℝ} (hS : HasPropertyS A) {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : Matrix m n ℝ,
      IsRowColScaling A A' ∧
      (∀ i : m, ∑ j : n, A' i j ^ 2 ≤ 1 + ε) ∧
      (∀ j : n, (Fintype.card m : ℝ) / Fintype.card n - ε ≤ ∑ i : m, A' i j ^ 2) := by
  let B : Matrix m n ℝ := Matrix.of fun i j => A i j ^ 2
  have hBS : HasPropertyS B :=
    (hasPropertyS_congr_support fun i j => by simp only [B, Matrix.of_apply, sq_eq_zero_iff]).mp hS
  obtain ⟨B', ⟨r, c, hr, hc, hB'⟩, hrow, hcol⟩ :=
    exists_scaling_of_propertyS hn (fun _ _ => sq_nonneg _) hBS hε
  let A' : Matrix m n ℝ := scaleMatrix A (fun i => Real.sqrt (r i)) (fun j => Real.sqrt (c j))
  have hsq : ∀ i j, A' i j ^ 2 = B' i j := fun i j => by
    simp only [A', scaleMatrix_apply, hB' i j]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hr i).le, Real.sq_sqrt (hc j).le]
  refine ⟨A', ⟨fun i => Real.sqrt (r i), fun j => Real.sqrt (c j),
    fun i => Real.sqrt_pos.mpr (hr i), fun j => Real.sqrt_pos.mpr (hc j), fun _ _ => rfl⟩,
    fun i => ?_, fun j => ?_⟩
  · simp_rw [hsq i]
    exact hrow i
  · simp_rw [hsq _ j]
    exact hcol j

/-! ### Non-vacuity witness -/

private example :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 2 else 1
    ∃ P', IsRowColScaling P P' ∧ (∀ i, ∑ j, P' i j = 1) ∧ (∀ j, ∑ i, P' i j = 1) := by
  intro P
  have hP : ∀ i j, 0 < P i j := fun i j => by
    simp only [P, Matrix.of_apply]
    split_ifs <;> norm_num
  simpa only [Fintype.card_fin, Nat.cast_ofNat, div_self (two_ne_zero (α := ℝ))] using
    exists_exact_scaling_of_pos (by decide : 0 < Fintype.card (Fin 2)) hP

private example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∨ j = 0 then 1 else 0
    HasPropertyS A ∧
    (∃ A', IsRowColScaling A A' ∧
      (∀ i, ∑ j, A' i j ≤ 1 + (1 / 10 : ℝ)) ∧
      (∀ j, (2 : ℝ) / 2 - (1 / 10 : ℝ) ≤ ∑ i, A' i j)) ∧
    (∃ A', IsRowColScaling A A' ∧
      (∀ i, ∑ j, A' i j ^ 2 ≤ 1 + (1 / 10 : ℝ)) ∧
      (∀ j, (2 : ℝ) / 2 - (1 / 10 : ℝ) ≤ ∑ i, A' i j ^ 2)) := by
  intro A
  have hm : 0 < Fintype.card (Fin 2) := by decide
  have hS : HasPropertyS A := by
    rw [hasPropertyS_iff_exists_balanced_support hm]
    refine ⟨Matrix.of fun i j => if i ≠ j then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [Matrix.of_apply]
      split_ifs <;> norm_num
    · intro i j h0
      fin_cases i <;> fin_cases j <;> simp_all [A]
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_two]
    · intro j
      fin_cases j <;> simp [Fin.sum_univ_two]
  have hA : ∀ i j, 0 ≤ A i j := fun i j => by
    simp only [A, Matrix.of_apply]
    split_ifs <;> norm_num
  have h1 := exists_scaling_of_propertyS hm hA hS (ε := 1 / 10) (by norm_num)
  have h2 := exists_l2_scaling_of_propertyS hm hS (ε := 1 / 10) (by norm_num)
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using And.intro hS (And.intro h1 h2)

end Cslib.LinearAlgebra.MatrixScaling
