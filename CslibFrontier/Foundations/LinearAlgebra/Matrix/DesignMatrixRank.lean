/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, rank lower bounds for design matrices)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.MatrixScaling

import CslibFrontier.Foundations.LinearAlgebra.Matrix.TraceRank
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev

/-!
# Rank lower bounds for design matrices

Formalizes the design matrix rank lower bounds of Dvir, Saraf, and Wigderson
[DvirSarafWigderson2014, Theorem 1.3, Corollary 1.4, and Section 3 (Lemmas 3.1, 3.3, 3.4, 3.5)],
together with the `(3, k, 3)` specialization cited as Lemma 2.10 in
[BrakensiekConlonGuruswamiHeNieSankar2026, Section 2.2].

While [DvirSarafWigderson2014] states Theorem 1.3, Corollary 1.4, and Lemmas 3.4–3.5 over `ℂ`,
this module formalizes the real (`ℝ`) specialization via real symmetric Gram matrices `Aᵀ * A`,
which suffices for the real 2-query linear LCC application in
[BrakensiekConlonGuruswamiHeNieSankar2026, Section 2.2].

A `(q, k, t)`-design matrix `A` has row supports `≤ q`, column supports `≥ k`, and pairwise column
overlaps `≤ t` (`IsDesignMatrix`). Combining `MatrixScaling` and
`Cslib.ForMathlib.Matrix.sq_trace_le_rank_mul_trace_sq` from `TraceRank`, we prove Lemmas 3.1,
3.3, 3.4, and 3.5, Theorem 1.3, Corollary 1.4, and the `(3, k, 3)` bound
`|n| - 18 * |n| / k ≤ A.rank`.

## Main definitions

* `Cslib.LinearAlgebra.DesignMatrixRank.rowSupport`, `colSupport`, `colInterSupport`: row, column,
  and shared column support finsets.
* `Cslib.LinearAlgebra.DesignMatrixRank.IsDesignMatrix`: `(q, k, t)`-design matrix predicate
  ([DvirSarafWigderson2014, Definition 1.1]).
* `Cslib.LinearAlgebra.DesignMatrixRank.IsRowCover`: `c`-cover relation
  ([DvirSarafWigderson2014, Section 3.1]).

## Main results

* `Cslib.LinearAlgebra.DesignMatrixRank.exists_qCover_propertyS`,
  `exists_l2_scaling_of_cover_propertyS`, `sum_offDiag_gram_sq_le`,
  `sum_offDiag_gram_sq_le_of_row_support_le`, `rank_ge_of_gram_diag_ge`: Lemmas 3.1, 3.3, 3.4,
  and 3.5 of [DvirSarafWigderson2014].
* `Cslib.LinearAlgebra.DesignMatrixRank.rank_ge_div_of_isDesignMatrix_mt`,
  `rank_ge_of_isDesignMatrix_mt`: Theorem 1.3 of [DvirSarafWigderson2014].
* `Cslib.LinearAlgebra.DesignMatrixRank.rank_ge_div_of_isDesignMatrix`,
  `rank_ge_of_isDesignMatrix`: Corollary 1.4 of [DvirSarafWigderson2014].
* `Cslib.LinearAlgebra.DesignMatrixRank.rank_ge_of_isDesignMatrix_three_three`: Lemma 2.10 of
  [BrakensiekConlonGuruswamiHeNieSankar2026].

## References

* [Z. Dvir, S. Saraf, and A. Wigderson, *Improved rank bounds for design matrices and a new proof
  of Kelly's theorem*][DvirSarafWigderson2014], Definition 1.1, Theorem 1.3, Corollary 1.4, and
  Section 3 (Lemmas 3.1, 3.3, 3.4, 3.5)
* [J. Brakensiek, D. Conlon, V. Guruswami, X. He, J. Nie, M. Sankar, and H.-H. H. Yu, *Upper
  Bounds for CSP Non-redundancy via Locally Decodable
  Codes*][BrakensiekConlonGuruswamiHeNieSankar2026], Section 2.2 (Lemma 2.10)
-/

public section

namespace Cslib.LinearAlgebra.DesignMatrixRank

open Finset Matrix Cslib.LinearAlgebra.MatrixScaling
open scoped BigOperators

/-! ### Row/column supports and design matrices -/

/-- Support of row `i` of matrix `A`: the finset of column indices where `A i j ≠ 0`. -/
noncomputable def rowSupport {m n α : Type*} [Fintype n] [Zero α]
    (A : Matrix m n α) (i : m) : Finset n :=
  letI := Classical.decPred fun j : n => A i j ≠ 0
  Finset.univ.filter fun j => A i j ≠ 0

/-- Support of column `j` of matrix `A`: the finset of row indices where `A i j ≠ 0`. -/
noncomputable def colSupport {m n α : Type*} [Fintype m] [Zero α]
    (A : Matrix m n α) (j : n) : Finset m :=
  letI := Classical.decPred fun i : m => A i j ≠ 0
  Finset.univ.filter fun i => A i j ≠ 0

/-- Common support of columns `j₁` and `j₂` of matrix `A`: rows where both entries are nonzero. -/
noncomputable def colInterSupport {m n α : Type*} [Fintype m] [Zero α]
    (A : Matrix m n α) (j₁ j₂ : n) : Finset m :=
  letI := Classical.decPred fun i : m => A i j₁ ≠ 0 ∧ A i j₂ ≠ 0
  Finset.univ.filter fun i => A i j₁ ≠ 0 ∧ A i j₂ ≠ 0

/-- Membership characterization for `rowSupport`. -/
@[simp, scoped grind =]
theorem mem_rowSupport {m n α : Type*} [Fintype n] [Zero α]
    (A : Matrix m n α) (i : m) (j : n) : j ∈ rowSupport A i ↔ A i j ≠ 0 := by
  simp only [rowSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `colSupport`. -/
@[simp, scoped grind =]
theorem mem_colSupport {m n α : Type*} [Fintype m] [Zero α]
    (A : Matrix m n α) (j : n) (i : m) : i ∈ colSupport A j ↔ A i j ≠ 0 := by
  simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership characterization for `colInterSupport`. -/
@[simp, scoped grind =]
theorem mem_colInterSupport {m n α : Type*} [Fintype m] [Zero α]
    (A : Matrix m n α) (j₁ j₂ : n) (i : m) :
    i ∈ colInterSupport A j₁ j₂ ↔ A i j₁ ≠ 0 ∧ A i j₂ ≠ 0 := by
  simp only [colInterSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `colInterSupport A j₁ j₂` is symmetric in `j₁` and `j₂`. -/
theorem colInterSupport_comm {m n α : Type*} [Fintype m] [Zero α]
    (A : Matrix m n α) (j₁ j₂ : n) :
    colInterSupport A j₁ j₂ = colInterSupport A j₂ j₁ := by
  ext i
  grind

/-- `colInterSupport A j₁ j₂` coincides with `colSupport A j₁ ∩ colSupport A j₂`. -/
theorem colInterSupport_eq_inter {m n α : Type*} [Fintype m] [DecidableEq m] [Zero α]
    (A : Matrix m n α) (j₁ j₂ : n) :
    colInterSupport A j₁ j₂ = colSupport A j₁ ∩ colSupport A j₂ := by
  ext i
  grind

/-- Positive row/column scaling preserves `rowSupport`. -/
theorem rowSupport_of_isRowColScaling {m n : Type*} [Fintype n] {A A' : Matrix m n ℝ}
    (h : IsRowColScaling A A') (i : m) : rowSupport A' i = rowSupport A i := by
  ext j
  simp only [mem_rowSupport, h.ne_zero_iff]

/-- Positive row/column scaling preserves `colSupport`. -/
theorem colSupport_of_isRowColScaling {m n : Type*} [Fintype m] {A A' : Matrix m n ℝ}
    (h : IsRowColScaling A A') (j : n) : colSupport A' j = colSupport A j := by
  ext i
  simp only [mem_colSupport, h.ne_zero_iff]

/-- Positive row/column scaling preserves `colInterSupport`. -/
theorem colInterSupport_of_isRowColScaling {m n : Type*} [Fintype m] {A A' : Matrix m n ℝ}
    (h : IsRowColScaling A A') (j₁ j₂ : n) :
    colInterSupport A' j₁ j₂ = colInterSupport A j₁ j₂ := by
  ext i
  simp only [mem_colInterSupport, h.ne_zero_iff]

/-- **Design matrix** ([DvirSarafWigderson2014, Definition 1.1]): an `m × n` matrix `A` is a
`(q, k, t)`-design matrix if every row has support at most `q`, every column has support at least
`k`, and every pair of distinct columns shares support in at most `t` rows. -/
structure IsDesignMatrix {m n α : Type*} [Fintype m] [Fintype n] [Zero α]
    (A : Matrix m n α) (q k t : ℕ) : Prop where
  /-- Every row of `A` has at most `q` nonzero entries. -/
  row_support_le : ∀ i : m, (rowSupport A i).card ≤ q
  /-- Every column of `A` has at least `k` nonzero entries. -/
  col_support_ge : ∀ j : n, k ≤ (colSupport A j).card
  /-- Every pair of distinct columns intersects in at most `t` nonzero rows. -/
  col_inter_le : ∀ j₁ j₂ : n, j₁ ≠ j₂ → (colInterSupport A j₁ j₂).card ≤ t

/-- Positive row/column scaling preserves the `(q, k, t)`-design matrix property. -/
theorem IsDesignMatrix.of_isRowColScaling {m n : Type*} [Fintype m] [Fintype n]
    {A A' : Matrix m n ℝ} {q k t : ℕ}
    (hA : IsDesignMatrix A q k t) (hS : IsRowColScaling A A') :
    IsDesignMatrix A' q k t where
  row_support_le i := rowSupport_of_isRowColScaling hS i ▸ hA.row_support_le i
  col_support_ge j := colSupport_of_isRowColScaling hS j ▸ hA.col_support_ge j
  col_inter_le j₁ j₂ hne := colInterSupport_of_isRowColScaling hS j₁ j₂ ▸ hA.col_inter_le j₁ j₂ hne

/-- **`c`-cover of a matrix** ([DvirSarafWigderson2014, Section 3.1]): each row of `B` is drawn
from a row of `A` via a row-index map `π`, with each row index of `A` occurring at most `c` times
in `B`. -/
@[expose] def IsRowCover {m n r α : Type*} [Fintype r]
    (A : Matrix m n α) (B : Matrix r n α) (c : ℕ) : Prop :=
  ∃ π : r → m, (∀ x j, B x j = A (π x) j) ∧
    ∀ i : m,
      letI := Classical.decPred fun x : r => π x = i
      (Finset.univ.filter fun x : r => π x = i).card ≤ c

/-! ### Covering and scaling transfer lemmas (DSW14 Lemmas 3.1 & 3.3) -/

/-- **Lemma 3.1 of [DvirSarafWigderson2014]**: every `(q, k, t)`-design matrix `A` admits a
`(k * |n|) × |n|` `q`-cover `B` (indexed by `Fin k × n`) satisfying Property-S. -/
theorem exists_qCover_propertyS {m n α : Type*} [Fintype m] [Fintype n] [Zero α]
    {A : Matrix m n α} {q k t : ℕ} (hA : IsDesignMatrix A q k t) :
    ∃ B : Matrix (Fin k × n) n α, IsRowCover A B q ∧ HasPropertyS B := by
  classical
  have hex : ∀ j : n, ∃ f : Fin k ↪ m, ∀ s : Fin k, A (f s) j ≠ 0 := fun j => by
    let emb : Fin k ↪ colSupport A j :=
      (Fin.castLEEmb (hA.col_support_ge j)).trans (colSupport A j).equivFin.symm.toEmbedding
    exact ⟨emb.trans (Function.Embedding.subtype _),
      fun s => (mem_colSupport A j (emb s).val).mp (emb s).property⟩
  choose f hf using hex
  let π : Fin k × n → m := fun p => f p.2 p.1
  let B : Matrix (Fin k × n) n α := Matrix.of fun p j => A (π p) j
  refine ⟨B, ⟨π, fun _ _ => rfl, fun i => ?_⟩, fun I J hzero => ?_⟩
  · refine (Finset.card_le_card_of_injOn Prod.snd
      (fun p hp => by
        rw [Finset.mem_coe, mem_rowSupport, ← (Finset.mem_filter.mp hp).2]
        exact hf p.2 p.1)
      (fun p₁ hp₁ p₂ hp₂ h2 => by
        have h1 : f p₁.2 p₁.1 = i := (Finset.mem_filter.mp hp₁).2
        have h2' : f p₂.2 p₂.1 = i := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext ((f p₁.2).injective (by rw [h1, ← h2', ← h2])) h2)).trans
      (hA.row_support_le i)
  · have hslice : ∀ s : Fin k,
        (Finset.univ.filter fun j : n => (s, j) ∈ I).card + J.card ≤ Fintype.card n := fun s =>
      (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j hjI hjJ =>
        hf j s (hzero (s, j) (Finset.mem_filter.mp hjI).2 j hjJ))) ▸ Finset.card_le_univ _
    have hsum_I : ∑ s : Fin k, (Finset.univ.filter fun j : n => (s, j) ∈ I).card = I.card := by
      have hc : ∀ s : Fin k, (Finset.univ.filter fun j : n => (s, j) ∈ I).card =
          ∑ j : n, if (s, j) ∈ I then 1 else 0 := fun _ => by rw [Finset.sum_boole, Nat.cast_id]
      simp_rw [hc]
      rw [← Fintype.sum_prod_type (f := fun p : Fin k × n => if p ∈ I then 1 else 0)]
      simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsum_le := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hslice s
    rw [Finset.sum_add_distrib, hsum_I, Finset.sum_const, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, smul_eq_mul] at hsum_le
    rw [Fintype.card_prod, Fintype.card_fin]
    nlinarith

/-- **Lemma 3.3 of [DvirSarafWigderson2014]**: if `B` is an `r × n` `c`-cover of `A` satisfying
Property-S (`0 < |r|`, `0 < |n|`), then for every `ε > 0` there is a positive scaling `A'` of `A`
with row squared `ℓ₂` norms `≤ 1 + ε` and column squared `ℓ₂` norms `≥ (|r| / |n| - ε) / c`. -/
theorem exists_l2_scaling_of_cover_propertyS {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    (hr : 0 < Fintype.card r) (hn : 0 < Fintype.card n)
    {A : Matrix m n ℝ} {B : Matrix r n ℝ} {c : ℕ}
    (hcov : IsRowCover A B c) (hS : HasPropertyS B) {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : Matrix m n ℝ,
      IsRowColScaling A A' ∧
      (∀ i : m, ∑ j : n, A' i j ^ 2 ≤ 1 + ε) ∧
      (∀ j : n, ((Fintype.card r : ℝ) / Fintype.card n - ε) / (c : ℝ) ≤ ∑ i : m, A' i j ^ 2) := by
  classical
  rcases hcov with ⟨π, hπ, hfib⟩
  obtain ⟨B', ⟨rB, cB, hrB, hcB, hB'⟩, hBrow, hBcol⟩ := exists_l2_scaling_of_propertyS hn hS hε
  let fib (i : m) : Finset r := Finset.univ.filter fun x : r => π x = i
  have hc : 0 < c := let ⟨x₀, _⟩ := Finset.card_pos.mp hr
    ((Finset.card_pos (s := fib (π x₀))).mpr ⟨x₀, by simp [fib]⟩).trans_le (by convert hfib (π x₀))
  let rowColSq (i : m) : ℝ := ∑ j : n, (A i j * cB j) ^ 2
  let rA : m → ℝ := fun i =>
    if hne : (fib i).Nonempty then (fib i).sup' hne rB
    else if rowColSq i = 0 then 1 else 1 / Real.sqrt (rowColSq i)
  have hrA_pos : ∀ i : m, 0 < rA i := fun i => by
    simp only [rA]
    split_ifs with hne h0
    · exact lt_of_lt_of_le (hrB hne.choose) (Finset.le_sup' rB hne.choose_spec)
    · exact zero_lt_one
    · exact one_div_pos.mpr (Real.sqrt_pos.mpr
        (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)))
  let A' : Matrix m n ℝ := scaleMatrix A rA cB
  refine ⟨A', ⟨rA, cB, hrA_pos, hcB, fun _ _ => rfl⟩, fun i => ?_, fun j => ?_⟩
  · have hsq_eq : ∑ j : n, A' i j ^ 2 = rA i ^ 2 * rowColSq i := by
      simp only [A', scaleMatrix_apply, rowColSq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsq_eq]
    simp only [rA]
    split_ifs with hne h0
    · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hne rB
      have hEq : rB x₀ ^ 2 * rowColSq i = ∑ j : n, B' x₀ j ^ 2 := by
        simp only [rowColSq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB' x₀ j, hπ x₀ j, (Finset.mem_filter.mp hx₀).2]
        ring
      rw [hmax, hEq]
      exact hBrow x₀
    · rw [h0, mul_zero]
      linarith
    · have hpos : 0 < rowColSq i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
      rw [div_pow, one_pow, Real.sq_sqrt hpos.le, one_div, inv_mul_cancel₀ hpos.ne']
      linarith
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hc)]
    have hstep1 : ∑ x : r, B' x j ^ 2 ≤ ∑ i : m, ∑ _x ∈ fib i, A' i j ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := (Finset.univ : Finset m))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hx => ?_
      have hne : (fib i).Nonempty := ⟨x, hx⟩
      have hle : rB x ≤ rA i := by
        simp only [rA, dite_eq_left hne]
        exact Finset.le_sup' rB hx
      rw [hB' x j, hπ x j, (Finset.mem_filter.mp hx).2]
      simp only [A', scaleMatrix_apply]
      have hsq : rB x ^ 2 ≤ rA i ^ 2 := by nlinarith [hrB x, hrA_pos i]
      calc (rB x * A i j * cB j) ^ 2 = rB x ^ 2 * (A i j * cB j) ^ 2 := by ring
        _ ≤ rA i ^ 2 * (A i j * cB j) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = (rA i * A i j * cB j) ^ 2 := by ring
    have hstep2 : ∑ i : m, ∑ _x ∈ fib i, A' i j ^ 2 ≤ (∑ i : m, A' i j ^ 2) * (c : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by convert hfib i)) (sq_nonneg _)
    exact (hBcol j).trans (hstep1.trans hstep2)

/-! ### Gram off-diagonal and diagonal-dominance rank bounds (DSW14 Lemmas 3.4 & 3.5) -/

private lemma sum_sq_eq_offDiag_add_diag {n : Type*} [Fintype n] [DecidableEq n] (f : n → ℝ) :
    (∑ j : n, f j) ^ 2 =
      (∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, f j₁ * f j₂) + ∑ j : n, f j ^ 2 := by
  have hsq : (∑ j : n, f j) ^ 2 = ∑ j₁ : n, ∑ j₂ : n, f j₁ * f j₂ := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hsq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j₁ _ => by
    rw [← Finset.sum_erase_add Finset.univ (fun j₂ => f j₁ * f j₂) (Finset.mem_univ j₁), sq]

private lemma sum_offDiag_gram_sq_le_of_row_factor {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {t : ℕ} {α β : ℝ} (hα : 0 ≤ α)
    (hrow : ∀ i : m, ∑ j : n, A i j ^ 2 ≤ β)
    (hinter : ∀ j₁ j₂ : n, j₁ ≠ j₂ → (colInterSupport A j₁ j₂).card ≤ t)
    (hfac : ∀ i : m, ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, A i j₁ ^ 2 * A i j₂ ^ 2 ≤
      α * (∑ j : n, A i j ^ 2) ^ 2) :
    ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Aᵀ * A) j₁ j₂ ^ 2 ≤
      α * (t : ℝ) * (Fintype.card m : ℝ) * β ^ 2 := by
  have hpair : ∀ j₁ j₂ : n, j₁ ≠ j₂ →
      (Aᵀ * A) j₁ j₂ ^ 2 ≤ (t : ℝ) * ∑ i : m, A i j₁ ^ 2 * A i j₂ ^ 2 := fun j₁ j₂ hne => by
    let S := colInterSupport A j₁ j₂
    have hgram : (Aᵀ * A) j₁ j₂ = ∑ i ∈ S, A i j₁ * A i j₂ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => by
        by_contra hmul
        exact hiS ((mem_colInterSupport A j₁ j₂ i).mpr
          ⟨left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩)).symm
    rw [hgram]
    calc (∑ i ∈ S, A i j₁ * A i j₂) ^ 2
        ≤ (S.card : ℝ) * ∑ i ∈ S, (A i j₁ * A i j₂) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (t : ℝ) * ∑ i ∈ S, (A i j₁ * A i j₂) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hinter j₁ j₂ hne))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ (t : ℝ) * ∑ i : m, A i j₁ ^ 2 * A i j₂ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
          simp_rw [mul_pow]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Aᵀ * A) j₁ j₂ ^ 2
      ≤ ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, ((t : ℝ) * ∑ i : m, A i j₁ ^ 2 * A i j₂ ^ 2) :=
        Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ hj₂ =>
          hpair j₁ j₂ (Finset.ne_of_mem_erase hj₂).symm
    _ = (t : ℝ) * ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, ∑ i : m, A i j₁ ^ 2 * A i j₂ ^ 2 := by
        simp only [← Finset.mul_sum]
    _ = (t : ℝ) * ∑ i : m, ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, A i j₁ ^ 2 * A i j₂ ^ 2 := by
        congr 1
        have hswap : ∀ j₁ : n,
            ∑ j₂ ∈ Finset.univ.erase j₁, ∑ i : m, A i j₁ ^ 2 * A i j₂ ^ 2 =
            ∑ i : m, ∑ j₂ ∈ Finset.univ.erase j₁, A i j₁ ^ 2 * A i j₂ ^ 2 :=
          fun _ => Finset.sum_comm
        simp_rw [hswap]
        exact Finset.sum_comm
    _ ≤ (t : ℝ) * ∑ _i : m, α * β ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          (hfac i).trans (mul_le_mul_of_nonneg_left
            (by nlinarith [hrow i, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
              sq_nonneg (A i j)]) hα)) (Nat.cast_nonneg t)
    _ = α * (t : ℝ) * (Fintype.card m : ℝ) * β ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- **Lemma 3.4 (first bound) of [DvirSarafWigderson2014]**: if every row of `A : Matrix m n ℝ` has
squared `ℓ₂` norm at most `β` and distinct columns intersect in at most `t` nonzero rows, then
`∑_{j₁ ≠ j₂} ((Aᵀ * A) j₁ j₂)^2 ≤ t * |m| * β^2`. -/
theorem sum_offDiag_gram_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {t : ℕ} {β : ℝ}
    (hrow : ∀ i : m, ∑ j : n, A i j ^ 2 ≤ β)
    (hinter : ∀ j₁ j₂ : n, j₁ ≠ j₂ → (colInterSupport A j₁ j₂).card ≤ t) :
    ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Aᵀ * A) j₁ j₂ ^ 2 ≤
      (t : ℝ) * (Fintype.card m : ℝ) * β ^ 2 := by
  simpa only [one_mul] using sum_offDiag_gram_sq_le_of_row_factor A zero_le_one hrow hinter
    fun i => by
      have h1 := sum_sq_eq_offDiag_add_diag (fun j => A i j ^ 2)
      have h2 : 0 ≤ ∑ j : n, (A i j ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith

/-- **Lemma 3.4 (refined bound) of [DvirSarafWigderson2014]**: when each row of `A` also has at
most `q` nonzero entries (`1 ≤ q`), the off-diagonal squared Frobenius norm of `Aᵀ * A` satisfies
`∑_{j₁ ≠ j₂} ((Aᵀ * A) j₁ j₂)^2 ≤ (1 - 1 / q) * t * |m| * β^2`. -/
theorem sum_offDiag_gram_sq_le_of_row_support_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {q t : ℕ} (hq : 1 ≤ q) {β : ℝ}
    (hrow : ∀ i : m, ∑ j : n, A i j ^ 2 ≤ β)
    (hsupp : ∀ i : m, (rowSupport A i).card ≤ q)
    (hinter : ∀ j₁ j₂ : n, j₁ ≠ j₂ → (colInterSupport A j₁ j₂).card ≤ t) :
    ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Aᵀ * A) j₁ j₂ ^ 2 ≤
      (1 - 1 / (q : ℝ)) * (t : ℝ) * (Fintype.card m : ℝ) * β ^ 2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h1q : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr ((div_le_one hqR).mpr (by exact_mod_cast hq))
  refine sum_offDiag_gram_sq_le_of_row_factor A h1q hrow hinter fun i => ?_
  have hsplit := sum_sq_eq_offDiag_add_diag (fun j => A i j ^ 2)
  have hR : ∑ j : n, A i j ^ 2 = ∑ j ∈ rowSupport A i, A i j ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
      rw [not_not.mp ((mem_rowSupport A i j).not.mp hj)]
      norm_num).symm
  have hcs : (∑ j : n, A i j ^ 2) ^ 2 ≤ (q : ℝ) * ∑ j : n, (A i j ^ 2) ^ 2 := by
    rw [hR]
    calc (∑ j ∈ rowSupport A i, A i j ^ 2) ^ 2
        ≤ ((rowSupport A i).card : ℝ) * ∑ j ∈ rowSupport A i, (A i j ^ 2) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (q : ℝ) * ∑ j ∈ rowSupport A i, (A i j ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsupp i))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ (q : ℝ) * ∑ j : n, (A i j ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) hqR.le
  have hdiv : (∑ j : n, A i j ^ 2) ^ 2 / (q : ℝ) ≤ ∑ j : n, (A i j ^ 2) ^ 2 :=
    (div_le_iff₀ hqR).mpr (by linarith)
  have hring : (1 - 1 / (q : ℝ)) * (∑ j : n, A i j ^ 2) ^ 2 =
      (∑ j : n, A i j ^ 2) ^ 2 - (∑ j : n, A i j ^ 2) ^ 2 / (q : ℝ) := by ring
  linarith

/-- **Lemma 3.5 of [DvirSarafWigderson2014] for real Gram matrices**: if `A : Matrix m n ℝ` has
Gram diagonal entries `(Aᵀ * A) j j ≥ L ≥ 0`, then normalizing the columns of `A` and applying
`Cslib.ForMathlib.Matrix.sq_trace_le_rank_mul_trace_sq` yields
`(|n| * L)^2 ≤ A.rank * (|n| * L^2 + ∑_{j₁ ≠ j₂} ((Aᵀ * A) j₁ j₂)^2)`. -/
theorem rank_ge_of_gram_diag_ge {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hdiag : ∀ j : n, L ≤ (Aᵀ * A) j j) :
    ((Fintype.card n : ℝ) * L) ^ 2 ≤
      (A.rank : ℝ) * ((Fintype.card n : ℝ) * L ^ 2 +
        ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Aᵀ * A) j₁ j₂ ^ 2) := by
  rcases hL.eq_or_lt with rfl | hL
  · simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let d : n → ℝ := fun j => Real.sqrt (L / (Aᵀ * A) j j)
  have hdiag_pos : ∀ j : n, 0 < (Aᵀ * A) j j := fun j => lt_of_lt_of_le hL (hdiag j)
  have hd_sq : ∀ j : n, d j ^ 2 = L / (Aᵀ * A) j j := fun j =>
    Real.sq_sqrt (div_nonneg hL.le (hdiag_pos j).le)
  have hd_le : ∀ j : n, d j ^ 2 ≤ 1 := fun j =>
    (hd_sq j).symm ▸ (div_le_one (hdiag_pos j)).mpr (hdiag j)
  let B : Matrix m n ℝ := scaleMatrix A (fun _ => 1) d
  have hBgram : ∀ j₁ j₂ : n, (Bᵀ * B) j₁ j₂ = d j₁ * (Aᵀ * A) j₁ j₂ * d j₂ := fun j₁ j₂ => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, B, scaleMatrix_apply, one_mul,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hBdiag : ∀ j : n, (Bᵀ * B) j j = L := fun j => by
    rw [hBgram j j, show d j * (Aᵀ * A) j j * d j = d j ^ 2 * (Aᵀ * A) j j by ring, hd_sq j,
      div_mul_cancel₀ L (hdiag_pos j).ne']
  have htr : (Bᵀ * B).trace = (Fintype.card n : ℝ) * L := by
    simp only [Matrix.trace, Matrix.diag, hBdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htr_sq : ((Bᵀ * B) * (Bᵀ * B)).trace =
      (Fintype.card n : ℝ) * L ^ 2 +
      ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Bᵀ * B) j₁ j₂ ^ 2 := by
    have h1 : ((Bᵀ * B) * (Bᵀ * B)).trace = ∑ j₁ : n, ∑ j₂ : n, (Bᵀ * B) j₁ j₂ ^ 2 := by
      let M := Bᵀ * B
      change (M * M).trace = ∑ j₁ : n, ∑ j₂ : n, M j₁ j₂ ^ 2
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by
        rw [show M j₂ j₁ = M j₁ j₂ by simp only [M, Matrix.mul_apply, Matrix.transpose_apply,
          mul_comm], sq]
    have h2 : ∑ j₁ : n, ∑ j₂ : n, (Bᵀ * B) j₁ j₂ ^ 2 = (∑ j₁ : n, (Bᵀ * B) j₁ j₁ ^ 2) +
        ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Bᵀ * B) j₁ j₂ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j₁ _ => by
        rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ j₁)]
    rw [h1, h2]
    simp only [hBdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hoff_le :
      ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Bᵀ * B) j₁ j₂ ^ 2 ≤
      ∑ j₁ : n, ∑ j₂ ∈ Finset.univ.erase j₁, (Aᵀ * A) j₁ j₂ ^ 2 :=
    Finset.sum_le_sum fun j₁ _ => Finset.sum_le_sum fun j₂ _ => by
      rw [hBgram j₁ j₂, show (d j₁ * (Aᵀ * A) j₁ j₂ * d j₂) ^ 2 =
        (d j₁ ^ 2 * d j₂ ^ 2) * (Aᵀ * A) j₁ j₂ ^ 2 by ring]
      have := mul_le_mul (hd_le j₁) (hd_le j₂) (sq_nonneg _) zero_le_one
      nlinarith [sq_nonneg ((Aᵀ * A) j₁ j₂)]
  have htrace := Cslib.ForMathlib.Matrix.sq_trace_le_rank_mul_trace_sq B
  rw [htr, htr_sq, rank_scaleMatrix A (fun _ => one_ne_zero)
    (fun j => (Real.sqrt_pos.mpr (div_pos hL (hdiag_pos j))).ne')] at htrace
  exact htrace.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

/-! ### Main rank bounds (DSW14 Theorem 1.3 & Corollary 1.4) -/

private lemma natCast_mul_sub_one_nonneg (q : ℕ) : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) - 1) := by
  rcases q with _ | q'
  · simp only [Nat.cast_zero, zero_mul, le_refl]
  · cast_nlinarith

private lemma mul_sub_le_div_one_add {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) :
    n * (1 - x) ≤ n / (1 + x) := by
  have h1 : 1 - x ≤ 1 / (1 + x) := (le_div_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg x])
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h1 hn

private lemma quad_limit_le {P Q R k : ℝ} (hk : 0 < k) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (h : ∀ ε : ℝ, 0 < ε → ε < k → P * (k - ε) ^ 2 ≤ Q * (k - ε) ^ 2 + R * (1 + ε) ^ 2) :
    P * k ^ 2 ≤ Q * k ^ 2 + R := by
  by_contra hlt
  set Δ := P * k ^ 2 - (Q * k ^ 2 + R)
  set C := 2 * P * k + 3 * R + 1
  have hΔ : 0 < Δ := sub_pos.mpr (lt_of_not_ge hlt)
  have hC : 0 < C := by positivity
  let ε := min (k / 2) (min (1 / 2) (Δ / (2 * C)))
  have hε_pos : 0 < ε := lt_min (half_pos hk) (lt_min (by norm_num) (div_pos hΔ (by positivity)))
  have hε_1 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hε_Δ : C * ε ≤ Δ / 2 := by
    calc C * ε ≤ C * (Δ / (2 * C)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC.le
      _ = Δ / 2 := by field_simp [hC.ne']
  have hε_k : ε < k := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hk)
  have hstep := h ε hε_pos hε_k
  have h1 : P * k ^ 2 - 2 * P * k * ε ≤ P * (k - ε) ^ 2 := by nlinarith [sq_nonneg ε]
  have h2 : Q * (k - ε) ^ 2 ≤ Q * k ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hQ
  have h3 : R * (1 + ε) ^ 2 ≤ R + 3 * R * ε := by nlinarith
  linarith

/-- **Theorem 1.3 (fractional form) of [DvirSarafWigderson2014]**: if `A : Matrix m n ℝ` is a
`(q, k, t)`-design matrix with `1 ≤ k`, then
`|n| / (1 + q * (q - 1) * |m| * t / (|n| * k^2)) ≤ A.rank`. -/
theorem rank_ge_div_of_isDesignMatrix_mt {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {q k t : ℕ} (hk : 1 ≤ k) (hA : IsDesignMatrix A q k t) :
    (Fintype.card n : ℝ) /
        (1 + (q : ℝ) * ((q : ℝ) - 1) * (Fintype.card m : ℝ) * (t : ℝ) /
          ((Fintype.card n : ℝ) * (k : ℝ) ^ 2)) ≤ (A.rank : ℝ) := by
  classical
  rcases eq_or_ne (Fintype.card n) 0 with hn0 | hn0
  · simp only [hn0, Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _
  have hn : 0 < Fintype.card n := Nat.pos_of_ne_zero hn0
  have hnR : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq : 1 ≤ q := by
    obtain ⟨j₀, _⟩ := Finset.card_pos.mp hn
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le Nat.zero_lt_one (hk.trans (hA.col_support_ge j₀)))
    exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j₀, (mem_rowSupport A i₀ j₀).mpr
      ((mem_colSupport A j₀ i₀).mp hi₀)⟩)).trans (hA.row_support_le i₀)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqnonneg : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) := natCast_mul_sub_one_nonneg q
  obtain ⟨B, hBcov, hBS⟩ := exists_qCover_propertyS hA
  have hr_card : Fintype.card (Fin k × n) = k * Fintype.card n := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hr_pos : 0 < Fintype.card (Fin k × n) := hr_card ▸ Nat.mul_pos hk hn
  have hcore := quad_limit_le (P := (Fintype.card n : ℝ) ^ 2)
    (Q := (A.rank : ℝ) * (Fintype.card n : ℝ))
    (R := (A.rank : ℝ) * ((q : ℝ) * ((q : ℝ) - 1) * (Fintype.card m : ℝ) * (t : ℝ)))
    hkR (by positivity) (by positivity) (by positivity) fun ε hε hεk => by
      obtain ⟨A', hA'S, hA'row, hA'col⟩ :=
        exists_l2_scaling_of_cover_propertyS hr_pos hn hBcov hBS hε
      have hA'des : IsDesignMatrix A' q k t := hA.of_isRowColScaling hA'S
      have hdiag : ∀ j : n, ((k : ℝ) - ε) / (q : ℝ) ≤ (A'ᵀ * A') j j := fun j => by
        have hcolj := hA'col j
        rw [hr_card, Nat.cast_mul, mul_div_cancel_right₀ _ hnR.ne'] at hcolj
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using hcolj
      have hgram := rank_ge_of_gram_diag_ge A' (div_pos (sub_pos.mpr hεk) hqR).le hdiag
      have hoff := sum_offDiag_gram_sq_le_of_row_support_le A' hq
        hA'row hA'des.row_support_le hA'des.col_inter_le
      rw [hA'S.rank_eq] at hgram
      have hmul := mul_le_mul_of_nonneg_right
        (hgram.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hoff) (Nat.cast_nonneg _)))
        (sq_nonneg (q : ℝ))
      have hlhs : ((Fintype.card n : ℝ) * (((k : ℝ) - ε) / (q : ℝ))) ^ 2 * (q : ℝ) ^ 2 =
          (Fintype.card n : ℝ) ^ 2 * ((k : ℝ) - ε) ^ 2 := by field_simp [hqR.ne']
      have hrhs : (A.rank : ℝ) * ((Fintype.card n : ℝ) * (((k : ℝ) - ε) / (q : ℝ)) ^ 2 +
          (1 - 1 / (q : ℝ)) * (t : ℝ) * (Fintype.card m : ℝ) * (1 + ε) ^ 2) * (q : ℝ) ^ 2 =
          (A.rank : ℝ) * (Fintype.card n : ℝ) * ((k : ℝ) - ε) ^ 2 +
          (A.rank : ℝ) * ((q : ℝ) * ((q : ℝ) - 1) * (Fintype.card m : ℝ) * (t : ℝ)) *
            (1 + ε) ^ 2 := by field_simp [hqR.ne']
      linarith
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_right₀ (by positivity :
    0 < (Fintype.card n : ℝ) * (k : ℝ) ^ 2)]
  have hrhs : (A.rank : ℝ) * (1 + (q : ℝ) * ((q : ℝ) - 1) * (Fintype.card m : ℝ) * (t : ℝ) /
      ((Fintype.card n : ℝ) * (k : ℝ) ^ 2)) * ((Fintype.card n : ℝ) * (k : ℝ) ^ 2) =
      (A.rank : ℝ) * (Fintype.card n : ℝ) * (k : ℝ) ^ 2 +
      (A.rank : ℝ) * ((q : ℝ) * ((q : ℝ) - 1) * (Fintype.card m : ℝ) * (t : ℝ)) := by
    field_simp [hnR.ne', hkR.ne']
  nlinarith

/-- **Theorem 1.3 (linear form) of [DvirSarafWigderson2014]**: if `A : Matrix m n ℝ` is a
`(q, k, t)`-design matrix with `1 ≤ k`, then
`|n| - |m| * t * q * (q - 1) / k^2 ≤ A.rank`. -/
theorem rank_ge_of_isDesignMatrix_mt {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {q k t : ℕ} (hk : 1 ≤ k) (hA : IsDesignMatrix A q k t) :
    (Fintype.card n : ℝ) -
        (Fintype.card m : ℝ) * (t : ℝ) * (q : ℝ) * ((q : ℝ) - 1) / (k : ℝ) ^ 2 ≤ (A.rank : ℝ) := by
  have hqnonneg : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) := natCast_mul_sub_one_nonneg q
  rcases eq_or_ne (Fintype.card n) 0 with hn0 | hn0
  · rw [hn0]
    simp only [Nat.cast_zero, zero_sub]
    have h0 : 0 ≤ (Fintype.card m : ℝ) * (t : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) / (k : ℝ) ^ 2 := by
      positivity
    have hring : (Fintype.card m : ℝ) * (t : ℝ) * (q : ℝ) * ((q : ℝ) - 1) / (k : ℝ) ^ 2 =
        (Fintype.card m : ℝ) * (t : ℝ) * ((q : ℝ) * ((q : ℝ) - 1)) / (k : ℝ) ^ 2 := by ring
    linarith [Nat.cast_nonneg (α := ℝ) A.rank]
  have hnR : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set x := (q : ℝ) * ((q : ℝ) - 1) * (Fintype.card m : ℝ) * (t : ℝ) /
      ((Fintype.card n : ℝ) * (k : ℝ) ^ 2)
  have hEq : (Fintype.card n : ℝ) * (1 - x) = (Fintype.card n : ℝ) -
      (Fintype.card m : ℝ) * (t : ℝ) * (q : ℝ) * ((q : ℝ) - 1) / (k : ℝ) ^ 2 := by
    simp only [x]
    field_simp [hnR.ne', hkR.ne']
  exact hEq ▸ (mul_sub_le_div_one_add hnR.le (by positivity)).trans
    (rank_ge_div_of_isDesignMatrix_mt A hk hA)

/-- **Corollary 1.4 (fractional form) of [DvirSarafWigderson2014]**: if `A : Matrix m n ℝ` is a
`(q, k, t)`-design matrix with `1 ≤ k`, then
`|n| / (1 + q * (q - 1) * t / k) ≤ A.rank`. -/
theorem rank_ge_div_of_isDesignMatrix {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {q k t : ℕ} (hk : 1 ≤ k) (hA : IsDesignMatrix A q k t) :
    (Fintype.card n : ℝ) / (1 + (q : ℝ) * ((q : ℝ) - 1) * (t : ℝ) / (k : ℝ)) ≤ (A.rank : ℝ) := by
  classical
  rcases eq_or_ne (Fintype.card n) 0 with hn0 | hn0
  · simp only [hn0, Nat.cast_zero, zero_div]
    exact Nat.cast_nonneg _
  choose S hSsub hScard using fun j : n => Finset.exists_subset_card_eq (hA.col_support_ge j)
  let R : Finset m := Finset.univ.biUnion S
  have hRcard : R.card ≤ Fintype.card n * k :=
    Finset.card_biUnion_le.trans (by
      simp only [hScard, Finset.sum_const, Finset.card_univ, smul_eq_mul, le_refl])
  let A' : Matrix R n ℝ := A.submatrix Subtype.val id
  have hA'des : IsDesignMatrix A' q k t :=
    ⟨fun i => (Finset.card_le_card fun j hj => by
        simpa only [mem_rowSupport, A', Matrix.submatrix_apply, id_eq] using hj).trans
        (hA.row_support_le i.val),
     fun j => by
      let emb : S j ↪ colSupport A' j :=
        ⟨fun i => ⟨⟨i.val, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, i.property⟩⟩,
            (mem_colSupport A' j _).mpr ((mem_colSupport A j i.val).mp (hSsub j i.property))⟩,
          fun _ _ h => Subtype.ext (congrArg (fun x => x.val.val) h)⟩
      simpa only [Fintype.card_coe, hScard j] using Fintype.card_le_of_injective emb emb.injective,
     fun j₁ j₂ hne => (Finset.card_le_card_of_injOn Subtype.val
        (fun x hx => (mem_colInterSupport A j₁ j₂ x.val).mpr
          ((mem_colInterSupport A' j₁ j₂ x).mp hx))
        (fun _ _ _ _ h => Subtype.ext h)).trans (hA.col_inter_le j₁ j₂ hne)⟩
  have hnR : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hqnonneg : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) := natCast_mul_sub_one_nonneg q
  have hRcardR : (Fintype.card R : ℝ) ≤ (Fintype.card n : ℝ) * (k : ℝ) := by
    rw [Fintype.card_coe]
    exact_mod_cast hRcard
  have hterm : (q : ℝ) * ((q : ℝ) - 1) * (Fintype.card R : ℝ) * (t : ℝ) /
      ((Fintype.card n : ℝ) * (k : ℝ) ^ 2) ≤ (q : ℝ) * ((q : ℝ) - 1) * (t : ℝ) / (k : ℝ) := by
    have hnum : (q : ℝ) * ((q : ℝ) - 1) * (Fintype.card R : ℝ) * (t : ℝ) ≤
        (q : ℝ) * ((q : ℝ) - 1) * ((Fintype.card n : ℝ) * (k : ℝ)) * (t : ℝ) := by
      have hqt : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) * (t : ℝ) := by positivity
      nlinarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by
      field_simp [hnR.ne', hkR.ne'])
  have hdiv := div_le_div_of_nonneg_left hnR.le (by positivity) (by linarith :
    1 + (q : ℝ) * ((q : ℝ) - 1) * (Fintype.card R : ℝ) * (t : ℝ) /
      ((Fintype.card n : ℝ) * (k : ℝ) ^ 2) ≤ 1 + (q : ℝ) * ((q : ℝ) - 1) * (t : ℝ) / (k : ℝ))
  exact hdiv.trans ((rank_ge_div_of_isDesignMatrix_mt A' hk hA'des).trans
    (Nat.cast_le.mpr (Matrix.rank_submatrix_le_of_finite_width A Subtype.val id)))

/-- **Corollary 1.4 (linear form) of [DvirSarafWigderson2014]**: if `A : Matrix m n ℝ` is a
`(q, k, t)`-design matrix with `1 ≤ k`, then
`|n| - |n| * t * q * (q - 1) / k ≤ A.rank`. -/
theorem rank_ge_of_isDesignMatrix {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {q k t : ℕ} (hk : 1 ≤ k) (hA : IsDesignMatrix A q k t) :
    (Fintype.card n : ℝ) -
        (Fintype.card n : ℝ) * (t : ℝ) * (q : ℝ) * ((q : ℝ) - 1) / (k : ℝ) ≤ (A.rank : ℝ) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hqnonneg : 0 ≤ (q : ℝ) * ((q : ℝ) - 1) := natCast_mul_sub_one_nonneg q
  set x := (q : ℝ) * ((q : ℝ) - 1) * (t : ℝ) / (k : ℝ)
  have hEq : (Fintype.card n : ℝ) * (1 - x) = (Fintype.card n : ℝ) -
      (Fintype.card n : ℝ) * (t : ℝ) * (q : ℝ) * ((q : ℝ) - 1) / (k : ℝ) := by
    simp only [x]
    field_simp [hkR.ne']
  exact hEq ▸ (mul_sub_le_div_one_add (Nat.cast_nonneg _) (by positivity)).trans
    (rank_ge_div_of_isDesignMatrix A hk hA)

/-- **Lemma 2.10 of [BrakensiekConlonGuruswamiHeNieSankar2026]** (specialization of
[DvirSarafWigderson2014, Corollary 1.4] to `q = 3, t = 3`): if `A : Matrix m n ℝ` is a
`(3, k, 3)`-design matrix with `1 ≤ k`, then `|n| - 18 * |n| / k ≤ A.rank`. -/
theorem rank_ge_of_isDesignMatrix_three_three {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {k : ℕ} (hk : 1 ≤ k) (hA : IsDesignMatrix A 3 k 3) :
    (Fintype.card n : ℝ) - 18 * (Fintype.card n : ℝ) / (k : ℝ) ≤ (A.rank : ℝ) := by
  have h := rank_ge_of_isDesignMatrix A hk hA
  have hEq : (Fintype.card n : ℝ) * ((3 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 1) / (k : ℝ) =
      18 * (Fintype.card n : ℝ) / (k : ℝ) := by
    norm_num
    ring
  linarith

/-! ### Non-vacuity witness -/

private example :
    let coord (p : Fin 20 × Fin 20) : Fin 3 → Fin 20
      | ⟨0, _⟩ => p.1
      | ⟨1, _⟩ => p.2
      | ⟨2, _⟩ => ⟨(p.1.val + p.2.val) % 20, Nat.mod_lt _ (by decide)⟩
    let A : Matrix (Fin 20 × Fin 20) (Fin 3 × Fin 20) ℝ :=
      Matrix.of fun p j => if j.2 = coord p j.1 then 1 else 0
    IsDesignMatrix A 3 20 3 ∧ 54 ≤ A.rank ∧ 42 ≤ A.rank ∧ 6 ≤ A.rank := by
  intro coord A
  have hnz : ∀ p j, A p j ≠ 0 ↔ j.2 = coord p j.1 := fun p j => by
    simp only [A, Matrix.of_apply]
    split_ifs with h <;> simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, h]
  have hD : ∀ t, 1 ≤ t → IsDesignMatrix A 3 20 t := fun t ht =>
    ⟨fun p => by
      have hsub : rowSupport A p ⊆ Finset.univ.image fun c : Fin 3 => (c, coord p c) := by
        intro ⟨c, x⟩ hx
        rw [mem_rowSupport, hnz] at hx
        exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, Prod.ext rfl hx.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by decide)),
     fun ⟨c, x⟩ => by
      let g : Fin 20 → Fin 20 × Fin 20 := match c with
        | ⟨0, _⟩ => fun u => (x, u)
        | ⟨1, _⟩ => fun u => (u, x)
        | ⟨2, _⟩ => fun u => (u, ⟨(20 + x.val - u.val) % 20, Nat.mod_lt _ (by decide)⟩)
      have hinj : Function.Injective g := fun u₁ u₂ h => by
        fin_cases c <;> simp only [g, Prod.mk.injEq] at h <;> first | exact h.1 | exact h.2
      have hmem : ∀ u, g u ∈ colSupport A (c, x) := fun u => by
        rw [mem_colSupport, hnz]
        fin_cases c <;> simp only [g, coord, Fin.ext_iff]
        omega
      have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) g (fun u _ => hmem u)
        (fun u₁ _ u₂ _ h => hinj h)
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard,
     fun ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ hne => (Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ => by
      have hne' : c₁.val ≠ c₂.val ∨ x₁.val ≠ x₂.val := by
        by_contra h
        push Not at h
        exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      rcases (mem_colInterSupport A _ _ _).mp hp₁ with ⟨h11, h12⟩
      rcases (mem_colInterSupport A _ _ _).mp hp₂ with ⟨h21, h22⟩
      rw [hnz] at h11 h12 h21 h22
      fin_cases c₁ <;> fin_cases c₂ <;> simp only [coord, Fin.ext_iff] at h11 h12 h21 h22 hne'
      all_goals exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))).trans ht⟩
  have h13 := rank_ge_of_isDesignMatrix_mt A (by norm_num) (hD 1 le_rfl)
  have h14 := rank_ge_of_isDesignMatrix A (by norm_num) (hD 1 le_rfl)
  have h210 := rank_ge_of_isDesignMatrix_three_three A (by norm_num) (hD 3 (by norm_num))
  simp only [Fintype.card_prod, Fintype.card_fin] at h13 h14 h210
  refine ⟨hD 3 (by norm_num), ?_, ?_, ?_⟩
  · exact Nat.le_of_not_lt fun h => by cast_linarith [h13]
  · exact Nat.le_of_not_lt fun h => by cast_linarith [h14]
  · exact Nat.le_of_not_lt fun h => by cast_linarith [h210]

end Cslib.LinearAlgebra.DesignMatrixRank
