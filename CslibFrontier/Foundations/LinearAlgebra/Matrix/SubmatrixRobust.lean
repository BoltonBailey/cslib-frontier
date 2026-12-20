/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Field.ZMod

/-!
# Submatrix-robust matrices

A matrix is *submatrix-robust* with deficiency `t` (`Matrix.SubmatrixRobust`) when every square
block of it, with `k` rows and `k` columns, has rank at least `k - t`; then every block has rank
at least its smaller side minus `t` (`Matrix.SubmatrixRobust.min_le`).

**Existence by counting** (`Matrix.exists_submatrixRobust`). A square block of an `m × m` matrix
over `𝔽₂` with `k` rows and rank `r` has `r` columns spanning all of its columns. So the matrix is
determined by those columns, the coefficients expressing each other column of the block in terms
of them, and its entries outside the remaining `k × (k - r)` block. Counting these descriptions, at
most `2 ^ (m² - (k - r)²)` matrices are deficient by `k - r` on given sets of rows and columns with
a given spanning set. A union bound over the fewer than `2 ^ (3 m)` choices shows that some matrix
has every square block of rank at least `k - t` once `(t + 1)² > 3 m`. The deficiency
`t = 2 ⌊√m⌋ + 1` qualifies.

**Cut ranks of bilinear forms** (`Matrix.SubmatrixRobust.le_cutRank_add`). Place a robust `k × k`
matrix `R` on a block of a square matrix `M` whose rows and columns are disjoint sets of indices,
with zeros elsewhere, so that the quadratic form of `M` is a bilinear form `xᵀ R y`. A set `U` of
indices cuts the rows of `R` into `x ∩ U` and `x \ U`, and its columns likewise; the block of the
polar matrix `M + Mᵀ` with rows `U` and columns `Uᶜ` contains, on disjoint sets of columns, the
block of `R` with rows `x ∩ U` and columns `y \ U` and the transpose of the block with rows `x \ U`
and columns `y ∩ U` (`Matrix.add_blockRank_le_cutRank_add_transpose`). If there are at most
`2 k + 1` indices and `|U| = k`, the two blocks have total rank at least `k - 1 - 2 t`.

## Main definitions

* `Matrix.SubmatrixRobust M t`: every square block of `M` with `k` rows has rank at least `k - t`.
* `Matrix.DisjointBlockRobust M t`: every square block of `M` on disjoint row and column sets with
  `k` rows has rank at least `k - t`.
* `Matrix.UpperIdx`, `Matrix.toUpper`, `Matrix.polarUpper`: strict upper-triangular index pairs,
  strict upper-triangular matrices, and their symmetric hollow polar matrices `M + Mᵀ`.

## Main results

* `Matrix.SubmatrixRobust.min_le`: every block of a robust matrix has nearly full rank.
* `Matrix.DisjointBlockRobust.min_le`, `Matrix.DisjointBlockRobust.min_le_cutRank_add`: every
  disjoint block (and every cut) of a disjoint-block-robust matrix has nearly full rank.
* `Matrix.exists_submatrixRobust_of_lt`, `Matrix.exists_submatrixRobust`: robust matrices over
  `𝔽₂` exist, by counting.
* `Matrix.exists_polarUpper_disjointBlockRobust`, `Matrix.exists_disjointBlockRobust_of_lt`,
  `Matrix.exists_disjointBlockRobust`: strict upper-triangular matrices over `𝔽₂` with
  disjoint-block-robust polar matrices exist, by counting.
* `Matrix.add_blockRank_le_cutRank_add_transpose`: the cut rank of a bilinear form.
* `Matrix.SubmatrixRobust.le_cutRank_add`: bisections of a robust bilinear form have nearly full
  cut rank.
-/

@[expose] public section

namespace Matrix

variable {m n ι κ κ' K : Type*} [Field K]

/-- `M` is *submatrix-robust* with deficiency `t`: every square block of `M`, with `k` rows and `k`
columns, has rank at least `k - t`. Both index types are required to be finite so that `Set.ncard`
and `Matrix.blockRank` (`Module.finrank`) measure actual block sizes and ranks rather than
returning `0` on infinite sets or subspaces. -/
-- Finiteness restricts the public domain; `ncard` and `finrank` themselves do not require it.
@[nolint unusedArguments]
def SubmatrixRobust [Finite m] [Finite n] (M : Matrix m n K) (t : ℕ) : Prop :=
  ∀ (S : Set m) (T : Set n), S.ncard = T.ncard → S.ncard ≤ M.blockRank S T + t

/-- A larger deficiency is weaker. -/
theorem SubmatrixRobust.mono [Finite m] [Finite n] {M : Matrix m n K} {t t' : ℕ}
    (hM : M.SubmatrixRobust t) (ht : t ≤ t') : M.SubmatrixRobust t' :=
  fun S T h => (hM S T h).trans (Nat.add_le_add_left ht _)

/-- Every block of a robust matrix has rank at least its smaller side minus the deficiency. -/
theorem SubmatrixRobust.min_le [Finite m] [Finite n] {M : Matrix m n K} {t : ℕ}
    (hM : M.SubmatrixRobust t) (S : Set m) (T : Set n) :
    min S.ncard T.ncard ≤ M.blockRank S T + t := by
  obtain ⟨S', hS', hS'c⟩ := Set.exists_subset_card_eq (min_le_left S.ncard T.ncard)
  obtain ⟨T', hT', hT'c⟩ := Set.exists_subset_card_eq (min_le_right S.ncard T.ncard)
  exact (hS'c ▸ hM S' T' (hS'c.trans hT'c.symm)).trans
    (Nat.add_le_add_right (M.blockRank_mono hS' hT') t)

/-- `M` is *disjoint-block-robust* with deficiency `t`: every square block `S × T` of `M` on
disjoint index sets `S` and `T` with `k` rows and `k` columns has rank at least `k - t`. -/
@[nolint unusedArguments]
def DisjointBlockRobust [Finite ι] (M : Matrix ι ι K) (t : ℕ) : Prop :=
  ∀ (S T : Set ι), Disjoint S T → S.ncard = T.ncard → S.ncard ≤ M.blockRank S T + t

/-- A larger deficiency is weaker. -/
theorem DisjointBlockRobust.mono [Finite ι] {M : Matrix ι ι K} {t t' : ℕ}
    (hM : M.DisjointBlockRobust t) (ht : t ≤ t') : M.DisjointBlockRobust t' :=
  fun S T hST hcard => (hM S T hST hcard).trans (Nat.add_le_add_left ht _)

/-- Every disjoint block of a disjoint-block-robust matrix has rank at least its smaller side minus
the deficiency. -/
theorem DisjointBlockRobust.min_le [Finite ι] {M : Matrix ι ι K} {t : ℕ}
    (hM : M.DisjointBlockRobust t) {S T : Set ι} (hST : Disjoint S T) :
    min S.ncard T.ncard ≤ M.blockRank S T + t := by
  obtain ⟨S', hS', hS'c⟩ := Set.exists_subset_card_eq (min_le_left S.ncard T.ncard)
  obtain ⟨T', hT', hT'c⟩ := Set.exists_subset_card_eq (min_le_right S.ncard T.ncard)
  exact (hS'c ▸ hM S' T' (hST.mono hS' hT') (hS'c.trans hT'c.symm)).trans
    (Nat.add_le_add_right (M.blockRank_mono hS' hT') t)

/-- Every cut `U` of a disjoint-block-robust matrix has cut rank at least `min |U| |Uᶜ| - t`. -/
theorem DisjointBlockRobust.min_le_cutRank_add [Finite ι] {M : Matrix ι ι K} {t : ℕ}
    (hM : M.DisjointBlockRobust t) (U : Set ι) :
    min U.ncard Uᶜ.ncard ≤ M.cutRank U + t :=
  hM.min_le disjoint_compl_right

/-! ### Existence by counting -/

section Counting

open Finset

variable {k : ℕ}

/-- The column `j` of `R`, restricted to the rows `S`. -/
private def colVec (R : Matrix (Fin k) (Fin k) (ZMod 2)) (S : Set (Fin k)) (j : Fin k) :
    S → ZMod 2 :=
  fun i => R i j

/-- **Column bases.** The columns of a block contain a spanning set as large as the rank of the
block. -/
private theorem exists_spanning_columns (R : Matrix (Fin k) (Fin k) (ZMod 2))
    (S T : Finset (Fin k)) :
    ∃ T' ⊆ T, #T' = R.blockRank ↑S ↑T ∧
      ∀ j ∈ T, colVec R ↑S j ∈ Submodule.span (ZMod 2) (colVec R ↑S '' ↑T') := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ :=
    exists_linearIndependent' (ZMod 2) (colVec R ↑S ∘ (Subtype.val : T → Fin k))
  have := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  refine ⟨univ.image (Subtype.val ∘ a), image_subset_iff.mpr fun x _ => (a x).property, ?_,
    fun j hj => ?_⟩
  · rw [card_image_of_injective _ (Subtype.val_injective.comp ha), card_univ,
      ← finrank_span_eq_card hli, hspan, ← blockRank_transpose]
    rfl
  · rw [coe_image, coe_univ, Set.image_univ, ← Set.range_comp, ← Function.comp_assoc, hspan]
    exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

open Classical in
/-- Parameters `a : α` whose columns in `T`, restricted to the rows `S`, lie in the span of their
columns in `T'`. -/
private noncomputable def spannedFamily {α : Type*} [Fintype α]
    (mat : α → Matrix (Fin k) (Fin k) (ZMod 2)) (S T T' : Finset (Fin k)) : Finset α :=
  {a | ∀ j ∈ T, colVec (mat a) ↑S j ∈ Submodule.span (ZMod 2) (colVec (mat a) ↑S '' ↑T')}

open Classical in
/-- Coefficients expressing a column in terms of the columns in `T'`, chosen once and for all. -/
private noncomputable def spanCoeff (R : Matrix (Fin k) (Fin k) (ZMod 2)) (S T' : Finset (Fin k))
    (j : Fin k) : T' → ZMod 2 :=
  if h : colVec R ↑S j ∈ Submodule.span (ZMod 2) (colVec R ↑S '' ↑T') then
    Classical.choose ((Submodule.mem_span_image_finset_iff_exists_fun (ZMod 2)).mp h)
  else 0

private theorem spanCoeff_spec {R : Matrix (Fin k) (Fin k) (ZMod 2)} {S T' : Finset (Fin k)}
    {j : Fin k} (h : colVec R ↑S j ∈ Submodule.span (ZMod 2) (colVec R ↑S '' ↑T')) :
    ∑ l, spanCoeff R S T' j l • colVec R ↑S l = colVec R ↑S j := by
  simpa only [spanCoeff, h, ↓reduceDIte] using
    Classical.choose_spec ((Submodule.mem_span_image_finset_iff_exists_fun (ZMod 2)).mp h)

open Classical in
/-- **Shared counting union bound.** For any `2 ^ U`-element matrix family satisfying the
`spannedFamily` codimension bound on `P`-admissible blocks, `3 k < (t + 1) ^ 2` guarantees an
element with deficiency at most `t` on every `P`-admissible square block. -/
private theorem exists_blockRank_ge_of_spanned_bound {α : Type*} [Fintype α] {U t : ℕ}
    (hα : Fintype.card α = 2 ^ U) (mat : α → Matrix (Fin k) (Fin k) (ZMod 2))
    (P : Finset (Fin k) → Finset (Fin k) → Prop)
    (hspan : ∀ {S T T' : Finset (Fin k)}, P S T → T' ⊆ T → #T' + t < #S → #S = #T →
      #(spannedFamily mat S T T') * 2 ^ ((t + 1) ^ 2) ≤ 2 ^ U)
    (ht : 3 * k < (t + 1) ^ 2) :
    ∃ a : α, ∀ S T : Set (Fin k), P S.toFinset T.toFinset → S.ncard = T.ncard →
      S.ncard ≤ (mat a).blockRank S T + t := by
  classical
  let G := (univ : Finset (Finset (Fin k) × Finset (Fin k) × Finset (Fin k))).filter
    fun p => P p.1 p.2.1 ∧ p.2.2 ⊆ p.2.1 ∧ #p.2.2 + t < #p.1 ∧ #p.1 = #p.2.1
  have hlt : #(G.biUnion fun p => spannedFamily mat p.1 p.2.1 p.2.2) < Fintype.card α :=
    Nat.lt_of_mul_lt_mul_right (a := 2 ^ ((t + 1) ^ 2)) <|
      calc #(G.biUnion fun p => spannedFamily mat p.1 p.2.1 p.2.2) * 2 ^ ((t + 1) ^ 2)
          ≤ ∑ p ∈ G, #(spannedFamily mat p.1 p.2.1 p.2.2) * 2 ^ ((t + 1) ^ 2) :=
            (Nat.mul_le_mul_right _ card_biUnion_le).trans_eq (Finset.sum_mul ..)
        _ ≤ #G * 2 ^ U :=
            Finset.sum_le_card_nsmul G _ (2 ^ U) fun _ hp => match (mem_filter.mp hp).2 with
              | ⟨hP, hT'T, hlt, hST⟩ => hspan hP hT'T hlt hST
        _ ≤ 2 ^ (3 * k) * 2 ^ U := Nat.mul_le_mul_right _ <| (card_filter_le ..).trans_eq <| by
            simp [Fintype.card_prod, ← pow_add, show k + (k + k) = 3 * k by omega]
        _ < Fintype.card α * 2 ^ ((t + 1) ^ 2) := hα.symm ▸ mul_comm (2 ^ ((t + 1) ^ 2)) (2 ^ U) ▸
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (a := 2) (by omega) ht)
              (Nat.two_pow_pos U)
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun S T hP hST => not_lt.mp fun hcon => ha ?_⟩
  obtain ⟨T', hT', hcard, hsp⟩ := exists_spanning_columns (mat a) S.toFinset T.toFinset
  exact mem_biUnion.mpr ⟨(S.toFinset, T.toFinset, T'), mem_filter.mpr ⟨mem_univ _, hP, hT',
    by simpa only [Set.coe_toFinset, Set.ncard_eq_toFinset_card', hcard] using hcon,
    by simpa only [Set.ncard_eq_toFinset_card'] using hST⟩, mem_filter.mpr ⟨mem_univ _, hsp⟩⟩

private theorem three_mul_lt_sq_two_mul_sqrt (k : ℕ) :
    3 * k < (2 * Nat.sqrt k + 1 + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt' k
  nlinarith

/-- **Counting spanned families.** Let the entries of `mat u` on `S × T` be distinct coordinates
`u (e p)` of `u`. A parameter in `spannedFamily mat S T T'` is determined by the coefficients of
its columns in `T \ T'` and by its coordinates outside `e (S × (T \ T'))`. -/
private theorem card_spannedFamily_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {mat : (ι → ZMod 2) → Matrix (Fin k) (Fin k) (ZMod 2)} {S T T' : Finset (Fin k)}
    (hT'T : T' ⊆ T) (hlt : #T' + t < #S) (hST : #S = #T)
    (e : S × T → ι) (he : Function.Injective e)
    (hmat : ∀ u (p : S × T), mat u p.1 p.2 = u (e p)) :
    #(spannedFamily mat S T T') * 2 ^ ((t + 1) ^ 2) ≤ 2 ^ Fintype.card ι := by
  classical
  set D := T \ T'
  let e' : S × D → ι := fun p => e (p.1, ⟨p.2, (mem_sdiff.mp p.2.property).1⟩)
  let W : Finset ι := univ.image e'
  have hcardW : #W = #S * #D := (card_image_of_injective (f := e') univ fun _ _ h =>
    Prod.ext (Prod.mk.inj (he h)).1 (Subtype.ext (Subtype.mk.inj (Prod.mk.inj (he h)).2))).trans
    (by simp only [card_univ, Fintype.card_prod, Fintype.card_coe])
  have hcard : #(spannedFamily mat S T T') ≤ 2 ^ (#D * #T') * 2 ^ #Wᶜ := by
    refine (card_le_card_of_injOn (f := fun u : ι → ZMod 2 =>
        (fun j : D => spanCoeff (mat u) S T' j, fun q : ↥Wᶜ => u q))
      (fun _ _ => mem_univ _) fun u₁ h₁ u₂ h₂ h => funext fun q => ?_).trans_eq (by
      simp only [card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe,
        ← pow_mul, mul_comm #T'])
    obtain ⟨hc, hz⟩ := Prod.mk.inj h
    by_cases hq : q ∈ Wᶜ
    · exact congrFun hz ⟨q, hq⟩
    obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.mp (notMem_compl.mp hq)
    have hsp {u} (hu : u ∈ spannedFamily mat S T T') :
        u (e' (i, j)) = ∑ l : T', spanCoeff (mat u) S T' j l * mat u i l := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec,
        hmat u (i, ⟨j, (mem_sdiff.mp j.property).1⟩)] using
        (congrFun (spanCoeff_spec ((mem_filter.mp hu).2 j (mem_sdiff.mp j.property).1)) i).symm
    rw [hsp h₁, hsp h₂, congrFun hc j]
    exact Finset.sum_congr rfl fun l _ =>
      congrArg _ <| (hmat u₁ (i, ⟨l, hT'T l.property⟩)).trans <|
      (congrFun hz ⟨_, mem_compl.mpr fun hm => match mem_image.mp hm with
        | ⟨p, _, hp⟩ =>
          (mem_sdiff.mp p.2.property).2 (congrArg (fun x => x.2.val) (he hp) ▸ l.property)⟩).trans
        (hmat u₂ (i, ⟨l, hT'T l.property⟩)).symm
  have := card_sdiff_add_card_eq_card hT'T
  have := card_compl_add_card W
  refine (Nat.mul_le_mul_right _ hcard).trans <| by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- **Robust matrices exist, by counting.** If `3 k < (t + 1)²`, some `k × k` matrix over `𝔽₂` is
submatrix-robust with deficiency `t`. -/
theorem exists_submatrixRobust_of_lt {t : ℕ} (ht : 3 * k < (t + 1) ^ 2) :
    ∃ R : Matrix (Fin k) (Fin k) (ZMod 2), R.SubmatrixRobust t := by
  obtain ⟨u, hu⟩ := exists_blockRank_ge_of_spanned_bound (by rw [Fintype.card_fun, ZMod.card])
    (fun u : Fin k × Fin k → ZMod 2 => Matrix.of fun i j => u (i, j)) (fun _ _ => True)
    (fun _ hT'T hlt hST => card_spannedFamily_mul_le hT'T hlt hST (fun p => (p.1.val, p.2.val))
      (fun _ _ h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2))
      fun _ _ => rfl) ht
  exact ⟨_, fun S T => hu S T trivial⟩

/-- **Robust matrices exist.** For every `k`, some `k × k` matrix over `𝔽₂` has every square block
with `j` rows of rank at least `j - (2 ⌊√k⌋ + 1)`. -/
theorem exists_submatrixRobust (k : ℕ) :
    ∃ R : Matrix (Fin k) (Fin k) (ZMod 2), R.SubmatrixRobust (2 * Nat.sqrt k + 1) :=
  exists_submatrixRobust_of_lt (three_mul_lt_sq_two_mul_sqrt k)

/-- Strict upper-triangular index pairs `(i, j)` of `Fin n` with `i < j`. -/
abbrev UpperIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

/-- Strict upper-triangular `k × k` matrix determined by its entries `u` above the diagonal. -/
def toUpper {R : Type*} [Zero R] (u : UpperIdx k → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => if h : i < j then u ⟨(i, j), h⟩ else 0

/-- The symmetric hollow polar matrix `toUpper u + (toUpper u)ᵀ` associated to `u`. -/
def polarUpper {R : Type*} [AddZeroClass R] (u : UpperIdx k → R) : Matrix (Fin k) (Fin k) R :=
  toUpper u + (toUpper u)ᵀ

theorem polarUpper_eq {R : Type*} [AddZeroClass R] (u : UpperIdx k → R) :
    polarUpper u = toUpper u + (toUpper u)ᵀ :=
  rfl

private def ordPair {i j : Fin k} (hne : i ≠ j) : UpperIdx k :=
  ⟨(min i j, max i j), min_lt_max.mpr hne⟩

private theorem polarUpper_apply_of_ne (u : UpperIdx k → ZMod 2) {i j : Fin k}
    (hne : i ≠ j) : polarUpper u i j = u (ordPair hne) := by
  rcases hne.lt_or_gt with h | h <;>
    simp [polarUpper, toUpper, ordPair, Function.swap, h, lt_asymm h, h.le]

private theorem card_spannedUpper_mul_le {t : ℕ} {S T T' : Finset (Fin k)}
    (hST : Disjoint S T) (hT'T : T' ⊆ T) (hlt : #T' + t < #S) (hcard : #S = #T) :
    #(spannedFamily (polarUpper (k := k)) S T T') * 2 ^ ((t + 1) ^ 2) ≤
      2 ^ Fintype.card (UpperIdx k) := by
  have hne {i j} (hi : i ∈ S) (hj : j ∈ T) : i ≠ j := fun h => disjoint_left.mp hST hi (h ▸ hj)
  refine card_spannedFamily_mul_le hT'T hlt hcard (fun p => ordPair (hne p.1.property p.2.property))
    (fun p q h => ?_) fun u p => polarUpper_apply_of_ne u (hne p.1.property p.2.property)
  simp only [ordPair, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_min, Fin.val_max] at h
  have : p.1.val.val ≠ q.2.val.val := fun e => hne p.1.property q.2.property (Fin.ext e)
  exact Prod.ext (Subtype.ext (Fin.ext (by omega))) (Subtype.ext (Fin.ext (by omega)))

/-- **Disjoint-block-robust `polarUpper` witnesses, by counting.** If `3 k < (t + 1) ^ 2`, some
upper-triangular assignment `u : UpperIdx k → ZMod 2` has `(polarUpper u).DisjointBlockRobust t`. -/
theorem exists_polarUpper_disjointBlockRobust_of_lt {t : ℕ} (ht : 3 * k < (t + 1) ^ 2) :
    ∃ u : UpperIdx k → ZMod 2, (polarUpper u).DisjointBlockRobust t := by
  obtain ⟨u, hu⟩ := exists_blockRank_ge_of_spanned_bound (by rw [Fintype.card_fun, ZMod.card])
    polarUpper Disjoint (fun hST hT'T hlt hcard => card_spannedUpper_mul_le hST hT'T hlt hcard) ht
  exact ⟨u, fun S T hST =>
    hu S T (by rwa [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset])⟩

/-- **Polar matrices of upper-triangular forms are disjoint-block-robust, by counting.** If
`3 k < (t + 1) ^ 2`, some `k × k` matrix `Q` over `𝔽₂` has `(Q + Qᵀ).DisjointBlockRobust t`. -/
theorem exists_disjointBlockRobust_of_lt {t : ℕ} (ht : 3 * k < (t + 1) ^ 2) :
    ∃ Q : Matrix (Fin k) (Fin k) (ZMod 2), (Q + Qᵀ).DisjointBlockRobust t :=
  (exists_polarUpper_disjointBlockRobust_of_lt ht).elim fun u hu => ⟨toUpper u, hu⟩

/-- **Disjoint-block-robust `polarUpper` witnesses exist.** For every `k`, some
`u : UpperIdx k → ZMod 2` has `(polarUpper u).DisjointBlockRobust (2 ⌊√k⌋ + 1)`. -/
theorem exists_polarUpper_disjointBlockRobust (k : ℕ) :
    ∃ u : UpperIdx k → ZMod 2, (polarUpper u).DisjointBlockRobust (2 * Nat.sqrt k + 1) :=
  exists_polarUpper_disjointBlockRobust_of_lt (three_mul_lt_sq_two_mul_sqrt k)

/-- **Disjoint-block-robust polar matrices exist.** For every `k`, some `k × k` matrix `Q` over `𝔽₂`
has `(Q + Qᵀ).DisjointBlockRobust (2 ⌊√k⌋ + 1)`. -/
theorem exists_disjointBlockRobust (k : ℕ) :
    ∃ Q : Matrix (Fin k) (Fin k) (ZMod 2), (Q + Qᵀ).DisjointBlockRobust (2 * Nat.sqrt k + 1) :=
  (exists_polarUpper_disjointBlockRobust k).elim fun u hu => ⟨toUpper u, hu⟩

end Counting

/-! ### Cut ranks of bilinear forms -/

section Bilinear

open Set

/-- **The cut rank of a bilinear form.** Let `f` and `g` place the rows and the columns of `R`
injectively among the indices of a square matrix `M`, with disjoint ranges, and let `M` carry `R`
on that block and vanish elsewhere. Then at every set `U` of indices, the cut rank of the polar
matrix `M + Mᵀ` is at least the rank of the block of `R` with rows `f⁻¹ U` and columns `g⁻¹ Uᶜ`
plus the rank of the block with rows `f⁻¹ Uᶜ` and columns `g⁻¹ U`. -/
theorem add_blockRank_le_cutRank_add_transpose [Finite ι]
    {R : Matrix κ κ' K} {M : Matrix ι ι K} {f : κ → ι} {g : κ' → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : Disjoint (range f) (range g))
    (hMR : M.submatrix f g = R) (hM : ∀ i j, i ∉ range f ∨ j ∉ range g → M i j = 0)
    (U : Set ι) :
    R.blockRank (f ⁻¹' U) (g ⁻¹' Uᶜ) + R.blockRank (f ⁻¹' Uᶜ) (g ⁻¹' U) ≤
      (M + Mᵀ).cutRank U := by
  rw [← hMR, M.blockRank_submatrix hf hg, M.blockRank_submatrix hf hg,
    ← M.blockRank_transpose (f '' (f ⁻¹' Uᶜ))]
  simp_rw [image_preimage_eq_inter_range]
  refine (Nat.add_le_add ?_ ?_).trans <| (M + Mᵀ).add_blockRank_le_of_disjoint
    (S₁ := U ∩ range f) (S₂ := U ∩ range g) (T₁ := range g) (T₂ := range f)
    inter_subset_left inter_subset_left hfg.symm ?_ ?_
  · exact (blockRank_congr fun i hi j _ => by
      rw [Matrix.add_apply, transpose_apply, hM j i (.inr (hfg.notMem_of_mem_left hi.2)),
        add_zero]).trans_le (blockRank_mono_right _ _ inter_subset_left)
  · exact (blockRank_congr fun i hi j _ => by
      rw [Matrix.add_apply, transpose_apply, hM i j (.inl (hfg.notMem_of_mem_right hi.2)),
        zero_add]).trans_le (blockRank_mono_right _ _ inter_subset_left)
  · exact fun i hi j _ hj' => by
      rw [Matrix.add_apply, transpose_apply, hM i j (.inr hj'),
        hM j i (.inr (hfg.notMem_of_mem_left hi.2)), add_zero]
  · exact fun i hi j _ hj' => by
      rw [Matrix.add_apply, transpose_apply, hM i j (.inl (hfg.notMem_of_mem_right hi.2)),
        hM j i (.inl hj'), add_zero]

/-- Two injective maps with disjoint ranges pull back at most `|V|` elements of `V`. -/
theorem ncard_preimage_add_ncard_preimage_le [Finite ι] {f : κ → ι} {g : κ' → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : Disjoint (range f) (range g))
    (V : Set ι) : (f ⁻¹' V).ncard + (g ⁻¹' V).ncard ≤ V.ncard := by
  rw [← ncard_image_of_injective _ hf, ← ncard_image_of_injective _ hg,
    ← ncard_union_eq (hfg.mono (image_subset_range _ _) (image_subset_range _ _))]
  exact ncard_le_ncard (union_subset (image_preimage_subset _ _) (image_preimage_subset _ _))

/-- **Bisections of a robust bilinear form.** Let `M` carry a `k × k` matrix `R` that is
submatrix-robust with deficiency `t` on a block whose rows and columns are disjoint sets of
indices, and vanish elsewhere, with at most `2 k + 1` indices in all. Then every set `U` of `k`
indices has cut rank at least `k - (2 t + 1)` in the polar matrix `M + Mᵀ`. -/
theorem SubmatrixRobust.le_cutRank_add [Finite ι] {k t : ℕ}
    {R : Matrix (Fin k) (Fin k) K} (hR : R.SubmatrixRobust t) {M : Matrix ι ι K}
    {f g : Fin k → ι} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : Disjoint (range f) (range g)) (hMR : M.submatrix f g = R)
    (hM : ∀ i j, i ∉ range f ∨ j ∉ range g → M i j = 0) (hι : Nat.card ι ≤ 2 * k + 1)
    {U : Set ι} (hU : U.ncard = k) : k ≤ (M + Mᵀ).cutRank U + (2 * t + 1) := by
  have := add_blockRank_le_cutRank_add_transpose hf hg hfg hMR hM U
  have := hR.min_le (f ⁻¹' U) (g ⁻¹' Uᶜ)
  have := hR.min_le (f ⁻¹' Uᶜ) (g ⁻¹' U)
  have := (preimage_compl ▸ ncard_add_ncard_compl (f ⁻¹' U)).trans (Nat.card_fin k)
  have := (preimage_compl ▸ ncard_add_ncard_compl (g ⁻¹' U)).trans (Nat.card_fin k)
  have := ncard_add_ncard_compl U
  have := ncard_preimage_add_ncard_preimage_le hf hg hfg U
  have := ncard_preimage_add_ncard_preimage_le hf hg hfg Uᶜ
  omega

end Bilinear

end Matrix
