/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Total unimodularity, decidability, closure algebra, and Gaussian/Schur pivot

Zero-`Real` (`assert_not_exists Real`) and zero-`Complex` (`assert_not_exists Complex`) core
theory of totally unimodular integer matrices with computable `Decidable` instances:

* `IsTriSign`, `IsTotallyUnimodular`, and `IsOrderedTotallyUnimodular` with computable `Decidable`
  instances and equivalence with strictly monotone `Fin k ↪o` minors and Mathlib's
  `Matrix.IsTotallyUnimodular` (`isTotallyUnimodular_iff_ordered_and_mathlib`).
* Full closure algebra (transpose, submatrices, permutations, `{-1, 0, 1}` row/column scaling,
  zero/unit and duplicate row/column appends) and involutive `±1` Gaussian/Schur pivot invariance
  (`tuPivot`, `det_cons_tuPivot`, `isTotallyUnimodular_closure_and_pivot`).

## References

* [Schrijver1986], Chapter 19, Theorems 19.1–19.3.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Matrix.TotalUnimodularity

open scoped BigOperators

/-- Decidable predicate asserting that an integer lies in `{-1, 0, 1}`. -/
@[expose] def IsTriSign (z : ℤ) : Prop :=
  z = -1 ∨ z = 0 ∨ z = 1

/-- Computable `Decidable` instance for `IsTriSign`. -/
instance instDecidableIsTriSign (z : ℤ) : Decidable (IsTriSign z) :=
  inferInstanceAs (Decidable (z = -1 ∨ z = 0 ∨ z = 1))

/-- An integer matrix `A : Matrix (Fin m) (Fin n) ℤ` is totally unimodular if every square
submatrix on injective row and column selections has determinant in `{-1, 0, 1}`. -/
@[expose] def IsTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → Fin m) (c : Fin k → Fin n),
    Function.Injective r → Function.Injective c → IsTriSign (A.submatrix r c).det

/-- Ordered-minor formulation of total unimodularity over equicardinal `Finset` pairs. -/
@[expose] def IsOrderedTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det

/-- `IsTriSign z` holds iff `|z| ≤ 1`. -/
@[scoped grind =]
theorem isTriSign_iff_abs_le_one (z : ℤ) : IsTriSign z ↔ |z| ≤ 1 := by
  grind [IsTriSign, abs_le]

/-- Products of elements in `{-1, 0, 1}` remain in `{-1, 0, 1}`. -/
theorem isTriSign_mul {a b : ℤ} (ha : IsTriSign a) (hb : IsTriSign b) :
    IsTriSign (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

private theorem isTriSign_iff_range_signType (z : ℤ) :
    IsTriSign z ↔ z ∈ Set.range (SignType.cast : SignType → ℤ) :=
  ⟨fun h => by
      rcases h with rfl | rfl | rfl <;>
        first | exact ⟨.neg, rfl⟩ | exact ⟨.zero, rfl⟩ | exact ⟨.pos, rfl⟩,
   fun ⟨s, hs⟩ => by cases s <;> subst hs <;> decide⟩

private theorem isTriSign_prod_fin {k : ℕ} (f : Fin k → ℤ) (hf : ∀ a : Fin k, IsTriSign (f a)) :
    IsTriSign (∏ a : Fin k, f a) :=
  Finset.prod_induction f IsTriSign (fun _ _ => isTriSign_mul) (by decide) fun a _ => hf a

private theorem isTriSign_det_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e₁ e₂ : α ≃ β) (M : Matrix β β ℤ) :
    IsTriSign (M.submatrix e₁ e₂).det ↔ IsTriSign M.det := by
  rw [isTriSign_iff_abs_le_one, isTriSign_iff_abs_le_one, Matrix.abs_det_submatrix_equiv_equiv]

private theorem isTotallyUnimodular_iff_mathlib_priv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    IsTotallyUnimodular A ↔ _root_.Matrix.IsTotallyUnimodular A := by
  simp only [IsTotallyUnimodular, _root_.Matrix.IsTotallyUnimodular, isTriSign_iff_range_signType]

private theorem exists_equiv_orderEmbOfFin {k m n : ℕ} {f : Fin k → Fin m}
    (hf : Function.Injective f) (hcard : (Finset.univ.image f).card = n) :
    ∃ σ : Fin k ≃ Fin n, f = (Finset.univ.image f).orderEmbOfFin hcard ∘ σ :=
  let e := (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun _ => by simp)
  ⟨e.trans ((Finset.univ.image f).orderIsoOfFin hcard).toEquiv.symm, funext fun a =>
    (congrArg Subtype.val
      (((Finset.univ.image f).orderIsoOfFin hcard).toEquiv.apply_symm_apply (e a))).symm⟩

/-- Equivalence of `IsTotallyUnimodular A`, `IsOrderedTotallyUnimodular A`, strictly monotone
`Fin k ↪o` minors (`k ≤ min m n`), and Mathlib's `_root_.Matrix.IsTotallyUnimodular A`, together
with entrywise `{-1, 0, 1}`, empty-dimension, and zero-matrix properties. -/
theorem isTotallyUnimodular_iff_ordered_and_mathlib {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A ↔ IsOrderedTotallyUnimodular A) ∧
    (IsTotallyUnimodular A ↔
      ∀ (k : ℕ), k ≤ min m n → ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
        IsTriSign (A.submatrix r c).det) ∧
    (IsTotallyUnimodular A ↔ _root_.Matrix.IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A → ∀ i : Fin m, ∀ j : Fin n, IsTriSign (A i j)) ∧
    (m = 0 ∨ n = 0 → IsTotallyUnimodular A) ∧
    IsTotallyUnimodular (0 : Matrix (Fin m) (Fin n) ℤ) := by
  have h_ord_to_tu : IsOrderedTotallyUnimodular A → IsTotallyUnimodular A :=
    fun hord k r c hr hc => by
    have hIJ : (Finset.univ.image r).card = (Finset.univ.image c).card := by
      rw [Finset.card_image_of_injective _ hr, Finset.card_image_of_injective _ hc]
    obtain ⟨σ, hr_eq⟩ := exists_equiv_orderEmbOfFin hr rfl
    obtain ⟨τ, hc_eq⟩ := exists_equiv_orderEmbOfFin hc hIJ.symm
    rw [hr_eq, hc_eq, ← Matrix.submatrix_submatrix]
    exact (isTriSign_det_submatrix_equiv σ τ _).mpr (hord _ _ hIJ)
  have h_mono_to_ord (hmono : ∀ k ≤ min m n, ∀ (r : Fin k ↪o Fin m) (c : Fin k ↪o Fin n),
      IsTriSign (A.submatrix r c).det) : IsOrderedTotallyUnimodular A := fun I J hIJ =>
    hmono I.card (le_min (I.card_le_univ.trans_eq (Fintype.card_fin m))
      (hIJ.le.trans (J.card_le_univ.trans_eq (Fintype.card_fin n)))) _ _
  refine ⟨⟨fun h => h_mono_to_ord fun k _ r c => h k r c r.injective c.injective, h_ord_to_tu⟩,
    ⟨fun h k _ r c => h k r c r.injective c.injective, fun h => h_ord_to_tu (h_mono_to_ord h)⟩,
    isTotallyUnimodular_iff_mathlib_priv A, fun h i j => (isTriSign_iff_range_signType _).mpr
      (((isTotallyUnimodular_iff_mathlib_priv A).mp h).apply i j),
    by rintro (rfl | rfl) <;> exact (isTotallyUnimodular_iff_mathlib_priv A).mpr (by simp),
    fun k r c _ _ => by cases k <;> simp [IsTriSign, Matrix.det_zero]⟩

/-- Computable `Decidable` instance for `IsOrderedTotallyUnimodular A`. -/
instance instDecidableIsOrderedTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsOrderedTotallyUnimodular A) := by
  unfold IsOrderedTotallyUnimodular
  letI : ∀ (I : Finset (Fin m)) (J : Finset (Fin n)),
      Decidable (∀ (hIJ : I.card = J.card),
        IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det) :=
    fun I J =>
      if hIJ : I.card = J.card then
        decidable_of_iff
          (IsTriSign (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det)
          ⟨fun h _ => h, fun h => h hIJ⟩
      else
        isTrue fun h => absurd h hIJ
  infer_instance

/-- Computable `Decidable` instance for `IsTotallyUnimodular A` via ordered subset pairs. -/
instance instDecidableIsTotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsTotallyUnimodular A) :=
  decidable_of_iff (IsOrderedTotallyUnimodular A)
    (isTotallyUnimodular_iff_ordered_and_mathlib A).left.symm

/-- Appends a column `v : Fin m → ℤ` to `A : Matrix (Fin m) (Fin n) ℤ`. -/
@[expose] def appendColVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin m → ℤ) :
    Matrix (Fin m) (Fin (n + 1)) ℤ :=
  fun i j => if h : j.val < n then A i ⟨j.val, h⟩ else v i

/-- Appends a row `w : Fin n → ℤ` to `A : Matrix (Fin m) (Fin n) ℤ`. -/
@[expose] def appendRowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (w : Fin n → ℤ) :
    Matrix (Fin (m + 1)) (Fin n) ℤ :=
  fun i j => if h : i.val < m then A ⟨i.val, h⟩ j else w j

/-- Gaussian/Schur pivot of `A` on entry `(i₀, j₀)` (involutive whenever `A i₀ j₀ = ±1`). -/
@[expose] def tuPivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i₀ : Fin m) (j₀ : Fin n) :
    Matrix (Fin m) (Fin n) ℤ :=
  let p := A i₀ j₀
  fun i j =>
    if i = i₀ ∧ j = j₀ then p
    else if i = i₀ then p * A i₀ j
    else if j = j₀ then -p * A i j₀
    else A i j - p * A i j₀ * A i₀ j

@[local simp]
private theorem tuPivot_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i₀ : Fin m) (j₀ : Fin n) :
    tuPivot A i₀ j₀ i₀ j₀ = A i₀ j₀ := by
  simp only [tuPivot, and_self, ↓reduceIte]

@[local simp]
private theorem tuPivot_row_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {j : Fin n} (hj : j ≠ j₀) :
    tuPivot A i₀ j₀ i₀ j = A i₀ j₀ * A i₀ j := by
  simp only [tuPivot, hj, and_false, ↓reduceIte]

@[local simp]
private theorem tuPivot_col_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {i : Fin m} (hi : i ≠ i₀) :
    tuPivot A i₀ j₀ i j₀ = -A i₀ j₀ * A i j₀ := by
  simp only [tuPivot, hi, false_and, ↓reduceIte]

@[local simp]
private theorem tuPivot_ne_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) {i : Fin m} {j : Fin n} (hi : i ≠ i₀) (hj : j ≠ j₀) :
    tuPivot A i₀ j₀ i j = A i j - A i₀ j₀ * A i j₀ * A i₀ j := by
  simp only [tuPivot, hi, hj, false_and, ↓reduceIte]

private def pivotEquiv (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) .inr
  left_inv
    | .inl () => rfl
    | .inr _ => rfl
  right_inv := Fin.cases rfl fun _ => rfl

private theorem swap_zero_cons {α : Type*} {k : ℕ} (f : Fin (k + 1) → α)
    (hf : Function.Injective f) (a : Fin (k + 1)) {x₀ : α} (ha : f a = x₀) :
    f ∘ Equiv.swap 0 a = Fin.cons x₀ (fun t => f (Equiv.swap 0 a t.succ)) ∧
      ∀ t : Fin k, f (Equiv.swap 0 a t.succ) ≠ x₀ := by
  have hcons : f ∘ Equiv.swap 0 a = Fin.cons x₀ (fun t => f (Equiv.swap 0 a t.succ)) :=
    funext (Fin.cases (by simp [ha]) fun _ => rfl)
  exact ⟨hcons, fun t ht => Fin.succ_ne_zero t <|
    (hf.comp (Equiv.swap 0 a).injective)
      (by simpa only [hcons, Fin.cons_succ, Fin.cons_zero] using ht)⟩

private theorem tuPivot_involutive {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1) :
    tuPivot (tuPivot A i₀ j₀) i₀ j₀ = A := by
  ext i j
  by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;>
    rcases hp with h | h <;> simp [tuPivot, hi, hj, h]

/-- Schur-complement determinant factorization relating a bordered minor of `A` around a `±1`
pivot `(i₀, j₀)` to the corresponding unbordered minor of `tuPivot A i₀ j₀`. -/
theorem det_cons_tuPivot {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1)
    (r' : Fin k → Fin m) (c' : Fin k → Fin n)
    (hr' : ∀ a, r' a ≠ i₀) (hc' : ∀ b, c' b ≠ j₀) :
    (A.submatrix (Fin.cons i₀ r') (Fin.cons j₀ c')).det =
      A i₀ j₀ * ((tuPivot A i₀ j₀).submatrix r' c').det := by
  have hM : Matrix.fromBlocks 1 0 (Matrix.of fun a _ => -A i₀ j₀ * A (r' a) j₀) 1 *
      (A.submatrix (Fin.cons i₀ r') (Fin.cons j₀ c')).submatrix (pivotEquiv k) (pivotEquiv k) =
      Matrix.fromBlocks (Matrix.of fun _ _ => A i₀ j₀) (Matrix.of fun _ b => A i₀ (c' b)) 0
        ((tuPivot A i₀ j₀).submatrix r' c') := by
    ext (⟨⟩ | a) (⟨⟩ | b) <;> rcases hp with h | h <;>
      simp [pivotEquiv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hr', hc', h] <;>
      omega
  simpa only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, Matrix.det_unique, Matrix.det_submatrix_equiv_self, Matrix.of_apply,
    Matrix.one_apply_eq, one_mul] using congrArg Matrix.det hM

private theorem tuPivot_row_only_minor {m n k' : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1) (hTU : IsTotallyUnimodular A)
    {r : Fin (k' + 1) → Fin m} {c : Fin (k' + 1) → Fin n}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (a : Fin (k' + 1)) (ha : r a = i₀) (hcj : ∀ b, c b ≠ j₀) :
    IsTriSign ((tuPivot A i₀ j₀).submatrix r c).det := by
  let σ := Equiv.swap (0 : Fin (k' + 1)) a
  obtain ⟨hr0, hr'_ne⟩ := swap_zero_cons r hr a ha
  rw [← isTriSign_det_submatrix_equiv σ (.refl _) ((tuPivot A i₀ j₀).submatrix r c),
    Matrix.submatrix_submatrix, hr0]
  have hBM : ((tuPivot A i₀ j₀).submatrix (Fin.cons i₀ fun t => r (σ t.succ))
      (c ∘ Equiv.refl _)).submatrix (pivotEquiv k') (pivotEquiv k') =
      Matrix.fromBlocks (Matrix.of fun _ _ => A i₀ j₀) 0
        (Matrix.of fun x _ => -A i₀ j₀ * A (r (σ x.succ)) j₀) 1 *
      (A.submatrix (Fin.cons i₀ fun t => r (σ t.succ)) c).submatrix
        (pivotEquiv k') (pivotEquiv k') := by
    ext (⟨⟩ | x) y <;> rcases hp with h | h <;>
      simp [σ, pivotEquiv, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        hr'_ne, hcj, h] <;> omega
  have hdet := congrArg Matrix.det hBM
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_unique,
    Matrix.det_submatrix_equiv_self, Matrix.of_apply, mul_one] at hdet
  exact hdet ▸ isTriSign_mul (by grind) (hTU (k' + 1) _ c (hr0 ▸ hr.comp σ.injective) hc)

private theorem isTotallyUnimodular_tuPivot_of_tu {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (i₀ : Fin m) (j₀ : Fin n) (hp : A i₀ j₀ = 1 ∨ A i₀ j₀ = -1) (hTU : IsTotallyUnimodular A) :
    IsTotallyUnimodular (tuPivot A i₀ j₀)
  | 0, _, _, _, _ => by simp [IsTriSign]
  | k' + 1, r, c, hr, hc => by
    let B := tuPivot A i₀ j₀
    by_cases hri : ∃ a, r a = i₀ <;> by_cases hcj : ∃ b, c b = j₀
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro hri hcj
      obtain ⟨hr0, hr'_ne⟩ := swap_zero_cons r hr a ha
      obtain ⟨hc0, hc'_ne⟩ := swap_zero_cons c hc b hb
      rw [← isTriSign_det_submatrix_equiv (Equiv.swap 0 a) (Equiv.swap 0 b) (B.submatrix r c),
        Matrix.submatrix_submatrix, hr0, hc0,
        det_cons_tuPivot B i₀ j₀ (by simpa [B] using hp) _ _ hr'_ne hc'_ne,
        show B i₀ j₀ = A i₀ j₀ from tuPivot_self A i₀ j₀,
        show tuPivot B i₀ j₀ = A from tuPivot_involutive A i₀ j₀ hp]
      exact isTriSign_mul (by grind) (hTU k' _ _
        ((hr.comp (Equiv.swap 0 a).injective).comp Fin.strictMono_succ.injective)
        ((hc.comp (Equiv.swap 0 b).injective).comp Fin.strictMono_succ.injective))
    · obtain ⟨a, ha⟩ := hri
      exact tuPivot_row_only_minor A i₀ j₀ hp hTU hr hc a ha (not_exists.mp hcj)
    · obtain ⟨b, hb⟩ := hcj
      have hri' := not_exists.mp hri
      have hsub_tr : B.transpose.submatrix c r = Matrix.of fun x y =>
          (if c x = j₀ then (-1 : ℤ) else 1) * (tuPivot A.transpose j₀ i₀).submatrix c r x y :=
        Matrix.ext fun x y => by
          by_cases hj : c x = j₀ <;> simp [B, hri' y, hj, mul_right_comm]
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, hsub_tr, Matrix.det_mul_column]
      exact isTriSign_mul (isTriSign_prod_fin _ fun x => by split_ifs <;> decide)
        (tuPivot_row_only_minor A.transpose j₀ i₀ hp
          ((isTotallyUnimodular_iff_mathlib_priv _).mpr
            ((isTotallyUnimodular_iff_mathlib_priv A).mp hTU).transpose) hc hr b hb hri')
    · have hbig := hTU (k' + 2) (Fin.cons i₀ r) (Fin.cons j₀ c)
        (Fin.cons_injective_of_injective (by simpa [Set.mem_range] using hri) hr)
        (Fin.cons_injective_of_injective (by simpa [Set.mem_range] using hcj) hc)
      rw [det_cons_tuPivot A i₀ j₀ hp r c (not_exists.mp hri) (not_exists.mp hcj)] at hbig
      grind

private theorem appendRowVec_tu {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hTU : IsTotallyUnimodular A) (w : Fin n → ℤ)
    (hw : (∀ j, w j = 0) ∨ ∃ j₀ : Fin n, (w j₀ = 1 ∨ w j₀ = -1) ∧ ∀ j ≠ j₀, w j = 0) :
    IsTotallyUnimodular (appendRowVec A w) := by
  have hFB : _root_.Matrix.IsTotallyUnimodular (Matrix.fromRows A fun (_ : Fin 1) j => w j) :=
    ((isTotallyUnimodular_iff_mathlib_priv A).mp hTU).fromRows_unitlike fun ⟨j_def⟩ _ =>
      hw.elim (fun hz => ⟨j_def, 0, funext fun j => by simp [hz j]⟩) fun ⟨j₀, hj₀, hrest⟩ =>
        let ⟨s, hs⟩ := (isTriSign_iff_range_signType _).mp (by grind : IsTriSign (w j₀))
        ⟨j₀, s, funext fun j => by by_cases hj : j = j₀ <;> simp [hj, hs, hrest]⟩
  have heq : appendRowVec A w = (Matrix.fromRows A fun (_ : Fin 1) j => w j).submatrix
      (fun i => if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr 0) id :=
    Matrix.ext fun i j => by
      simp only [appendRowVec, Matrix.submatrix_apply, id_eq]
      split_ifs <;> rfl
  exact heq ▸ (isTotallyUnimodular_iff_mathlib_priv _).mpr (hFB.submatrix _ id)

/-- Complete closure algebra and involutive `±1` pivot invariance (`iff`) of
`IsTotallyUnimodular`: transpose, arbitrary submatrices, row/column permutations, `{-1, 0, 1}`
row/column scaling, appending zero or `±e_k` unit columns/rows, duplicating any column/row, and
Gaussian/Schur pivoting (`tuPivot`). -/
theorem isTotallyUnimodular_closure_and_pivot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (IsTotallyUnimodular A.transpose ↔ IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A →
      ∀ {p q : ℕ} (r : Fin p → Fin m) (c : Fin q → Fin n),
        IsTotallyUnimodular (A.submatrix r c)) ∧
    (∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      IsTotallyUnimodular (A.submatrix σ τ) ↔ IsTotallyUnimodular A) ∧
    (IsTotallyUnimodular A →
      ∀ (sr : Fin m → ℤ) (sc : Fin n → ℤ),
        (∀ i, IsTriSign (sr i)) → (∀ j, IsTriSign (sc j)) →
        IsTotallyUnimodular (fun i j => sr i * A i j * sc j)) ∧
    (IsTotallyUnimodular A →
      ∀ v : Fin m → ℤ,
        ((∀ i, v i = 0) ∨ ∃ i₀ : Fin m, (v i₀ = 1 ∨ v i₀ = -1) ∧ ∀ i ≠ i₀, v i = 0) →
        IsTotallyUnimodular (appendColVec A v)) ∧
    (IsTotallyUnimodular A →
      ∀ w : Fin n → ℤ,
        ((∀ j, w j = 0) ∨ ∃ j₀ : Fin n, (w j₀ = 1 ∨ w j₀ = -1) ∧ ∀ j ≠ j₀, w j = 0) →
        IsTotallyUnimodular (appendRowVec A w)) ∧
    (IsTotallyUnimodular A →
      (∀ j₀ : Fin n, IsTotallyUnimodular (appendColVec A (fun i => A i j₀))) ∧
      (∀ i₀ : Fin m, IsTotallyUnimodular (appendRowVec A (fun j => A i₀ j)))) ∧
    (∀ (i₀ : Fin m) (j₀ : Fin n), A i₀ j₀ = 1 ∨ A i₀ j₀ = -1 →
      tuPivot (tuPivot A i₀ j₀) i₀ j₀ = A ∧
      (IsTotallyUnimodular (tuPivot A i₀ j₀) ↔ IsTotallyUnimodular A)) := by
  have htr {p q} (B : Matrix (Fin p) (Fin q) ℤ) :
      IsTotallyUnimodular B.transpose ↔ IsTotallyUnimodular B := by
    simp only [isTotallyUnimodular_iff_mathlib_priv,
      _root_.Matrix.transpose_isTotallyUnimodular_iff]
  have hsub {p q p' q'} {B : Matrix (Fin p) (Fin q) ℤ} (hB : IsTotallyUnimodular B)
      (r : Fin p' → Fin p) (c : Fin q' → Fin q) : IsTotallyUnimodular (B.submatrix r c) :=
    (isTotallyUnimodular_iff_mathlib_priv _).mpr
      (((isTotallyUnimodular_iff_mathlib_priv B).mp hB).submatrix r c)
  have hcol_tr (v : Fin m → ℤ) : appendColVec A v = (appendRowVec A.transpose v).transpose :=
    Matrix.ext fun i j => by simp [appendColVec, appendRowVec]
  have hdup_row {p q} {B : Matrix (Fin p) (Fin q) ℤ} (hB : IsTotallyUnimodular B) (i₀ : Fin p) :
      IsTotallyUnimodular (appendRowVec B (fun j => B i₀ j)) :=
    (Matrix.ext fun i j => by
      simp only [appendRowVec, Matrix.submatrix_apply, id_eq]
      split_ifs <;> rfl : appendRowVec B (fun j => B i₀ j) =
        B.submatrix (fun i => if h : i.val < p then ⟨i.val, h⟩ else i₀) id) ▸ hsub hB _ id
  refine ⟨htr A, fun hA => hsub hA, fun σ τ => by
      simp only [isTotallyUnimodular_iff_mathlib_priv]
      exact _root_.Matrix.reindex_isTotallyUnimodular A σ.symm τ.symm,
    fun hA sr sc hsr hsc k r c hr hc => ?_,
    fun hA v hv => hcol_tr v ▸ (htr _).mpr (appendRowVec_tu ((htr A).mpr hA) v hv),
    appendRowVec_tu,
    fun hA => ⟨fun j₀ => hcol_tr _ ▸ (htr _).mpr (hdup_row ((htr A).mpr hA) j₀), hdup_row hA⟩,
    fun i₀ j₀ hp => ?_⟩
  · rw [show Matrix.submatrix (fun i j => sr i * A i j * sc j) r c = Matrix.of fun a b =>
        sr (r a) * (Matrix.of fun a b => sc (c b) * (A.submatrix r c) a b) a b from
      Matrix.ext fun a b => (mul_assoc _ _ _).trans (congrArg _ (mul_comm _ _)),
      Matrix.det_mul_column, Matrix.det_mul_row]
    exact isTriSign_mul (isTriSign_prod_fin _ fun a => hsr (r a))
      (isTriSign_mul (isTriSign_prod_fin _ fun b => hsc (c b)) (hA k r c hr hc))
  · have hinv := tuPivot_involutive A i₀ j₀ hp
    exact ⟨hinv, ⟨fun hB => hinv ▸ isTotallyUnimodular_tuPivot_of_tu (tuPivot A i₀ j₀) i₀ j₀
      (by simpa [tuPivot_self] using hp) hB, isTotallyUnimodular_tuPivot_of_tu A i₀ j₀ hp⟩⟩

end Cslib.Matrix.TotalUnimodularity
