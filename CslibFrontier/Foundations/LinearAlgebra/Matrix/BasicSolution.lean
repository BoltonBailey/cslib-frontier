/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/LinearAlgebra/Matrix/Farkas.lean`)

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegativeForm
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Basic solutions and small integer solutions of linear systems

A nonnegative solution of `A *ᵥ x = b` over a linearly ordered field can be moved along kernel
directions until no nonzero kernel vector of `A` is supported inside its support: it becomes a
*basic* solution. For an integer matrix this pins the solution down as the unique solution of the
Gram system of its support columns, so Cramer's rule writes it as `p / d` with integers `p` and
`d` that are determinants of integer matrices; Mathlib's `Matrix.det_le` bounds them. The usual
reduction of `A *ᵥ x ≤ b` to equality form with nonnegative variables, and of a Farkas certificate
(`Matrix.not_exists_mulVec_le_iff`) to a nonnegative solution of `[Aᵀ; bᵀ] y = (0, -1)`, give
bounds of the same form for inequality systems and for certificates of infeasibility. These are
the size bounds behind the membership of rational linear-programming feasibility in `NP ∩ coNP`
(`Cslib.Complexity.LPFeasibility.mem_NP`, `Cslib.Complexity.LPFeasibility.mem_coNP`).

`Matrix.det_le` is the bound `|det M| ≤ (card n)! * c ^ card n` from the Leibniz expansion rather
than Hadamard's inequality. It is weaker by a factor of at most `(card n)!`, still polynomial in
bit length, which is all the complexity bounds need.

## Main results

* `Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero`: existence of basic solutions.
* `Matrix.card_support_le_of_forall_mulVec_eq_zero`: a basic solution has at most `card m`
  nonzero entries.
* `Matrix.exists_int_nonneg_mulVec_eq`: an integer system `A *ᵥ x = b` with a nonnegative
  solution has one of the form `p / d` with `0 ≤ p`, `0 < d` and
  `p j, d ≤ (card n)! * (card m * B ^ 2 + 1) ^ card n`, `B` bounding the entries.
* `Matrix.exists_int_nonneg_mulVec_eq_card_support_le`: such a solution `p / d` with at most
  `card m` nonzero entries and `p j, d ≤ (card m)! * (card m * B ^ 2 + 1) ^ card m`, independent of
  the number of columns.
* `Matrix.exists_int_mulVec_le`: for `A *ᵥ x ≤ b`, a solution `p / d` with `|p j|` and `0 < d`
  at most `(2 * card n + card m)! * (card m * (B + 1) ^ 2 + 1) ^ (2 * card n + card m)`.
* `Matrix.exists_int_farkas_certificate`: an infeasible integer system `A *ᵥ x ≤ b` has an integer
  Farkas certificate `y ≥ 0`, `y ᵥ* A = 0`, `y ⬝ᵥ b < 0` with
  `y i ≤ (card m)! * ((card n + 1) * (B + 1) ^ 2 + 1) ^ card m`.

## References

* [Schrijver1986], Sections 3.2 and 10.1
-/

public section

open Finset
open scoped Nat

namespace Matrix

open Cslib.ForMathlib.Matrix (nonnegForm_solution abs_nonnegForm_le nonnegForm_map
  nonnegForm_mulVec)

variable {m n K : Type*} [Fintype m] [Fintype n]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype m] in
/-- **Basic solutions.** A nonnegative solution of `A *ᵥ x = b` can be replaced by one whose
support lies in that of `x` and carries no nonzero kernel vector of `A`, so the columns of `A` on
its support are linearly independent. -/
theorem exists_nonneg_mulVec_eq_forall_mulVec_eq_zero {A : Matrix m n K} {b : m → K} {x : n → K}
    (hx : 0 ≤ x) (hAx : A *ᵥ x = b) :
    ∃ y, 0 ≤ y ∧ A *ᵥ y = b ∧ (∀ j, x j = 0 → y j = 0) ∧
      ∀ w : n → K, (∀ j, y j = 0 → w j = 0) → A *ᵥ w = 0 → w = 0 := by
  classical
  by_cases hmin : ∀ w : n → K, (∀ j, x j = 0 → w j = 0) → A *ᵥ w = 0 → w = 0
  · exact ⟨x, hx, hAx, fun _ h => h, hmin⟩
  push Not at hmin
  obtain ⟨w₀, hw₀s, hw₀A, hw₀⟩ := hmin
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hw₀
  obtain ⟨w, hws, hwA, hwj₀⟩ : ∃ w : n → K, (∀ j, x j = 0 → w j = 0) ∧ A *ᵥ w = 0 ∧ 0 < w j₀ := by
    rcases lt_or_gt_of_ne hj₀ with h | h
    · exact ⟨-w₀, fun j hj => neg_eq_zero.2 (hw₀s j hj), by simp [mulVec_neg, hw₀A], neg_pos.2 h⟩
    · exact ⟨w₀, hw₀s, hw₀A, h⟩
  obtain ⟨j₁, hj₁s, hj₁⟩ := Finset.exists_min_image ({j | 0 < w j} : Finset n)
    (fun j => x j / w j) ⟨j₀, by simp [hwj₀]⟩
  have hwj₁ : 0 < w j₁ := by simpa using hj₁s
  set x' := x - (x j₁ / w j₁) • w
  have hx' : 0 ≤ x' := fun j => by
    simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonneg]
    rcases le_or_gt (w j) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hx j₁) hwj₁.le) h).trans (hx j)
    · exact (le_div_iff₀ h).1 (hj₁ j (by simp [h]))
  have hsub (j) (hj : x j = 0) : x' j = 0 := by simp [x', hj, hws j hj]
  have hlt : #{j | x' j ≠ 0} < #{j | x j ≠ 0} := Finset.card_lt_card
    ⟨fun j => by simpa using mt (hsub j), fun h => by
      have hx'j₁ : x' j₁ = 0 := by simp [x', div_mul_cancel₀ _ hwj₁.ne']
      have hxj₁ : x j₁ ≠ 0 := fun h0 => hwj₁.ne' (hws j₁ h0)
      simpa [hx'j₁] using h (show j₁ ∈ ({j | x j ≠ 0} : Finset n) by simp [hxj₁])⟩
  obtain ⟨y, hy, hAy, hxy, hymin⟩ := exists_nonneg_mulVec_eq_forall_mulVec_eq_zero (A := A) (b := b)
    hx' (by simp [x', mulVec_sub, mulVec_smul, hwA, hAx])
  exact ⟨y, hy, hAy, fun j hj => hxy j (hsub j hj), hymin⟩
termination_by #{j | x j ≠ 0}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Basic solutions are sparse.** If no nonzero kernel vector of `A` is supported inside the
support of `y`, the columns of `A` on that support are linearly independent, so the support has at
most `card m` elements. -/
theorem card_support_le_of_forall_mulVec_eq_zero [DecidableEq K] {A : Matrix m n K} {y : n → K}
    (hy : ∀ w : n → K, (∀ j, y j = 0 → w j = 0) → A *ᵥ w = 0 → w = 0) :
    #{j | y j ≠ 0} ≤ Fintype.card m := by
  classical
  have hinj : Function.Injective
      (A.mulVecLin ∘ₗ Function.ExtendByZero.linearMap K K (Subtype.val : {j // y j ≠ 0} → n)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 := hy (Function.extend Subtype.val v 0)
      (fun j hj => Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => i.property (hi ▸ hj)) hv
    funext i
    simpa [Subtype.val_injective.extend_apply] using congrFun h0 i
  simpa [Fintype.card_subtype] using LinearMap.finrank_le_finrank_of_injective hinj

/-- A sum of `card m` products of entries bounded by `B` is bounded by `card m * B ^ 2`. -/
private theorem abs_sum_mul_le {u v : m → ℤ} {B : ℕ} (hu : ∀ i, |u i| ≤ B) (hv : ∀ i, |v i| ≤ B) :
    |∑ i, u i * v i| ≤ (Fintype.card m * B ^ 2 : ℕ) := by
  calc |∑ i, u i * v i| ≤ ∑ i, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : m, ((B : ℤ) * B) := Finset.sum_le_sum fun i _ =>
        (abs_mul _ _).trans_le (mul_le_mul (hu i) (hv i) (abs_nonneg _) (Nat.cast_nonneg _))
    _ = (Fintype.card m * B ^ 2 : ℕ) := by simp [sq]

/-- **The Gram system of a basic solution.** If `A *ᵥ y = b` and no nonzero kernel vector of `A`
is supported inside the support of `y`, then `y` is the unique solution of a square integer
system `G *ᵥ y = c`: the Gram system `Aᵀ A` restricted to the support of `y`, padded by the
identity outside it. Its entries are at most `card m * B ^ 2 + 1` when those of `A` and `b` are
at most `B`. -/
private theorem exists_gram_system [DecidableEq n] {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B) {y : n → K}
    (hAy : A.map (Int.cast : ℤ → K) *ᵥ y = fun i => (b i : K))
    (hymin : ∀ w : n → K, (∀ j, y j = 0 → w j = 0) → A.map (Int.cast : ℤ → K) *ᵥ w = 0 → w = 0) :
    ∃ (G : Matrix n n ℤ) (c : n → ℤ), G.map (Int.cast : ℤ → K) *ᵥ y = (fun j => (c j : K)) ∧
      G.det ≠ 0 ∧ (∀ j, |c j| ≤ (Fintype.card m * B ^ 2 + 1 : ℕ)) ∧
      ∀ j k, |G j k| ≤ (Fintype.card m * B ^ 2 + 1 : ℕ) := by
  classical
  set AK : Matrix m n K := A.map (Int.cast : ℤ → K)
  let G : Matrix n n ℤ := of fun j k =>
    if y j ≠ 0 ∧ y k ≠ 0 then ∑ i, A i j * A i k else if j = k then 1 else 0
  let c : n → ℤ := fun j => if y j ≠ 0 then ∑ i, A i j * b i else 0
  set GK : Matrix n n K := G.map (Int.cast : ℤ → K)
  have hGK_apply (j k : n) : GK j k =
      if y j ≠ 0 ∧ y k ≠ 0 then ((AKᵀ * AK) j k) else if j = k then 1 else 0 := by
    simp only [GK, AK, G, map_apply, of_apply]
    split_ifs <;> push_cast <;> rfl
  -- Off the support `G` acts as the identity; on it, as `Aᵀ A` on vectors supported there.
  have hG0 (v : n → K) (j : n) (hj : y j = 0) : (GK *ᵥ v) j = v j := by
    simp [mulVec, dotProduct, hGK_apply, hj]
  have hG1 (v : n → K) (hv : ∀ k, y k = 0 → v k = 0) (j : n) (hj : y j ≠ 0) :
      (GK *ᵥ v) j = ((AKᵀ * AK) *ᵥ v) j :=
    Finset.sum_congr rfl fun k _ => by
      by_cases hk : y k = 0
      · simp [hv k hk]
      · simp [hGK_apply, hj, hk]
  have hGy : GK *ᵥ y = fun j => (c j : K) := funext fun j => by
    by_cases hj : y j = 0
    · simp [hG0 y j hj, c, hj]
    · rw [hG1 y (fun _ h => h) j hj, ← mulVec_mulVec, hAy]
      simp [c, hj, mulVec, dotProduct, AK]
  -- `G` is nonsingular: a kernel vector `v` is supported in that of `y` and `‖A v‖² = 0`.
  have hdet : G.det ≠ 0 := fun h => by
    obtain ⟨v, hv, hGv⟩ := exists_mulVec_eq_zero_iff (M := GK) |>.2
      (((Int.castRingHom K).map_det G).symm.trans (by rw [h, map_zero]))
    have hv0 (k) (hk : y k = 0) : v k = 0 := by simpa [hG0 v k hk] using congrFun hGv k
    refine hv (hymin v hv0 (dotProduct_self_eq_zero.1 ?_))
    rw [dotProduct_mulVec, ← mulVec_transpose]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : y j = 0
    · simp [hv0 j hj]
    · have hv1 : (AKᵀ *ᵥ (AK *ᵥ v)) j = 0 := by
        simpa [mulVec_mulVec, hG1 v hv0 j hj] using congrFun hGv j
      simp [hv1]
  refine ⟨G, c, hGy, hdet, fun j => ?_, fun j k => ?_⟩
  · dsimp only [c]
    split_ifs
    · exact (abs_sum_mul_le (fun k => hA k j) hb).trans (Nat.cast_le.2 (Nat.le_succ _))
    · exact abs_zero.trans_le (Nat.cast_nonneg _)
  · dsimp only [G, of_apply]
    split_ifs
    · exact (abs_sum_mul_le (fun i => hA i j) (fun i => hA i k)).trans
        (Nat.cast_le.2 (Nat.le_succ _))
    · exact abs_one.trans_le (Nat.cast_le.2 (Nat.le_add_left 1 _))
    · exact abs_zero.trans_le (Nat.cast_nonneg _)

/-- **Small basic solutions.** If an integer system `A *ᵥ x = b` with entries of absolute value at
most `B` has a nonnegative solution over some linearly ordered field, then it has a nonnegative
rational solution `p / d` with `p` and `d` integers bounded by
`(card n)! * (card m * B ^ 2 + 1) ^ card n`. -/
theorem exists_int_nonneg_mulVec_eq {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    {x : n → K} (hx : 0 ≤ x) (hAx : A.map (Int.cast : ℤ → K) *ᵥ x = fun i => (b i : K)) :
    ∃ (d : ℤ) (p : n → ℤ), 0 < d ∧ 0 ≤ p ∧ A *ᵥ p = d • b ∧
      d ≤ ((Fintype.card n)! * (Fintype.card m * B ^ 2 + 1) ^ Fintype.card n : ℕ) ∧
      ∀ j, p j ≤ ((Fintype.card n)! * (Fintype.card m * B ^ 2 + 1) ^ Fintype.card n : ℕ) := by
  classical
  set N : ℕ := (Fintype.card n)! * (Fintype.card m * B ^ 2 + 1) ^ Fintype.card n
  -- Pass to a basic solution `y`, the unique solution of a square integer system `G y = c`;
  -- Cramer's rule writes `det G • y` as the integer vector `cramer G c`.
  obtain ⟨y, hy, hAy, -, hymin⟩ := exists_nonneg_mulVec_eq_forall_mulVec_eq_zero hx hAx
  obtain ⟨G, c, hGy, hd0, hbc⟩ := exists_gram_system hA hb hAy hymin
  obtain ⟨hc, hG⟩ := hbc
  have hpbound : ∀ j, |cramer G c j| ≤ N := abs_cramer_le hG hc
  -- Normalize the sign: `d = |det G|` and `p = ±cramer G c` still satisfy `p = d • y` in `K`.
  let d : ℤ := |G.det|
  let p : n → ℤ := if 0 < G.det then cramer G c else -cramer G c
  have hd : 0 < d := abs_pos.2 hd0
  have hpy : (fun j => (p j : K)) = (d : K) • y := by
    have hp : (fun j => (cramer G c j : K)) = (G.det : K) • y :=
      map_cramer_eq_det_smul (Int.castRingHom K) hGy
    rcases lt_or_gt_of_ne hd0 with h | h
    · funext j
      have hj := congrFun hp j
      simp [p, d, not_lt.2 h.le, abs_of_neg h, hj]
    · simpa only [p, d, ite_eq_left h, abs_of_pos h] using hp
  refine ⟨d, p, hd, fun j => ?_, funext fun i => Int.cast_injective (α := K) ?_,
    by simpa [N, d, nsmul_eq_mul] using det_le (abv := AbsoluteValue.abs) hG,
    fun j => (le_abs_self _).trans ?_⟩
  · exact_mod_cast (show (0 : K) ≤ p j from
      (congrFun hpy j).symm ▸ mul_nonneg (by exact_mod_cast hd.le) (hy j))
  · simpa [eq_intCast, Function.comp_def, hpy, mulVec_smul, hAy] using
      (Int.castRingHom K).map_mulVec A p i
  · dsimp only [p]
    split_ifs <;> simpa using hpbound j

/-- **Small sparse basic solutions.** If an integer system `A *ᵥ x = b` with entries of absolute
value at most `B` has a nonnegative solution over some linearly ordered field, then it has a
nonnegative rational solution `p / d` supported on at most `card m` coordinates, with `p` and `d`
integers bounded by `(card m)! * (card m * B ^ 2 + 1) ^ card m`. Unlike
`Matrix.exists_int_nonneg_mulVec_eq`, the bound does not depend on the number of columns. -/
theorem exists_int_nonneg_mulVec_eq_card_support_le {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    {x : n → K} (hx : 0 ≤ x) (hAx : A.map (Int.cast : ℤ → K) *ᵥ x = fun i => (b i : K)) :
    ∃ (d : ℤ) (p : n → ℤ), 0 < d ∧ 0 ≤ p ∧ A *ᵥ p = d • b ∧ #{j | p j ≠ 0} ≤ Fintype.card m ∧
      d ≤ ((Fintype.card m)! * (Fintype.card m * B ^ 2 + 1) ^ Fintype.card m : ℕ) ∧
      ∀ j, p j ≤ ((Fintype.card m)! * (Fintype.card m * B ^ 2 + 1) ^ Fintype.card m : ℕ) := by
  classical
  -- Restrict to the columns in the support `S` of a basic solution `y`; there are `≤ card m`.
  obtain ⟨y, hy, hAy, -, hymin⟩ := exists_nonneg_mulVec_eq_forall_mulVec_eq_zero hx hAx
  have hS := card_support_le_of_forall_mulVec_eq_zero hymin
  have he : Function.Injective (Subtype.val : {j // y j ≠ 0} → n) := Subtype.val_injective
  have hext (j) (hj : y j = 0) : j ∉ Set.range (Subtype.val : {j // y j ≠ 0} → n) :=
    fun ⟨i, hi⟩ => i.property (hi ▸ hj)
  have hy_ext : Function.extend Subtype.val (fun j : {j // y j ≠ 0} => y j) 0 = y :=
    funext fun j => by
      by_cases hj : y j = 0
      · rw [Function.extend_apply' _ _ _ (hext j hj), hj, Pi.zero_apply]
      · exact he.extend_apply _ _ ⟨j, hj⟩
  obtain ⟨d, p, hd, hp, hrest⟩ := exists_int_nonneg_mulVec_eq
    (A := A.submatrix id (Subtype.val : {j // y j ≠ 0} → n))
    (fun i j => hA i j.val) hb (fun j => hy j.val)
    (by rw [← submatrix_map, ← mulVec_extend_zero he, hy_ext, hAy])
  obtain ⟨hAp, hdN, hpN⟩ := hrest
  have hN : (Fintype.card {j // y j ≠ 0})! * (Fintype.card m * B ^ 2 + 1) ^
      Fintype.card {j // y j ≠ 0} ≤ (Fintype.card m)! * (Fintype.card m * B ^ 2 + 1) ^
        Fintype.card m := by
    rw [← Fintype.card_subtype] at hS
    exact Nat.mul_le_mul (Nat.factorial_le hS) (Nat.pow_le_pow_right (by omega) hS)
  refine ⟨d, Function.extend Subtype.val p 0, hd,
    fun j => if hj : y j = 0 then (Function.extend_apply' _ _ _ (hext j hj)).symm ▸ le_rfl
      else (he.extend_apply p 0 ⟨j, hj⟩).symm ▸ hp ⟨j, hj⟩,
    by rw [mulVec_extend_zero he, hAp],
    (Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact fun h0 => hj (Function.extend_apply' _ _ _ (hext j h0))).trans hS,
    hdN.trans (Nat.cast_le.2 hN),
    fun j =>
      if hj : y j = 0 then (Function.extend_apply' _ _ _ (hext j hj)).symm ▸ Nat.cast_nonneg _
      else (he.extend_apply p 0 ⟨j, hj⟩).symm ▸ (hpN ⟨j, hj⟩).trans (Nat.cast_le.2 hN)⟩

/-- **Small solutions of integer inequality systems.** If `A *ᵥ x ≤ b`, with integer entries of
absolute value at most `B`, has a solution over some linearly ordered field, then it has a
rational solution `p / d` with `p` and `d` integers of absolute value at most
`(2 * card n + card m)! * (card m * (B + 1) ^ 2 + 1) ^ (2 * card n + card m)`. -/
theorem exists_int_mulVec_le {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    {x : n → K} (hAx : A.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (b i : K)) :
    ∃ (d : ℤ) (p : n → ℤ), 0 < d ∧ A *ᵥ p ≤ d • b ∧
      d ≤ ((2 * Fintype.card n + Fintype.card m)! *
        (Fintype.card m * (B + 1) ^ 2 + 1) ^ (2 * Fintype.card n + Fintype.card m) : ℕ) ∧
      ∀ j, |p j| ≤ ((2 * Fintype.card n + Fintype.card m)! *
        (Fintype.card m * (B + 1) ^ 2 + 1) ^ (2 * Fintype.card n + Fintype.card m) : ℕ) := by
  classical
  obtain ⟨z, hz, hAz⟩ := nonnegForm_solution hAx
  obtain ⟨d, p', hd, hp', hrest⟩ := exists_int_nonneg_mulVec_eq (abs_nonnegForm_le hA)
    (fun i => (hb i).trans (Nat.cast_le.2 (Nat.le_succ B))) hz
    ((congrArg (· *ᵥ z) (nonnegForm_map A (Int.castRingHom K))).trans hAz)
  obtain ⟨hAp', hdN, hpN⟩ := hrest
  have hcard : Fintype.card (n ⊕ n ⊕ m) = 2 * Fintype.card n + Fintype.card m := by
    rw [Fintype.card_sum, Fintype.card_sum, two_mul, add_assoc]
  rw [hcard] at hdN hpN
  refine ⟨d, fun j => p' (Sum.inl j) - p' (Sum.inr (Sum.inl j)), hd, fun i => ?_, hdN,
    fun j => abs_sub_le_of_nonneg_of_le (hp' _) (hpN _) (hp' _) (hpN _)⟩
  have h := congrFun (nonnegForm_mulVec A p' ▸ hAp') i
  have hslack := hp' (Sum.inr (Sum.inr i))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h hslack ⊢
  linarith

/-- **Small Farkas certificates.** If `A *ᵥ x ≤ b`, with integer entries of absolute value at most
`B`, has no solution over a linearly ordered field, then an integer vector `y ≥ 0` with
`y ᵥ* A = 0` and `y ⬝ᵥ b < 0` certifies it, with entries at most
`(card m)! * ((card n + 1) * (B + 1) ^ 2 + 1) ^ card m`. -/
theorem exists_int_farkas_certificate {A : Matrix m n ℤ} {b : m → ℤ} {B : ℕ}
    (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (h : ¬∃ x : n → K, A.map (Int.cast : ℤ → K) *ᵥ x ≤ fun i => (b i : K)) :
    ∃ y : m → ℤ, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0 ∧
      ∀ i, y i ≤
        ((Fintype.card m)! * ((Fintype.card n + 1) * (B + 1) ^ 2 + 1) ^ Fintype.card m : ℕ) := by
  classical
  obtain ⟨y, hy, hyA, hyb⟩ := (not_exists_mulVec_le_iff _ _).1 h
  -- The system `[Aᵀ; bᵀ] y = (0, -1)`, `y ≥ 0`.
  let M : Matrix (n ⊕ Unit) m ℤ := of fun r i => Sum.elim (fun j => A i j) (fun _ => b i) r
  let e : n ⊕ Unit → ℤ := Sum.elim 0 fun _ => -1
  have hM : ∀ r i, |M r i| ≤ (B + 1 : ℕ) := by
    rintro (j | _) i
    · exact (hA i j).trans (Nat.cast_le.2 (Nat.le_succ B))
    · exact (hb i).trans (Nat.cast_le.2 (Nat.le_succ B))
  have he : ∀ r, |e r| ≤ (B + 1 : ℕ) := by
    rintro (j | _)
    · exact abs_zero.trans_le (Nat.cast_nonneg _)
    · simp [e]
  set s : K := y ⬝ᵥ (fun i => (b i : K))
  have hy' : 0 ≤ (-s⁻¹) • y := smul_nonneg (neg_nonneg.2 (inv_nonpos.2 hyb.le)) hy
  have hMy : M.map (Int.cast : ℤ → K) *ᵥ ((-s⁻¹) • y) = fun r => (e r : K) := by
    rw [mulVec_smul]
    funext r
    rcases r with j | _
    · simpa only [M, e, mulVec, vecMul, map_apply, of_apply, Sum.elim_inl, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, Int.cast_zero, mul_eq_zero, dotProduct_comm _ y] using
        Or.inr (congrFun hyA j)
    · simp only [M, e, mulVec, map_apply, of_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
        Int.cast_neg, Int.cast_one, dotProduct_comm _ y]
      rw [neg_mul, inv_mul_cancel₀ hyb.ne]
  obtain ⟨d, q, hd, hq, hrest⟩ := exists_int_nonneg_mulVec_eq hM he hy' hMy
  obtain ⟨hMq, -, hqN⟩ := hrest
  rw [Fintype.card_sum, Fintype.card_unit] at hqN
  refine ⟨q, hq, ?_, ?_, hqN⟩
  · rw [← mulVec_transpose]
    funext j
    simpa only [M, e, mulVec, of_apply, Sum.elim_inl, transpose_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, mul_zero] using congrFun hMq (Sum.inl j)
  · have h1 := congrFun hMq (Sum.inr ())
    simp only [M, e, mulVec, of_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_neg,
      mul_one] at h1
    rw [dotProduct_comm, h1]
    linarith

end Matrix
